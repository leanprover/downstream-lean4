import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { accessSync, constants, existsSync } from "node:fs";
import { readFile, writeFile } from "node:fs/promises";
import { delimiter, join } from "node:path";
import { performance } from "node:perf_hooks";

import { round } from "./stats.mjs";

function sha256(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

function which(cmd) {
  const pathEnv = process.env.PATH ?? "";
  for (const dir of pathEnv.split(delimiter)) {
    if (!dir) continue;
    const candidate = join(dir, cmd);
    try {
      accessSync(candidate, constants.X_OK);
      return candidate;
    } catch {
      // keep searching
    }
  }
  return null;
}

/**
 * Parse the reported sample weight from `lean-profile-skill`'s
 * `summarize_profile.py` header (e.g. `perf script, weight 1,234: ...`).
 */
export function parsePerfSkillWeight(skillOut) {
  const match = String(skillOut).match(/^perf script,\s*weight\s+([0-9][0-9,]*)(?![.,0-9])/m);
  return match ? Number(match[1].replaceAll(",", "")) : null;
}

/**
 * Parse `perf report --stdio --no-children --percent-limit 0.5` output into
 * structured top-N self symbol rows.
 */
export function parsePerfReportStdio(text, topN = 25) {
  const frames = [];
  for (const line of text.split(/\r?\n/)) {
    const trimmed = line.trim();
    if (!trimmed || trimmed.startsWith("#")) continue;
    // Typical format: " 12.34%  command  dso  [.] symbol_name"
    const match = trimmed.match(/^([0-9]+(?:\.[0-9]+)?)%\s+\S+\s+(\S+)\s+\[.\]\s+(.+)$/);
    if (!match) continue;
    frames.push({
      pct: Number(match[1]),
      dso: match[2],
      name: match[3].trim(),
    });
    if (frames.length >= topN) break;
  }
  return frames;
}

/**
 * Run isolated native whole-process CPU profiling with `perf` (default) or
 * `samply --save-only`. Note that the outer recorder captures the entire child
 * process (startup, warmups, file I/O, and the repeated steady-state loop);
 * use a sufficiently high `--profile-rounds` so steady-state dominates.
 */
export async function captureNativeProfile({
  outDir,
  command,
  args,
  cwd,
  profiler = "perf",
  frequencyHz = 999,
}) {
  const t0 = performance.now();
  if (profiler === "samply") {
    const samplyBin = which("samply");
    if (!samplyBin) throw new Error("samply binary not found in PATH");
    const profilePath = join(outDir, "samply-profile.json.gz");
    execFileSync(
      samplyBin,
      ["record", "--save-only", "--output", profilePath, "--", command, ...args],
      { cwd, stdio: "inherit" },
    );
    const elapsedMs = performance.now() - t0;
    const rawBytes = await readFile(profilePath);
    return {
      profiler: "samply",
      captureScope: "whole-process",
      diagnosticOnly: true,
      elapsedMs: round(elapsedMs, 3),
      rawProfilePath: profilePath,
      rawProfileSha256: sha256(rawBytes),
      summary: {
        note: "Whole-process samply capture saved (--save-only); includes startup, warmup, I/O, and steady rounds. Inspect with lean-profile-skill summarize_profile.py.",
        topSelf: [],
      },
    };
  }

  const perfBin = which("perf");
  if (!perfBin) throw new Error("perf binary not found in PATH");
  const perfDataPath = join(outDir, "perf.data");
  const attempts = [
    {
      event: "cycles:u",
      callGraph: "dwarf",
      extraArgs: ["--user-callchains", "-g", "--call-graph", "dwarf", "-B"],
    },
    {
      event: "cycles:u",
      callGraph: "fp",
      extraArgs: ["--user-callchains", "-g", "--call-graph", "fp", "-B"],
    },
    { event: "cycles:u", callGraph: "none", extraArgs: ["-B"] },
    {
      event: "cpu-clock:u",
      callGraph: "dwarf",
      extraArgs: ["--user-callchains", "-g", "--call-graph", "dwarf", "-B"],
    },
    {
      event: "cpu-clock:u",
      callGraph: "fp",
      extraArgs: ["--user-callchains", "-g", "--call-graph", "fp", "-B"],
    },
    { event: "cpu-clock:u", callGraph: "none", extraArgs: ["-B"] },
  ];
  let chosen = null;
  let lastErr = null;
  for (const attempt of attempts) {
    try {
      execFileSync(
        perfBin,
        ["record", "-e", attempt.event, "-F", String(frequencyHz), ...attempt.extraArgs, "-o", perfDataPath, "--", command, ...args],
        { cwd, stdio: "inherit" },
      );
      chosen = attempt;
      break;
    } catch (err) {
      lastErr = err;
    }
  }
  if (!chosen) throw lastErr;
  const perfEvent = chosen.event;
  const callGraphMode = chosen.callGraph;
  const elapsedMs = performance.now() - t0;

  const reportText = execFileSync(
    perfBin,
    ["report", "--stdio", "--no-children", "-g", "none", "--percent-limit", "0.5", "-i", perfDataPath],
    { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 },
  );
  const reportPath = join(outDir, "perf-report.txt");
  await writeFile(reportPath, reportText, "utf8");
  const topSelf = parsePerfReportStdio(reportText, 25);

  // Only invoke lean-profile-skill's raw stack summarizer when call-graph stacks
  // were actually recorded (`perf script`). Never feed the aggregate `perf report`
  // table to `summarize_profile.py`, as that fabricates a single synthetic stack.
  let perfScriptPath = null;
  let skillSummaryPath = null;
  let skillSummaryNote = null;
  const candidateSkillScript = process.env.LEAN_PROFILE_SKILL_DIR
    ? join(process.env.LEAN_PROFILE_SKILL_DIR, "scripts/summarize_profile.py")
    : null;
  if (callGraphMode === "none") {
    skillSummaryNote =
      "flat self-only perf capture (callGraphMode=none); raw stack summarizer skipped";
  } else if (candidateSkillScript && existsSync(candidateSkillScript)) {
    try {
      const scriptText = execFileSync(
        perfBin,
        ["script", "-i", perfDataPath, "-F", "comm,tid,ip,sym"],
        { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 },
      );
      perfScriptPath = join(outDir, "perf-script.txt");
      await writeFile(perfScriptPath, scriptText, "utf8");
      const skillOut = execFileSync(
        "python3",
        [candidateSkillScript, perfScriptPath],
        { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 },
      );
      const parsedWeight = parsePerfSkillWeight(skillOut);
      if (parsedWeight !== null && parsedWeight <= 1 && topSelf.length > 1) {
        skillSummaryNote =
          "summarize_profile.py reported trivial total weight on perf script output; kept self-only report";
      } else {
        skillSummaryPath = join(outDir, "lean-profile-skill-summary.txt");
        await writeFile(skillSummaryPath, skillOut, "utf8");
      }
    } catch {
      skillSummaryPath = null;
      skillSummaryNote =
        "perf script / summarize_profile.py did not produce valid call-graph stacks; kept self-only report";
    }
  }

  return {
    profiler: "perf",
    captureScope: "whole-process",
    perfEvent,
    callGraphMode,
    diagnosticOnly: true,
    frequencyHz,
    elapsedMs: round(elapsedMs, 3),
    rawProfilePath: perfDataPath,
    perfScriptPath,
    reportPath,
    skillSummaryPath,
    skillSummaryNote,
    summary: {
      note:
        callGraphMode === "none"
          ? "Whole-process flat self-only perf capture (includes startup, warmup, I/O, and steady rounds; no call stacks recorded)."
          : `Whole-process perf capture with ${callGraphMode} call-graph stacks (includes startup, warmup, I/O, and steady rounds).`,
      topSelf,
    },
  };
}
