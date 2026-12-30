import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { throughputMiBps } from "../lib/stats.mjs";
import {
  CON_LECHE_TIMING_PHASES,
  openConLecheBackend,
} from "./backends/index.mjs";
import {
  CON_LECHE_PARITY_FIXTURES,
  CON_LECHE_QUICK_IDS,
  CON_LECHE_SCALE_FIXTURES,
  loadConLecheFixtureBytes,
  parseConLecheCaseSpec,
  verifyConLecheVerdict,
} from "./vectors.mjs";

const sliceDir = dirname(fileURLToPath(import.meta.url));

function hydrateCase(parsed, opts) {
  const fixturesDir = opts?.conLecheFixturesDir ?? null;
  if (!fixturesDir) {
    return { ...parsed, inputBytes: null };
  }
  const inputBytes = loadConLecheFixtureBytes(parsed, fixturesDir);
  return { ...parsed, inputBytes };
}

function requireInputBytes(c) {
  if (!(c.inputBytes instanceof Uint8Array)) {
    throw new Error(
      `con-leche case "${c.id}": fixture bytes not loaded (pass --con-leche-dir PATH or --fir-root PATH containing leanprover/con-leche@441d63e4 tests/e2e)`,
    );
  }
  return c.inputBytes;
}

export function createConLecheDriver() {
  return {
    id: "con-leche",
    controlledInputFamily: false,
    scalingOmittedReason:
      "mixed corpus of distinct Lean proof streams and verdict paths (ok, invalid, notImplemented); byte length alone does not isolate algorithmic complexity",
    sizeUnit: "bytes",
    scaleUnitForKind: () => "bytes",
    singleBackendVerificationLabel: "golden-verdict",
    profileOutputFilename: "verified-verdict.json",
    throughputHeader: "MiB/s",
    paramHeader: "Study",
    formatParam: (p) => String(p),
    defaultCase: "prop_proj",
    defaultKind: "scale",
    defaultStudy: "suite",
    validKinds: ["scale", "quick", "suite"],
    supportedTimingPhases: [...CON_LECHE_TIMING_PHASES],
    defaultSizes: null,
    defaultSizesForKind: () => null,
    defaultParams: null,
    getParams: (opts) => [opts.kind],
    paramFlagName: "--kind",
    async openBackend(spec, opts, extra = {}) {
      const raw = await openConLecheBackend(spec, opts, {
        ...extra,
        timingPhase: opts.timingPhase ?? "total",
      });
      return {
        ...raw,
        runOnceCase: (c, o) => raw.runOnce(requireInputBytes(c), o),
        runSteadyCase: (c, o) => raw.runSteady(requireInputBytes(c), o),
        prepareNativeProfileCase: (c, o) =>
          raw.prepareNativeProfileCommand(requireInputBytes(c), o),
      };
    },
    makeCaseFromSpec(spec, opts = null) {
      return hydrateCase(parseConLecheCaseSpec(spec), opts);
    },
    async buildParityCases(studyName, opts = null) {
      const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
      const ids = slice.studies[studyName];
      assert.ok(
        Array.isArray(ids) && ids.length > 0,
        `unknown con-leche study: ${studyName} (expected one of ${Object.keys(slice.studies).join("|")})`,
      );
      return ids.map((id) => this.makeCaseFromSpec(id, opts));
    },
    buildSweepCases(opts) {
      let entries;
      if (opts.kind === "scale") {
        entries = CON_LECHE_SCALE_FIXTURES;
      } else if (opts.kind === "quick") {
        entries = CON_LECHE_QUICK_IDS.map((id) => parseConLecheCaseSpec(id));
      } else if (opts.kind === "suite") {
        entries = CON_LECHE_PARITY_FIXTURES;
      } else {
        throw new Error(
          `invalid con-leche --kind "${opts.kind}"; expected scale|quick|suite`,
        );
      }

      if (Array.isArray(opts.sizes) && opts.sizes.length > 0) {
        const byBytes = new Map(entries.map((e) => [e.bytes, e]));
        const selected = [];
        const seen = new Set();
        for (const sz of opts.sizes) {
          const match = byBytes.get(sz);
          if (!match) {
            const avail = entries.map((e) => `${e.bytes} (${e.id})`).join(", ");
            throw new Error(
              `con-leche sweep: --sizes value ${sz} does not match any fixture in --kind ${opts.kind} (available: ${avail})`,
            );
          }
          if (seen.has(match.id)) {
            throw new Error(`sweep: duplicate case ID "${match.id}"`);
          }
          seen.add(match.id);
          selected.push(match);
        }
        entries = selected;
      }

      return entries.map((e) => ({
        ...this.makeCaseFromSpec(e.id, opts),
        param: opts.kind,
      }));
    },
    verifyResult(res, c, context) {
      verifyConLecheVerdict(res.bytes ?? res.verdict, c.expectedVerdict, context);
      return { semanticOracleChecked: true, structureChecked: true };
    },
    throughput(c, medianMs) {
      return throughputMiBps(c.bytes, medianMs);
    },
    timingBoundaryNote(crossBackend, timingPhase = "total") {
      const phaseNote =
        timingPhase === "execute"
          ? "Timing boundary note (`--timing-phase execute`): `native` (`IO.monoNanosNow`), `vir-client-native` (`VirRuntime.callTimed` `vir_call_resolved_objects`), `fir-native` (`callRewound` execute bracket), and `emscripten` (`timings.executeMs`) time pure steady-state `checkNdjsonCode` excluding JS `ByteArray` marshaling and one-time `builtinPreludeE` initialization."
          : "Timing boundary note (`--timing-phase total`): `native` times pure steady-state `checkNdjsonCode` (`IO.monoNanosNow`), while Wasm backends include JS<->Wasm `ByteArray` marshaling (all backends exclude one-time `builtinPreludeE` initialization). Use `--timing-phase execute` to isolate Wasm compute.";
      const oracleNote = crossBackend
        ? "All outputs passed exact cross-backend verdict parity and pinned golden-corpus oracle checks."
        : "All outputs passed pinned golden-corpus verdict oracle checks (`leanprover/con-leche@441d63e4`).";
      return `${phaseNote} ${oracleNote}`;
    },
    correctnessLabel(c) {
      return `hillclimb compare --slice con-leche --case ${c.id} (exact verdict ${c.expectedVerdict}=${c.expectedLabel})`;
    },
    caseInfoSummary(c, expectedSha256) {
      return {
        id: c.id,
        file: c.file,
        kind: c.kind,
        size: c.size,
        bytes: c.bytes,
        expectedVerdict: c.expectedVerdict,
        expectedLabel: c.expectedLabel,
        inputSha256: c.inputSha256,
        ...(expectedSha256 ? { expectedOutputSha256: expectedSha256 } : {}),
      };
    },
  };
}
