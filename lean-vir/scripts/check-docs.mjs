/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";

const repoRoot = path.resolve(path.dirname(new URL(import.meta.url).pathname), "..");

function listMarkdownFiles() {
  const out = execFileSync(
    "git",
    ["ls-files", "--cached", "--others", "--exclude-standard", "*.md"],
    { cwd: repoRoot, encoding: "utf8" }
  );
  return [...new Set(out.trim().split("\n").filter(Boolean))]
    .filter((rel) => !rel.startsWith(".") || rel.startsWith(".github/"))
    .filter((rel) => fs.existsSync(path.join(repoRoot, rel)))
    .sort();
}

const scriptCache = new Map();
function loadScripts(relPkgPath) {
  if (scriptCache.has(relPkgPath)) return scriptCache.get(relPkgPath);
  const full = path.join(repoRoot, relPkgPath);
  if (!fs.existsSync(full)) {
    scriptCache.set(relPkgPath, null);
    return null;
  }
  const pkg = JSON.parse(fs.readFileSync(full, "utf8"));
  const scripts = new Set(Object.keys(pkg.scripts ?? {}));
  scriptCache.set(relPkgPath, scripts);
  return scripts;
}

function slugifyHeading(text) {
  let s = text.trim();
  s = s.replace(/\[([^\]]+)\]\([^)]+\)/g, "$1");
  s = s.replace(/[`*_~]/g, "");
  s = s.replace(/<[^>]+>/g, "");
  s = s.toLowerCase();
  s = s.replace(/[^\p{L}\p{N} _-]/gu, "");
  s = s.replace(/ /g, "-");
  return s;
}

function stripFencedCode(lines) {
  const out = [];
  let fenceChar = null;
  let fenceLen = 0;
  for (const line of lines) {
    const m = line.match(/^\s*(`{3,}|~{3,})/);
    if (m) {
      const ch = m[1][0];
      const len = m[1].length;
      if (!fenceChar) {
        fenceChar = ch;
        fenceLen = len;
        out.push("");
        continue;
      }
      if (ch === fenceChar && len >= fenceLen && line.trim() === m[1]) {
        fenceChar = null;
        fenceLen = 0;
        out.push("");
        continue;
      }
    }
    out.push(fenceChar ? "" : line);
  }
  return out;
}

const mdFiles = listMarkdownFiles();
const rootScripts = loadScripts("package.json") ?? new Set();
const browserBenchScripts = loadScripts("benchmarks/browser/package.json") ?? new Set();

const fileIndex = new Map();
for (const rel of mdFiles) {
  const content = fs.readFileSync(path.join(repoRoot, rel), "utf8");
  const rawLines = content.split("\n");
  const proseLines = stripFencedCode(rawLines);
  const anchors = new Set();
  const slugCounts = new Map();

  for (const line of proseLines) {
    const m = line.match(/^(#{1,6})\s+(.+?)\s*#*\s*$/);
    if (m) {
      const base = slugifyHeading(m[2]);
      const count = slugCounts.get(base) ?? 0;
      slugCounts.set(base, count + 1);
      anchors.add(count === 0 ? base : `${base}-${count}`);
    }
    for (const am of line.matchAll(/<(?:a|span|div|h[1-6])\s+[^>]*(?:id|name)=["']([^"']+)["']/gi)) {
      anchors.add(am[1]);
    }
  }

  fileIndex.set(rel, { rawLines, proseLines, anchors, outgoing: [] });
}

const errors = [];

for (const [rel, info] of fileIndex.entries()) {
  const dir = path.dirname(rel);
  const isBrowserBenchDoc = rel.startsWith("benchmarks/browser/");

  const proseJoined = info.proseLines
    .map((line) => line.replace(/`[^`]*`/g, (m) => " ".repeat(m.length)))
    .join("\n");
  for (const m of proseJoined.matchAll(/!?\[([^\]]*)\]\(([^)\s]+)(?:\s+"[^"]*")?\)/g)) {
    const lineNo = proseJoined.slice(0, m.index).split("\n").length;
    const targetRaw = m[2];
    if (/^(?:https?:|mailto:|file:|data:)/.test(targetRaw)) continue;
    const [filePart, anchorPart] = targetRaw.split("#");
    const targetRel = filePart
      ? path.posix.normalize(path.posix.join(dir === "." ? "" : dir, filePart))
      : rel;
    if (targetRel.startsWith("..") || path.isAbsolute(targetRel)) {
      errors.push(`[broken-link] ${rel}:${lineNo} -> ${targetRaw} (escapes repo root: ${targetRel})`);
      continue;
    }
    info.outgoing.push(targetRel);

    const targetFull = path.join(repoRoot, targetRel);
    if (!fs.existsSync(targetFull)) {
      errors.push(`[broken-link] ${rel}:${lineNo} -> ${targetRaw} (resolved: ${targetRel})`);
      continue;
    }

    if (anchorPart && fileIndex.has(targetRel)) {
      const isLineRange = /^L\d+(?:-L\d+)?$/.test(anchorPart);
      if (!isLineRange && !fileIndex.get(targetRel).anchors.has(anchorPart)) {
        errors.push(`[broken-anchor] ${rel}:${lineNo} -> ${targetRaw} (missing #${anchorPart} in ${targetRel})`);
      }
    }
  }

  for (let i = 0; i < info.rawLines.length; i++) {
    const lineNo = i + 1;
    const rawLine = info.rawLines[i];
    for (const sm of rawLine.matchAll(/\bnpm\s+(?:--prefix\s+([^\s]+)\s+)?run\s+([A-Za-z0-9:_-]+)([*<.]?)/g)) {
      const prefix = sm[1];
      const script = sm[2];
      const trailing = sm[3];
      // Skip wildcard prefix shorthands such as `npm run test:*` or `npm run test:`
      if (trailing === "*" || trailing === "<" || script.endsWith(":")) continue;

      if (prefix) {
        const pkgScripts = loadScripts(path.posix.join(prefix, "package.json"));
        if (!pkgScripts || !pkgScripts.has(script)) {
          errors.push(`[missing-script] ${rel}:${lineNo} -> npm --prefix ${prefix} run ${script}`);
        }
      } else {
        const valid = rootScripts.has(script) || (isBrowserBenchDoc && browserBenchScripts.has(script));
        if (!valid) {
          errors.push(`[missing-script] ${rel}:${lineNo} -> npm run ${script}`);
        }
      }
    }
  }
}

const docsReadme = fileIndex.get("docs/README.md");
if (!docsReadme) {
  errors.push("[missing-index] docs/README.md not found");
} else {
  const indexed = new Set(docsReadme.outgoing);
  for (const rel of mdFiles) {
    if (rel.startsWith("docs/") && rel !== "docs/README.md" && !indexed.has(rel)) {
      errors.push(`[unindexed-doc] ${rel} is not linked from docs/README.md`);
    }
  }
}

if (errors.length > 0) {
  console.error(`Documentation check failed (${errors.length} issue${errors.length === 1 ? "" : "s"}):`);
  for (const err of errors) {
    console.error(`  ${err}`);
  }
  process.exit(1);
}

console.log(`check:docs ok (${mdFiles.length} markdown files verified: links, anchors, docs/README.md index, npm scripts)`);
