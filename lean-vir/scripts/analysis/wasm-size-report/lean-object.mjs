/*
Copyright (c) 2027 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { readdir } from "node:fs/promises";
import { join, posix } from "node:path";

// Keep Lean's archive order. Repeated member names are resolved by occurrence.
const directories = {
  runtime: { archive: "libleanrt.a", label: "Runtime core", area: "Lean C runtime" },
  "runtime/uv": { archive: "libleanrt.a", label: "UV integration", area: "Lean C runtime" },
  util: { archive: "libleancpp.a", label: "Utilities", area: "Lean utility support" },
  kernel: { archive: "libleancpp.a", label: "Kernel", area: "Lean kernel support" },
  library: { archive: "libleancpp.a", label: "C++ library support", area: "Lean library support" },
  "library/constructions": { archive: "libleancpp.a", label: "Kernel constructions", area: "Lean library support" },
  initialize: { archive: "libleancpp.a", label: "Initialization", area: "Lean initialization" },
};

// wasm_object_path records the exact Lean-relative path in the linker input.
// Only objects in that directory belong to Lean, regardless of their basename.
export function leanObject(input) {
  const match = /(?:^|\/)build\/upstream-probe\/obj\/lean\/(.+)\.o$/.exec(input);
  if (!match) return null;
  const source = match[1];
  if (source.startsWith("stage0/stdlib/")) {
    return {
      source,
      area: "Lean generated library support",
      label: source.replace(/^stage0\/stdlib\//, "Lean stage0/"),
    };
  }
  const group = posix.dirname(source).slice("src/".length);
  if (!source.startsWith("src/") || !Object.hasOwn(directories, group)) {
    throw new Error(`unclassified Lean object source ${source}`);
  }
  const area = source === "src/library/ir_interpreter.cpp" ? "Lean upstream IR interpreter" : directories[group].area;
  return { source, area, label: source.replace(/^src\//, "Lean/") };
}

export async function runtimeSourceCandidates(sourceRoot, boundaryObjects) {
  const result = new Map();
  for (const [subsystem, { archive, label }] of Object.entries(directories)) {
    const directory = `src/${subsystem}`;
    const entries = await readdir(join(sourceRoot, directory), { withFileTypes: true });
    for (const entry of entries.sort((lhs, rhs) => lhs.name.localeCompare(rhs.name))) {
      if (!entry.isFile() || !/\.(?:cpp|c)$/.test(entry.name)) continue;
      addSourceCandidate(result, archive, `${entry.name}.o`, {
        layer: "native",
        subsystem,
        label: `${label} (${directory})`,
        path: `${directory}/${entry.name}`,
      });
    }
  }
  addSourceCandidate(result, "libleanrt.a", "static.c.o", {
    layer: "native",
    subsystem: "runtime/mimalloc",
    label: "Allocator implementation (mimalloc)",
    path: "mimalloc/src/static.c",
  });
  addSourceCandidate(result, "libLeanIR.a", "LeanIR.c.o.export", {
    layer: "program",
    subsystem: "LeanIR",
    label: "LeanIR program (src/LeanIR.lean)",
    path: "src/LeanIR.lean",
    generated: true,
  });
  // Occurrence order is sufficient for context, but cannot prove Wasm identity.
  for (const [member, sources] of result) {
    if (sources.length > 1 && sources.some(({ path }) => boundaryObjects.has(path))) {
      throw new Error(`ambiguous native archive member for Lean linker input: ${member}`);
    }
  }
  return result;
}

function addSourceCandidate(result, archive, member, source) {
  const key = `${archive}/${member}`;
  const candidates = result.get(key) ?? [];
  candidates.push(source);
  result.set(key, candidates);
}
