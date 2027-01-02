/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { execFile } from "node:child_process";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";

import { repositoryRoot } from "../repository-paths.mjs";

const execFileAsync = promisify(execFile);

// Inspect the same include as the Wasm build, independently of any existing
// build directory or client-specific registry.
export async function loadNativeRegistry() {
  await execFileAsync("lake", ["build", "vir_native_wrappers"], {
    cwd: repositoryRoot,
    maxBuffer: 16 * 1024 * 1024,
  });
  const run = (...args) => execFileAsync(
    "lake", ["env", ".lake/build/bin/vir_native_wrappers", ...args],
    { cwd: repositoryRoot, maxBuffer: 16 * 1024 * 1024 },
  );
  const { stdout } = await run("--catalog");
  const catalog = JSON.parse(stdout);
  if (catalog.format !== "lean-vir-native-extern-catalog" || catalog.version !== 2) {
    throw new Error("unsupported native extern catalog");
  }
  const temp = await mkdtemp(join(tmpdir(), "vir-registry-"));
  try {
    const registry = join(temp, "registry.inc");
    await run(join(temp, "wrappers.cpp"), registry);
    return checkNativeRegistry(catalog.externs, await readFile(registry, "utf8"));
  } finally {
    await rm(temp, { recursive: true, force: true });
  }
}

// Cross-check the lookup targets, without reconstructing Lean's package-aware
// mangling. Only handwritten entries use their provider as the lookup stem.
export function checkNativeRegistry(externs, source) {
  const pending = new Map();
  for (const ext of externs) {
    if (typeof ext.name !== "string" || typeof ext.nameKey !== "string" || pending.has(ext.nameKey)) {
      throw new Error(`invalid or duplicate catalog entry ${ext.nameKey}`);
    }
    pending.set(ext.nameKey, ext);
  }
  const targets = new Set();
  const result = { entries: [], constants: [], generated: [] };
  const row = /^(X|X_CONST)\("([^"]+)",\s*"([^"]+)",\s*(&?)(\w+)\)\s*\\?$/;
  for (const raw of source.split("\n")) {
    const line = raw.trim();
    if (!line.startsWith("X")) continue;
    const match = row.exec(line);
    if (!match) throw new Error("malformed native registry row " + line);
    const [, kind, nameKey, stem, address, wrapper] = match;
    const ext = pending.get(nameKey);
    if (!ext) throw new Error(`unexpected or duplicate registry key ${nameKey}`);
    pending.delete(nameKey);
    const constant = ext.params.length === 0;
    if (constant !== (kind === "X_CONST") || constant !== (address === "&") ||
        (constant && ext.generateBoxedWrapper)) {
      throw new Error(`${ext.name}: incorrect native constant registration`);
    }
    if (!ext.generateBoxedWrapper && stem !== ext.symbol) {
      throw new Error(`${ext.name}: shim stem ${stem} differs from provider ${ext.symbol}`);
    }
    if (wrapper !== (constant ? stem : `${stem}___boxed`)) {
      throw new Error(`${ext.name}: lookup stem ${stem} does not match target ${wrapper}`);
    }
    if (targets.has(wrapper)) throw new Error(`duplicate native target ${wrapper}`);
    targets.add(wrapper);
    const group = constant ? result.constants : ext.generateBoxedWrapper ? result.generated : result.entries;
    group.push({ nameKey, leanName: ext.name, symbol: ext.symbol, wrapper });
  }
  if (pending.size) throw new Error(`missing native registration for ${pending.values().next().value.name}`);
  return result;
}
