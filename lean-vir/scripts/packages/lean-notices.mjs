/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { execFileSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { resolveLeanSource } from "../wasm-build-identity.mjs";

export const leanNoticeNames = ["LICENSE", "LICENSES"];

export async function readVerifiedLeanNotices(root, source) {
  const { leanSourcePath } = resolveLeanSource(root, {
    LEAN4_SRC: process.env.LEAN4_SRC || source.path,
  });
  const git = (...args) => execFileSync("git", args, { cwd: leanSourcePath });
  const actual = git("rev-parse", "HEAD").toString("utf8").trim();
  if (actual !== source.commit) {
    throw new Error(
      `Lean checkout revision mismatch at ${leanSourcePath}: expected ${source.commit}, got ${actual}`,
    );
  }
  const notices = await Promise.all(leanNoticeNames.map(async (name) => {
    const bytes = await readFile(join(leanSourcePath, name));
    const committed = git("show", `${actual}:${name}`);
    if (!bytes.equals(committed)) {
      throw new Error(`Lean notice ${name} does not match revision ${actual} at ${leanSourcePath}`);
    }
    return [`lean-${name}`, bytes];
  }));
  return { leanSourcePath, notices };
}
