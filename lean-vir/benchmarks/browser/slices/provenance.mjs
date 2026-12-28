import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readdir, readFile } from "node:fs/promises";
import { join, posix, relative, sep } from "node:path";

const IGNORED_DIRS = new Set([".git", ".lake", "node_modules", "_artifacts", "_sources", "build"]);

function tryGit(dir, args) {
  try {
    return execFileSync("git", ["-C", dir, ...args], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "ignore"],
    });
  } catch {
    return null;
  }
}

export function collectRepoProvenance(dir, { requiredTrackedFile = null } = {}) {
  const head = tryGit(dir, ["rev-parse", "HEAD"]);
  if (head === null) {
    return { commit: null, dirty: null };
  }
  if (requiredTrackedFile !== null) {
    const tracked = tryGit(dir, ["ls-files", "--error-unmatch", requiredTrackedFile]);
    if (tracked === null) {
      return { commit: null, dirty: null };
    }
  }
  const status = tryGit(dir, ["status", "--porcelain"]);
  return {
    commit: head.trim(),
    dirty: status === null ? null : status.trim().length > 0,
  };
}

export async function computeDirectoryDigest(rootDir) {
  const files = [];
  async function walk(current) {
    const entries = await readdir(current, { withFileTypes: true });
    for (const entry of entries) {
      if (IGNORED_DIRS.has(entry.name)) continue;
      const fullPath = join(current, entry.name);
      if (entry.isDirectory()) {
        await walk(fullPath);
      } else if (entry.isFile()) {
        const rel = relative(rootDir, fullPath).split(sep).join(posix.sep);
        files.push({ rel, fullPath });
      }
    }
  }
  await walk(rootDir);
  files.sort((a, b) => (a.rel < b.rel ? -1 : a.rel > b.rel ? 1 : 0));

  const hash = createHash("sha256");
  for (const file of files) {
    const content = await readFile(file.fullPath);
    hash.update(`file:${file.rel}:${content.byteLength}\n`);
    hash.update(content);
    hash.update("\n");
  }
  return hash.digest("hex");
}

export async function collectSliceProvenance(sliceDir, virRoot) {
  const virRepo = collectRepoProvenance(virRoot, { requiredTrackedFile: "lean-toolchain" });
  const sliceRepo = collectRepoProvenance(sliceDir, { requiredTrackedFile: "slice.json" });
  const sliceContentSha256 = await computeDirectoryDigest(sliceDir);
  return {
    virRoot: virRepo,
    slice: {
      ...sliceRepo,
      contentSha256: sliceContentSha256,
    },
  };
}
