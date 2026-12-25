import { realpath } from "node:fs/promises";
import { basename, dirname, isAbsolute, join, relative, resolve } from "node:path";

/**
 * Resolve `targetPath` through any existing symlinks/aliases, even when the
 * leaf path (or multiple trailing directories) does not yet exist.
 */
export async function resolveCanonicalPath(targetPath) {
  let current = resolve(targetPath);
  const trailing = [];
  while (true) {
    try {
      const canonicalAncestor = await realpath(current);
      return trailing.length === 0
        ? canonicalAncestor
        : join(canonicalAncestor, ...trailing.reverse());
    } catch (error) {
      if (error && (error.code === "ENOENT" || error.code === "ENOTDIR")) {
        const parent = dirname(current);
        if (parent === current) {
          return resolve(targetPath);
        }
        trailing.push(basename(current));
        current = parent;
        continue;
      }
      throw error;
    }
  }
}

export function isEqualOrDescendant(candidatePath, rootPath) {
  const rel = relative(rootPath, candidatePath);
  return rel === "" || (!rel.startsWith("..") && !isAbsolute(rel));
}

/**
 * Reject any managed write path (`--out`, `--project-dir`, etc.) that resolves
 * to or inside any read-only upstream source root, including symlink aliases
 * and gitignored descendants such as `.lake/`.
 */
export async function assertPathsDisjointFromSources(managedPaths, sourceRoots) {
  const canonicalSources = await Promise.all(
    sourceRoots.map(async ({ label, path }) => ({
      label,
      path: await resolveCanonicalPath(path),
    })),
  );
  for (const { label: managedLabel, path: managedPath } of managedPaths) {
    const canonicalManaged = await resolveCanonicalPath(managedPath);
    for (const source of canonicalSources) {
      if (isEqualOrDescendant(canonicalManaged, source.path)) {
        throw new Error(
          `${managedLabel} (${canonicalManaged}) must not equal or reside inside read-only source ${source.label} (${source.path})`,
        );
      }
    }
  }
}

/**
 * Symmetric overlap guard: rejects any pair where either `managedPath` is
 * equal to or inside `protectedPath` OR `protectedPath` is equal to or inside
 * `managedPath`. Use whenever a managed tree will be created, written, or
 * recursively cleaned.
 */
export async function assertPathsNoOverlap(managedPaths, protectedPaths) {
  const canonicalProtected = await Promise.all(
    protectedPaths.map(async ({ label, path }) => ({
      label,
      path: await resolveCanonicalPath(path),
    })),
  );
  for (const { label: managedLabel, path: managedPath } of managedPaths) {
    const canonicalManaged = await resolveCanonicalPath(managedPath);
    for (const prot of canonicalProtected) {
      if (isEqualOrDescendant(canonicalManaged, prot.path)) {
        throw new Error(
          `${managedLabel} (${canonicalManaged}) must not equal or reside inside ${prot.label} (${prot.path})`,
        );
      }
      if (isEqualOrDescendant(prot.path, canonicalManaged)) {
        throw new Error(
          `${managedLabel} (${canonicalManaged}) must not contain ${prot.label} (${prot.path})`,
        );
      }
    }
  }
}
