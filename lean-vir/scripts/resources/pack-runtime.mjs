/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Explicit maintainer operation, never invoked by an application's Lake build.
// Inputs must be an already qualified Wasm and its retained build identity.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFile, writeFile, mkdir, mkdtemp, rm } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { buildRuntimeModule } from "./runtime-module.mjs";
import { buildInfoviewWidget } from "../build-infoview-widget.mjs";
import { assertResourceCompatibility } from "../../web/src/resources/compatibility.js";
import { runtimeLogicalId } from "./runtime-source.mjs";
import { readVerifiedLeanNotices } from "../packages/lean-notices.mjs";
import {
  descriptorContentId,
  encodeDescriptor,
  validateDescriptor,
} from "../../web/src/resources/descriptor.js";

const root = fileURLToPath(new URL("../../", import.meta.url));
const [wasmPath, identityPath, out, mode, ...extra] = process.argv.slice(2);
const local = mode === "--local";
if (!wasmPath || !identityPath || !out || (mode !== undefined && !local) || extra.length)
  throw new Error(
    "usage: node scripts/resources/pack-runtime.mjs WASM BUILD_IDENTITY NEW_OUTPUT_DIR | WASM BUILD_IDENTITY LOCAL_PACK --local",
  );
const output = resolve(out);
const profile = JSON.parse(
  await readFile(join(root, "vir-resources/compatibility.json")),
);
assertResourceCompatibility(profile);
const identity = JSON.parse(await readFile(identityPath));
if (
  identity.leanSource?.commit !== profile.leanRevision ||
  identity.leanSource?.dirty !== false
)
  throw new Error(
    "runtime source identity must be clean and match the compatibility profile",
  );
if (!local && identity.profile !== "release")
  throw new Error(
    "runtime distribution requires the qualified release profile",
  );
if (local && !["dev", "release", "dist", "production"].includes(identity.profile))
  throw new Error("local runtime pack requires an upstream probe build profile");
const { notices } = await readVerifiedLeanNotices(root, identity.leanSource);
const wasm = await readFile(wasmPath);
if (!WebAssembly.validate(wasm)) throw new Error("invalid Wasm input");
const compiled = await buildRuntimeModule(root);
const widget = await buildInfoviewWidget();
const members = [
  ["runtime.js", compiled.outputFiles[0].contents, "text/javascript"],
  ["runtime.wasm", wasm, "application/wasm"],
  ["vir-infoview-widget.js", widget.contents, "text/javascript"],
  ["LICENSE", await readFile(join(root, "LICENSE")), "text/plain"],
  ["NOTICE", await readFile(join(root, "NOTICE")), "text/plain"],
  ...notices.map(([path, bytes]) => [path, bytes, "text/plain"]),
];
const sha = (bytes) => createHash("sha256").update(bytes).digest("hex");
const descriptor = validateDescriptor({
  schemaVersion: 2,
  logicalId: runtimeLogicalId(
    execFileSync("git", ["rev-parse", "HEAD"], {
      cwd: root,
      encoding: "utf8",
    }).trim(),
  ),
  kind: "runtime",
  compatibility: profile,
  files: members.map(([path, bytes, mediaType]) => ({
    path,
    byteLength: bytes.length,
    sha256: sha(bytes),
    mediaType,
  })),
  fileEntries: [
    { role: "runtimeModule", path: "runtime.js" },
    { role: "wasm", path: "runtime.wasm" },
    { role: "infoviewWidget", path: "vir-infoview-widget.js" },
  ],
});
const contentId = await descriptorContentId(descriptor);
await mkdir(dirname(output), { recursive: true });
// Publication evidence is retained in a fresh directory. Example builds only
// need a locally staged pack, atomically replaced by the native pack tool.
const directory = local ? await mkdtemp(join(dirname(output), ".runtime-pack-")) : output;
if (!local) await mkdir(directory);
const pack = local ? output : join(directory, `${contentId}.virres`);
try {
  const payloads = join(directory, "payloads");
  await mkdir(payloads);
  for (const [path, bytes] of members)
    await writeFile(join(payloads, path), bytes);
  const descriptorPath = join(directory, "descriptor.json");
  await writeFile(descriptorPath, encodeDescriptor(descriptor));
  execFileSync(
    join(root, ".lake/build/bin/vir_resource_pack"),
    ["pack", descriptorPath, payloads, pack],
    { cwd: root, stdio: "inherit" },
  );
  if (!local) {
    await writeFile(
      join(payloads, "bundle.json"),
      JSON.stringify({ contentId, descriptor }),
    );
    await writeFile(
      join(directory, "provenance.json"),
      JSON.stringify({
        contentId,
        wasmSha256: sha(wasm),
        packSha256: sha(await readFile(pack)),
        identity,
        // This records the chosen bytes. The release process qualifies their provenance.
        jsSources: compiled.metafile.inputs,
      }, null, 2),
    );
  }
} finally {
  if (local) await rm(directory, { recursive: true, force: true });
}
console.log(JSON.stringify({ contentId, pack }));
