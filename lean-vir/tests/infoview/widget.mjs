/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { mkdir, readFile, writeFile } from "node:fs/promises";

import { repositoryRootUrl as repoRoot } from "../../scripts/repository-paths.mjs";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { decodeResourcePack, descriptorContentId, sha256Hex } from "../../web/src/resources/descriptor.js";
import { resourceBoundary, unitBoundary } from "../support/interface-fixtures.mjs";

const buildDir = new URL("build/infoview-smoke/", repoRoot);
await mkdir(buildDir, { recursive: true });
await writeFile(
  new URL("infoview-api-stub.mjs", buildDir),
  [
    "import * as React from 'react';",
    "",
    "export const EditorContext = React.createContext(null);",
    "export const DocumentPosition = {};",
    "export function InteractiveCode() { throw new Error('unexpected smoke component render'); }",
    "export function TaggedText_stripTags() { throw new Error('unexpected smoke tagged text call'); }",
    "export function useClientNotificationEffect() { throw new Error('unexpected smoke notification hook'); }",
    "export function useServerNotificationEffect() { throw new Error('unexpected smoke server notification hook'); }",
    "export function useEvent() { throw new Error('unexpected smoke event hook'); }",
    "",
    "export function useRpcSession() {",
    "  return { call() { throw new Error('unexpected smoke RPC call through React hook'); } };",
    "}",
    "",
  ].join("\n"),
);
const pack = await decodeResourcePack(await readFile(
  new URL(".vir-generated/VirResourceRuntime.virres", repoRoot),
));
const widgetEntry = pack.descriptor.fileEntries.find(({ role }) => role === "infoviewWidget");
assert.ok(widgetEntry, "runtime pack is missing role infoviewWidget");
const widgetSource = new TextDecoder("utf-8", { fatal: true }).decode(pack.files.get(widgetEntry.path));
// Keep React and ReactDOM real. A client stub observes root options without a DOM.
await writeFile(new URL("client.mjs", buildDir),
  "export function createRoot(container, options) { return { container, options, unmount() {} }; }");
const widget = new URL("widget.mjs", buildDir);
await writeFile(widget, widgetSource
  .replace('from "@leanprover/infoview"', 'from "./infoview-api-stub.mjs"')
  .replaceAll('"react-dom/client"', '"./client.mjs"'));
const {
  default: infoviewWidgetComponent,
  acquireRuntimeWasm,
  decodeBase64Bytes,
  buildIRPackage,
  loadAssetBytes,
  loadRuntimeService,
  loadWasmModule,
  prepareRuntime,
  ProgramCreationError,
  validateWidgetComponentEntry,
} = await import(widget);

const wasmBytes = await readFile(
  new URL("web/public/vir-upstream.wasm", repoRoot),
);
const packageBytes = await readFile(
  new URL("web/public/native-infoview.irpkg", repoRoot),
);
const runtime = await createVirRuntime({
  wasmBytes,
  irPackageSet: [packageBytes],
});
let assetReadCount = 0;
let irPackageBuildCount = 0;
let irPackageFingerprint = "ir-package-v1";
const rpcSession = {
  async call(method, params) {
    if (method === "Lean.Vir.Infoview.buildIRPackage") {
      irPackageBuildCount += 1;
      return {
        entry: params.package.entry,
        fingerprint: irPackageFingerprint,
        dataBase64: packageBytes.toString("base64"),
      };
    }
    const bytes = await readFile(new URL(params.path, repoRoot));
    assert.equal(method, "Lean.Vir.Infoview.readAsset");
    assetReadCount += 1;
    return {
      path: params.path,
      dataBase64: bytes.toString("base64"),
    };
  },
};

assert.equal(typeof infoviewWidgetComponent, "function");
assert.equal(
  validateWidgetComponentEntry(runtime, "VirNativeInfoview.createComponent")
    .entry,
  "VirNativeInfoview.createComponent",
);
const factoryEntry = validateWidgetComponentEntry(runtime, "VirNativeInfoview.createComponent");
for (const incompatible of [
  { ...factoryEntry, args: [{ name: "root", type: resourceBoundary() }] },
  { ...factoryEntry, result: unitBoundary() },
]) {
  assert.throws(
    () => validateWidgetComponentEntry({ findManifestEntry: () => incompatible }, "invalid-factory"),
    /effectful \(\) -> Component/,
    "root-taking mounts and void entries must not be accepted as factories",
  );
}
assert.equal(
  decodeBase64Bytes(Buffer.from("vir").toString("base64"))[2],
  "r".charCodeAt(0),
);
await assert.rejects(
  () =>
    loadAssetBytes(
      {
        async call() {
          return {
            path: "web/public/other.wasm",
            dataBase64: Buffer.from("vir").toString("base64"),
          };
        },
      },
      "web/public/vir-upstream.wasm",
    ),
  /path mismatch/,
);
const irPackageServiceConfig = {
  wasmPath: "web/public/vir-upstream.wasm",
  irPackage: {
    entry: "VirNativeInfoview.createComponent",
    fingerprint: irPackageFingerprint,
  },
  position: { line: 0, character: 0 },
  setupHint: "",
};
const generatedPackage = {
  ...irPackageServiceConfig.irPackage,
  fingerprint: irPackageFingerprint,
};
assert.equal(
  (await buildIRPackage(rpcSession, generatedPackage, irPackageServiceConfig.position)).fingerprint,
  generatedPackage.fingerprint,
);
await assert.rejects(
  buildIRPackage(rpcSession, { ...generatedPackage, fingerprint: "another-generation" },
    irPackageServiceConfig.position),
  /fingerprint mismatch/,
  "generated packages must reject a response for a different generation",
);
await assert.rejects(
  buildIRPackage({
    async call(method, params) {
      return { ...await rpcSession.call(method, params), entry: "another.factory" };
    },
  }, generatedPackage, irPackageServiceConfig.position),
  /entry mismatch/,
  "matching fingerprints do not bypass response entry validation",
);
for (const fingerprint of [undefined, null, ""]) {
  const builds = irPackageBuildCount;
  await assert.rejects(
    buildIRPackage(rpcSession, { ...generatedPackage, fingerprint },
      irPackageServiceConfig.position),
    /fingerprint must be a non-empty string/,
  );
  assert.equal(irPackageBuildCount, builds, "missing identity never requests current-snapshot code");
}
const irPackageFirstService = await loadRuntimeService({
  rpcSession,
  config: irPackageServiceConfig,
});
assert.equal(
  await loadRuntimeService({
    rpcSession,
    config: irPackageServiceConfig,
    previous: irPackageFirstService,
  }),
  irPackageFirstService,
  "identical artifacts reuse a live Infoview runtime",
);
function checkRoots(service) {
  const bindings = service.runtime.hostState.defaultBindings;
  const container = {};
  const plain = bindings["react.root.create"](container);
  const prefixed = bindings["react.root.createWithPrefix"](container, "widget-");
  assert.equal(plain.container, container);
  assert.equal(plain.options, undefined);
  assert.equal(prefixed.container, container);
  assert.deepEqual(prefixed.options, { identifierPrefix: "widget-" });
  // Minimal react-dom/client stubs that export only createRoot omit react.root.hydrate.
  assert.equal(Object.hasOwn(bindings, "react.root.hydrate"), false);
  bindings["react.root.unmount"](plain);
  bindings["react.root.unmount"](prefixed);
}
checkRoots(irPackageFirstService);
assert.equal(
  Object.hasOwn(
    irPackageFirstService.runtime.hostState.defaultBindings,
    "react.node.text",
  ),
  false,
);
assert.equal(
  typeof irPackageFirstService.runtime.hostState.defaultBindings[
    "react.node.createElement"
  ],
  "function",
);
const firstIRPackageBuildCount = irPackageBuildCount;
const irPackageSecondService = await loadRuntimeService({
  rpcSession,
  config: irPackageServiceConfig,
});
assert.notEqual(
  irPackageSecondService.runtime,
  irPackageFirstService.runtime,
  "each widget consumer owns a distinct runtime",
);
assert.equal(
  irPackageSecondService.runtime.module,
  irPackageFirstService.runtime.module,
  "independent runtimes share the compiled module",
);
assert.notEqual(
  irPackageSecondService.runtime.hostState.defaultBindings,
  irPackageFirstService.runtime.hostState.defaultBindings,
  "independent runtimes own separate browser bindings",
);
assert.ok(irPackageBuildCount > firstIRPackageBuildCount);
const firstWasmModule = irPackageFirstService.runtime.module;
assert.ok(firstWasmModule instanceof WebAssembly.Module);
const readsBeforeCacheHit = assetReadCount;
assert.equal(await loadWasmModule(rpcSession, irPackageServiceConfig.wasmPath), firstWasmModule);
assert.equal(assetReadCount, readsBeforeCacheHit + 1, "acquisition identifies the bytes it reads");
assert.equal(await loadWasmModule(rpcSession, irPackageServiceConfig.wasmPath), firstWasmModule,
  "equal bytes reuse compilation without metadata");

// A custom widget may omit the path. Lean's WidgetProps encodes the default as "".
const wasmFile = pack.descriptor.fileEntries.find(({ role }) => role === "wasm").path;
const packedBytes = Buffer.from(pack.files.get(wasmFile));
const embedded = {
  contentId: pack.contentId,
  descriptor: pack.descriptor,
  wasmBase64: packedBytes.toString("base64"),
};
function runtimeSession(reply = embedded) {
  return { async call(method, params) {
    assert.equal(method, "Lean.Vir.Infoview.readRuntime");
    assert.deepEqual(params, {});
    return reply;
  } };
}
const fromRuntime = await loadWasmModule(runtimeSession());
assert.equal(await loadWasmModule(runtimeSession(), ""), fromRuntime);
assert.equal(await loadWasmModule(assetSource(packedBytes), "same.wasm"), fromRuntime);
for (const value of [false, null]) {
  await assert.rejects(loadWasmModule(runtimeSession(), value), /wasmPath must be a string/);
}
const missingMethod = new Error("method not found");
const attemptedMethods = [];
await assert.rejects(loadWasmModule({
  async call(method) {
    attemptedMethods.push(method);
    throw missingMethod;
  },
}), {
  cause: missingMethod,
  message: /readRuntime failed.*Import Vir\.Infoview and restart the Lean server, or set wasmPath/,
});
assert.deepEqual(attemptedMethods, ["Lean.Vir.Infoview.readRuntime"]);
await assert.rejects(loadWasmModule(runtimeSession({ ...embedded, contentId: "0".repeat(64) })),
  /CONTENT_ID_MISMATCH/);
const damaged = Buffer.from(packedBytes);
damaged[damaged.length - 1] ^= 1;
await assert.rejects(loadWasmModule(runtimeSession({ ...embedded, wasmBase64: damaged.toString("base64") })),
  /resource integrity mismatch/, "cached modules must not mask corrupt replies");
// Even a warm digest entry cannot establish a pack identity. Failed
// verification cannot seed the verified module cache.
await assert.rejects(loadWasmModule(runtimeSession({ ...embedded, wasmBase64: damaged.toString("base64") }), "", pack.contentId),
  /resource integrity mismatch/);
await assert.rejects(loadWasmModule(runtimeSession(), "", "0".repeat(64)), /content ID mismatch/);
let pinnedReads = 0;
const pinned = { async call() { pinnedReads++; return embedded; } };
const both = await Promise.all([loadWasmModule(pinned, "", pack.contentId), loadWasmModule(pinned, "", pack.contentId)]);
assert.equal(pinnedReads, 1);
assert.ok(both.every(module => module === fromRuntime));
const otherSession = { call() { throw new Error("unexpected repeated read"); } };
assert.equal(await loadWasmModule(otherSession, "", pack.contentId), fromRuntime);
await assert.rejects(loadWasmModule(otherSession, "local.wasm", pack.contentId), /cannot combine/);
await assert.rejects(loadWasmModule(runtimeSession({ ...embedded, wasmBase64: damaged.toString("base64") })),
  /resource integrity mismatch/, "unpinned requests still verify every reply");

// A different pack must load its own bytes even in the same shell. Verification
// alone is insufficient to cache a failed compilation.
async function runtimeWithWasm(bytes) {
  const descriptor = structuredClone(pack.descriptor);
  const info = descriptor.files.find(file => file.path === wasmFile);
  info.byteLength = bytes.length;
  info.sha256 = await sha256Hex(bytes);
  return {
    descriptor, contentId: await descriptorContentId(descriptor),
    wasmBase64: Buffer.from(bytes).toString("base64"),
  };
}
const malformed = await runtimeWithWasm(Uint8Array.of(42));
await assert.rejects(loadWasmModule(runtimeSession(malformed), "", malformed.contentId), WebAssembly.CompileError);
await assert.rejects(loadWasmModule(runtimeSession(), "", malformed.contentId), /content ID mismatch/);
assert.equal(await loadWasmModule(otherSession, "", pack.contentId), fromRuntime);
const alternate = await runtimeWithWasm(wasmReturning(5));
const changed = await loadWasmModule(runtimeSession(alternate), "", alternate.contentId);
assert.notEqual(changed, fromRuntime);
assert.equal(await loadWasmModule(otherSession, "", alternate.contentId), changed);
assert.equal(await loadWasmModule(pinned, "", pack.contentId), fromRuntime);
assert.equal(pinnedReads, 2, "switching back verifies the displaced identity again");

// A descriptor-only change invalidates the pack pin, even with identical Wasm.
const rotatedDescriptor = { ...pack.descriptor, logicalId: "test/rotated-runtime" };
const rotatedId = await descriptorContentId(rotatedDescriptor);
await assert.rejects(loadWasmModule(runtimeSession(), "", rotatedId), /content ID mismatch/);
const rotated = { ...embedded, descriptor: rotatedDescriptor, contentId: rotatedId };
assert.equal(await loadWasmModule(runtimeSession(rotated), "", rotatedId), fromRuntime);
assert.equal(await loadWasmModule(otherSession, "", rotatedId), fromRuntime);

async function rejectManifest(change, expected) {
  const descriptor = structuredClone(pack.descriptor);
  change(descriptor);
  await assert.rejects(loadWasmModule(runtimeSession({
    ...embedded, descriptor, contentId: await descriptorContentId(descriptor),
  })), expected);
}
await rejectManifest(d => { d.compatibility.virVersion++; }, /unsupported resource runtime compatibility/);
await rejectManifest(d => {
  d.kind = "program";
  d.fileEntries = [{ role: "programSet", path: wasmFile }];
}, /Expected VIR runtime bundle/);
await rejectManifest(d => {
  d.files.find(file => file.path === wasmFile).mediaType = "text/plain";
}, /Expected VIR Wasm payload/);

function wasmReturning(value) {
  return Uint8Array.of(
    0,97,115,109,1,0,0,0, 1,5,1,96,0,1,127, 3,2,1,0,
    7,5,1,1,102,0,0, 10,6,1,4,0,65,value,11,
  );
}
function assetSource(bytes) {
  return { async call(method, { path }) {
    assert.equal(method, "Lean.Vir.Infoview.readAsset");
    return { path, dataBase64: Buffer.from(bytes).toString("base64") };
  } };
}
const path = "same-project-relative-path.wasm";
const sourceA = assetSource(wasmReturning(1));
const sourceB = assetSource(wasmReturning(2));
const moduleA = await loadWasmModule(sourceA, path);
const moduleB = await loadWasmModule(sourceB, path);
assert.notEqual(moduleA, moduleB, "different projects cannot alias through path and metadata");
assert.equal(new WebAssembly.Instance(moduleB).exports.f(), 2);
assert.equal(await loadWasmModule(assetSource(wasmReturning(2)), "other-path.wasm"), moduleB,
  "equal bytes share compilation across sources and paths");

// Concurrent identical reads share compilation, and a failed compile is evicted.
const originalCompile = WebAssembly.compile;
let compilations = 0;
let failCompile = false;
WebAssembly.compile = (bytes) => {
  compilations++;
  if (failCompile) {
    failCompile = false;
    return Promise.reject(new Error("compile failure sentinel"));
  }
  return originalCompile(bytes);
};
try {
  const pair = await Promise.all([
    loadWasmModule(assetSource(wasmReturning(3)), path),
    loadWasmModule(assetSource(wasmReturning(3)), path),
  ]);
  assert.equal(pair[0], pair[1]);
  assert.equal(compilations, 1, "concurrent acquisitions compile identical bytes once");
  failCompile = true;
  await assert.rejects(loadWasmModule(assetSource(wasmReturning(4)), path), /compile failure sentinel/);
  const recovered = await loadWasmModule(assetSource(wasmReturning(4)), path);
  assert.equal(new WebAssembly.Instance(recovered).exports.f(), 4);
  assert.equal(compilations, 3, "failed compilation permits a later attempt");
} finally {
  WebAssembly.compile = originalCompile;
}

// A delayed read failure cannot evict another source's successful compilation.
const staleRead = Promise.withResolvers();
const staleFailure = assert.rejects(
  loadWasmModule({ call: () => staleRead.promise }, path), /superseded asset read/);
assert.equal(await loadWasmModule(sourceB, path), moduleB);
staleRead.reject(new Error("superseded asset read"));
await staleFailure;
assert.equal(await loadWasmModule(sourceB, path), moduleB);

const latestSnapshot = await loadRuntimeService({
  rpcSession: {
    async call(method, params) {
      assert.ok(
        method === "Lean.Vir.Infoview.readAsset" ||
          method === "Lean.Vir.Infoview.buildIRPackage",
        `widget acquisition has no retired asset stat request: ${method}`,
      );
      const response = await rpcSession.call(method, params);
      return response;
    },
  },
  config: irPackageServiceConfig,
});
latestSnapshot.runtime.dispose();

const failedRuntimeService = await loadRuntimeService({
  rpcSession,
  config: irPackageServiceConfig,
  previous: irPackageFirstService,
});
assert.equal(failedRuntimeService, irPackageFirstService,
  "a healthy matching runtime remains reusable before failure");
assert.throws(
  () => failedRuntimeService.runtime.exports.vir_obj_tag(0xfffffff0),
  WebAssembly.RuntimeError,
  "the reuse regression uses an actual Wasm bounds trap",
);
assert.ok(failedRuntimeService.runtime.failure instanceof WebAssembly.RuntimeError);
const recoveredFailedRuntime = await loadRuntimeService({
  rpcSession,
  config: irPackageServiceConfig,
  previous: failedRuntimeService,
});
assert.notEqual(recoveredFailedRuntime, failedRuntimeService,
  "matching artifacts create a fresh runtime after a Wasm trap");
assert.equal(recoveredFailedRuntime.runtime.failure, null);
assert.equal(recoveredFailedRuntime.runtime.disposed, false);
recoveredFailedRuntime.runtime.dispose();

irPackageSecondService.runtime.dispose();
const recoveredDisposedRuntime = await loadRuntimeService({
  rpcSession,
  config: irPackageServiceConfig,
  previous: irPackageSecondService,
});
assert.notEqual(recoveredDisposedRuntime, irPackageSecondService,
  "matching artifacts create a fresh runtime after disposal");
assert.equal(recoveredDisposedRuntime.runtime.failure, null);
assert.equal(recoveredDisposedRuntime.runtime.disposed, false);
recoveredDisposedRuntime.runtime.dispose();

irPackageFingerprint = "ir-package-v2";
irPackageServiceConfig.irPackage.fingerprint = irPackageFingerprint;
const irPackageThirdService = await loadRuntimeService({
  rpcSession,
  config: irPackageServiceConfig,
});
assert.notEqual(irPackageThirdService.runtime, irPackageSecondService.runtime);
assert.ok(irPackageBuildCount > firstIRPackageBuildCount);
irPackageFirstService.runtime.dispose();
irPackageSecondService.runtime.dispose();
irPackageThirdService.runtime.dispose();
irPackageThirdService.runtime.dispose();
assert.equal(
  irPackageThirdService.runtime.disposed,
  true,
  "runtime disposal must be idempotent",
);

// Another widget module can acquire the verified Wasm and open its own program
// with this module's loader without duplicating readRuntime/readAsset logic.
const acquired = await acquireRuntimeWasm({
  rpcSession: pinned,
  expectedRuntimeContentId: pack.contentId,
});
assert.equal(pinnedReads, 3, "byte acquisition still reads the runtime after module reuse");
assert.equal(acquired.source, "runtime");
assert.equal(acquired.contentId, pack.contentId);
assert.equal(Buffer.compare(acquired.wasmBytes, packedBytes), 0);
const preparation = {
  wasmBytes: acquired.wasmBytes,
  runtimeManifest: acquired.runtimeManifest,
  expectedRuntimeContentId: pack.contentId,
};
await assert.rejects(
  prepareRuntime({ ...preparation, expectedRuntimeContentId: "0".repeat(64) }),
  (error) => error instanceof ProgramCreationError && error.phase === "integrity",
);
const prepared = await prepareRuntime(preparation);
const hostPackage = await readFile(new URL("web/public/demo-host.irpkg", repoRoot));
const program = await prepared.createProgram({ irPackageSet: [hostPackage] });
const displayedService = await loadRuntimeService({ rpcSession, config: irPackageServiceConfig });
const [addThree] = program.call("HostInterop.callbackResults", 3n);
assert.equal(addThree(4n), 7n);
displayedService.runtime.dispose();
assert.equal(addThree(4n), 7n, "a separate program outlives the displayed widget's runtime");
program.dispose();
assert.equal(program.status, "disposed");

runtime.dispose();
console.log("vir infoview widget smoke ok");
