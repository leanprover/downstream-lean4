/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import test, { afterEach, mock } from "node:test";
import { prepareRuntime, createVirRuntimeFactory } from "../../web/src/vir-runtime.js";
import { createRuntimeFromPackage } from "../../web/src/runtime/instance.js";
import { VIR_HOST_DISPOSE } from "../../web/src/host-boundary.js";
import { VirHostState } from "../../web/src/runtime/host-state.js";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { prepareRuntime as prepareNodeRuntime } from "../../web/src/vir-runtime-node.js";
import {
  descriptorContentId,
  sha256Hex,
} from "../../web/src/resources/descriptor.js";
import { VIR_COMPATIBILITY_VERSION } from "../../web/src/runtime/versions.js";
import {
  IR_PACKAGE_MAGIC,
  IR_PACKAGE_SECTION,
  IR_PACKAGE_VERSION,
  irPackageManifestChecksum,
} from "../../web/src/runtime/ir-package.js";
import {
  INTERFACE_MANIFEST_ARTIFACT,
  INTERFACE_MANIFEST_VERSION,
} from "../../web/src/runtime/interface-manifest.js";
import { encodeInterfaceManifest } from "../../scripts/packages/irpkg-format.mjs";
import { primitiveBoundary } from "../support/interface-fixtures.mjs";

afterEach(() => mock.restoreAll());

// Compile and instantiate a real Wasm module with memory. Model the Lean
// package installation and entry calls; the smoke uses the full reactor.
const wasm = Uint8Array.of(
  0,
  97,
  115,
  109,
  1,
  0,
  0,
  0,
  5,
  3,
  1,
  0,
  1,
  7,
  10,
  1,
  6,
  109,
  101,
  109,
  111,
  114,
  121,
  2,
  0,
);
const nat = primitiveBoundary("nat", "bigint");
const entry = {
  entry: "Root.run",
  nameKey: "s526f6f74/s72756e/",
  args: [],
  result: nat,
  effect: "pure",
  startup: false,
};
const expected = () => ({
  "Root.run": { args: [], result: nat, effect: "pure" },
});
const encoder = new TextEncoder();
const deferred = () => {
  let resolve;
  const promise = new Promise((r) => {
    resolve = r;
  });
  return { promise, resolve };
};

function packageBytes(
  module = "Root",
  role = "root",
  revision = "test-revision",
) {
  const manifest = encodeInterfaceManifest({
    artifact: INTERFACE_MANIFEST_ARTIFACT,
    version: INTERFACE_MANIFEST_VERSION,
    metadata: {
      packageFormatVersion: IR_PACKAGE_VERSION,
      manifestVersion: INTERFACE_MANIFEST_VERSION,
      leanVersion: "test",
      leanToolchain: "test",
      leanGithash: revision,
      packageSetMember: { module, role },
      targets:
        role === "root"
          ? [
              {
                mode: "markedModule",
                module,
                roots: [],
                resolvedRoots: ["Root.run"],
              },
            ]
          : [],
    },
    exports: role === "root" ? [entry] : [],
  });
  const json = encoder.encode(JSON.stringify(manifest)),
    magic = encoder.encode(IR_PACKAGE_MAGIC);
  const kinds = Object.values(IR_PACKAGE_SECTION);
  const sizes = kinds.map(kind => kind === IR_PACKAGE_SECTION.INTERFACE_MANIFEST
    ? 12 + json.length : kind === IR_PACKAGE_SECTION.DECLARATIONS ? 0 : 1);
  const headerSize = 4 + magic.length + 12 + kinds.length * 12;
  const output = new Uint8Array(headerSize + sizes.reduce((sum, size) => sum + size, 0)),
    view = new DataView(output.buffer);
  let cursor = 0;
  const u32 = (n) => {
    view.setUint32(cursor, n, true);
    cursor += 4;
  };
  u32(magic.length);
  output.set(magic, cursor);
  cursor += magic.length;
  u32(IR_PACKAGE_VERSION);
  u32(0);
  u32(kinds.length);
  let payload = headerSize;
  let manifestOffset;
  for (const [i, kind] of kinds.entries()) {
    if (kind === IR_PACKAGE_SECTION.INTERFACE_MANIFEST) manifestOffset = payload;
    u32(kind);
    u32(payload);
    u32(sizes[i]);
    payload += sizes[i];
  }
  cursor = manifestOffset;
  view.setBigUint64(cursor, irPackageManifestChecksum(json), true);
  cursor += 8;
  u32(json.length);
  output.set(json, cursor);
  return output;
}
async function envelope({ bytes = wasm } = {}) {
  const descriptor = {
    schemaVersion: 2,
    logicalId: "test/runtime",
    kind: "runtime",
    compatibility: { leanRevision: "test-revision", virVersion: VIR_COMPATIBILITY_VERSION },
    files: [
      {
        path: "runtime.wasm",
        mediaType: "application/wasm",
        byteLength: bytes.length,
        sha256: await sha256Hex(bytes),
      },
      {
        path: "runtime.js",
        mediaType: "text/javascript",
        byteLength: 0,
        sha256: await sha256Hex(new Uint8Array()),
      },
    ],
    fileEntries: [
      { role: "wasm", path: "runtime.wasm" },
      { role: "runtimeModule", path: "runtime.js" },
    ],
  };
  return { descriptor, contentId: await descriptorContentId(descriptor) };
}
async function fixture(options = {}) {
  const runtimeManifest = await envelope();
  const wasmBytes = Uint8Array.from(wasm);
  const state = {
    initialized: 0,
    disposed: 0,
    modules: [],
    runtimes: [],
    installs: 0,
  };
  const attach = VirHostState.prototype.attachRuntime;
  mock.method(VirHostState.prototype, "attachRuntime", function (runtime, retire) {
    attach.call(this, runtime, retire);
    state.initialized++;
    state.modules.push(runtime.module);
    state.runtimes.push(runtime);
    state.onInitialize?.();
  });
  mock.method(VirRuntime.prototype, "installIrPackageSetBytes", function (_bytes, _info, root) {
    state.installs++;
    if (state.installError) throw state.installError;
    this.interfaceManifest = root.manifest;
    this.rebuildManifestExports();
  });
  mock.method(VirRuntime.prototype, "callEntry", function () {
    if (this.failure) throw this.failure;
    return 42n;
  });
  mock.method(VirRuntime.prototype, "callWith", (opts, name) => {
    assert.equal(name, "Root.run");
    return opts.resultRepresentation === "json-safe-v1" ? "42" : 42n;
  });
  const dispose = VirRuntime.prototype.dispose;
  mock.method(VirRuntime.prototype, "dispose", function () {
    state.disposed++;
    dispose.call(this);
    state.onDispose?.();
    if (state.cleanupError) throw state.cleanupError;
  });
  const preparation = prepareRuntime({
    wasmBytes,
    runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId,
    signal: options.signal,
  });
  options.mutateRuntimeInputs?.(wasmBytes, runtimeManifest);
  const runtime = await preparation;
  assert.equal(state.initialized, 0, "preparation creates no live instance");
  return {
    runtime,
    state,
    runtimeManifest,
    wasmBytes,
    open: (opts = {}) =>
      runtime.createProgram({
        irPackageSet: [packageBytes()],
        expectedExports: expected(),
        ...opts,
      }),
  };
}

test("private widget bytes are admitted before acquiring a host and roll back failed installation", () => {
  const module = new WebAssembly.Module(wasm);
  let created = 0, disposed = 0;
  const cleanup = new Error("widget cleanup");
  const host = {
    defaultHostBindings() {
      created++;
      return { [VIR_HOST_DISPOSE]() { disposed++; throw cleanup; } };
    },
  };
  assert.throws(() => createRuntimeFromPackage(module, Uint8Array.of(0), host), /member 1 is invalid/);
  assert.equal(created, 0);
  // This real module exports memory, but lacks the interpreter's package API.
  assert.throws(() => createRuntimeFromPackage(module, packageBytes(), host),
    error => error instanceof AggregateError &&
      /vir_begin_ir_package_set/.test(error.errors[0].message) &&
      error.errors[1] === cleanup);
  assert.equal(created, 1);
  assert.equal(disposed, 1);
});

test("prepared creation reads a package getter once for validation and copying", async () => {
  const { runtime } = await fixture();
  let reads = 0;
  const program = await runtime.createProgram({
    get irPackageSet() { reads++; return [packageBytes()]; },
  });
  program.dispose();
  assert.equal(reads, 1);
});

test("owned programs verify bytes, share only their module and restrict the facade to root entries", async () => {
  const h = await fixture();
  const dependency = packageBytes("Dependency", "dependency");
  const a = await h.open({ irPackageSet: [dependency, packageBytes()] }),
    b = await h.open();
  assert.equal(a.call("Root.run"), 42n);
  assert.equal(
    a.callWith({ resultRepresentation: "json-safe-v1" }, "Root.run"),
    "42",
  );
  assert.throws(() => a.call("Dependency.hidden"), /unknown program export/);
  assert.equal(h.state.modules[0], h.state.modules[1]);
  assert.deepEqual(Object.keys(h.runtime), ["share", "createProgram"]);
  assert.ok(Object.isFrozen(h.runtime));
  h.state.runtimes[0].hostState.retireRuntime(new Error("fatal"));
  assert.equal(a.status, "failed");
  assert.equal(b.status, "active");
  a.dispose();
  a.dispose();
  assert.equal(a.status, "disposed");
  assert.throws(() => a.call("Root.run"), /disposed/);
  assert.equal(b.call("Root.run"), 42n);
  b.dispose();
  assert.equal(h.state.disposed, 2);
});

test("preparation and operation inputs are snapshotted before awaiting", async () => {
  const h = await fixture({ mutateRuntimeInputs(bytes, manifest) {
    bytes.fill(0);
    manifest.contentId = "0".repeat(64);
    manifest.descriptor.compatibility.leanRevision = "mutated";
    manifest.descriptor.files[0].sha256 = "0".repeat(64);
    manifest.descriptor.fileEntries[0].path = "mutated.wasm";
  } });
  assert.throws(() => { h.runtime.wasmBytes = Uint8Array.of(0); }, TypeError);
  assert.throws(() => { h.runtime.wasmModule = new WebAssembly.Module(wasm); }, TypeError);
  const bytes = packageBytes(),
    contracts = structuredClone(expected());
  const pending = h.open({ irPackageSet: [bytes], expectedExports: contracts });
  bytes.fill(0);
  contracts["Root.run"].result = primitiveBoundary("string", "string");
  const program = await pending;
  assert.equal(h.state.modules.length, 1);
  assert.equal(program.call("Root.run"), 42n);
  program.dispose();
});

for (const [name, modify, pattern] of [
  [
    "signature",
    async (h) => ({
      expectedExports: {
        "Root.run": {
          args: [],
          result: primitiveBoundary("string", "string"),
          effect: "pure",
        },
      },
    }),
    /signature/,
  ],
  [
    "compiler",
    async (h) => ({ irPackageSet: [packageBytes("Root", "root", "other")] }),
    /compiled identity/,
  ],
  [
    "foreign dependency with a matching root",
    async () => ({ irPackageSet: [packageBytes("Dependency", "dependency", "other"), packageBytes()] }),
    /mixes metadata.leanGithash/,
  ],
  [
    "foreign package set with consistent member identities",
    async () => ({ irPackageSet: [
      packageBytes("Dependency", "dependency", "other"), packageBytes("Root", "root", "other"),
    ] }),
    /compiled identity/,
  ],
  [
    "member order",
    async (h) => ({
      irPackageSet: [packageBytes(), packageBytes("Dependency", "dependency")],
    }),
    /role/,
  ],
  [
    "malformed package",
    async (h) => ({ irPackageSet: [Uint8Array.of(0)] }),
    /invalid/,
  ],
])
  test(`owned program rejects ${name} before initialization`, async () => {
    const h = await fixture();
    await assert.rejects(
      h.open(await modify(h)),
      (error) =>
        error.phase === "program-validation" &&
        pattern.test(error.cause.message),
    );
    assert.equal(h.state.initialized, 0);
  });

test("preparation rejects non-byte arguments as TypeError before hashing", async () => {
  const runtimeManifest = await envelope();
  const digest = mock.method(crypto.subtle, "digest");
  await assert.rejects(prepareRuntime({ wasmBytes: "wasm", runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId }), TypeError);
  assert.equal(digest.mock.callCount(), 0);
});

test("preparation rejects a valid envelope of the wrong kind as runtime-manifest", async () => {
  const runtimeManifest = await envelope();
  runtimeManifest.descriptor.kind = "program";
  runtimeManifest.descriptor.fileEntries.push({ role: "programSet", path: "runtime.js" });
  runtimeManifest.contentId = await descriptorContentId(runtimeManifest.descriptor);
  await assert.rejects(prepareRuntime({ wasmBytes: wasm, runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId }),
    error => error.phase === "runtime-manifest" && /bundle kind/.test(error.cause.message));
});

test("preparation reports unavailable WebCrypto as runtime-creation", async () => {
  const runtimeManifest = await envelope();
  const original = Object.getOwnPropertyDescriptor(globalThis, "crypto");
  try {
    Object.defineProperty(globalThis, "crypto", { value: {}, configurable: true });
    await assert.rejects(prepareRuntime({ wasmBytes: wasm, runtimeManifest,
      expectedRuntimeContentId: runtimeManifest.contentId }),
      error => error.phase === "runtime-creation" && /WebCrypto SHA-256/.test(error.cause.message));
  } finally { Object.defineProperty(globalThis, "crypto", original); }
});

test("preparation replaces conditional factory mode and rejects bare modules or wrong identity", async () => {
  const runtimeManifest = await envelope();
  await assert.rejects(
    () =>
      prepareRuntime({
        wasmModule: new WebAssembly.Module(wasm),
        runtimeManifest,
        expectedRuntimeContentId: runtimeManifest.contentId,
      }),
    TypeError,
  );
  const factory = createVirRuntimeFactory({ wasmBytes: wasm });
  assert.equal(factory.createProgram, undefined);
  assert.throws(() => createVirRuntimeFactory({
    wasmBytes: wasm, runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId,
  }), /unknown option/);
  await assert.rejects(
    prepareRuntime({ wasmBytes: wasm }),
    TypeError,
  );
  await assert.rejects(prepareRuntime({
    wasmBytes: wasm,
    runtimeManifest,
    expectedRuntimeContentId: "0".repeat(64),
  }),
    (error) => /content identity/.test(error.cause.message),
  );
});

test("a program with missing required host bindings names them in the creation error", async () => {
  const runtimeManifest = await envelope();
  const missing = new TypeError("Vir host import binding not found: app.missing");
  const runtime = await prepareRuntime({
    wasmBytes: wasm, runtimeManifest, expectedRuntimeContentId: runtimeManifest.contentId,
    requireHostBindings: true,
    imports(_module, host) {
      assert.equal(host.requireHostBindings, true);
      throw missing;
    },
  });
  await assert.rejects(runtime.createProgram({ irPackageSet: [packageBytes()] }),
    error => error.phase === "runtime-creation" && error.cause === missing);
  await assert.rejects(runtime.createProgram({ irPackageSet: [packageBytes()], requireHostBindings: true }),
    TypeError);
});

test("preparation resolves to a ready creator without fetching or initializing host providers", async () => {
  const runtimeManifest = await envelope();
  let providers = 0;
  const fetch = mock.method(globalThis, "fetch", () => { throw new Error("unexpected fetch"); });
  const pending = prepareRuntime({
    wasmBytes: wasm, runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId,
    defaultHostBindings: () => { providers++; return {}; },
  });
  assert.equal(typeof pending.then, "function");
  assert.equal(pending.createProgram, undefined);
  const prepared = await pending;
  assert.deepEqual(Object.keys(prepared), ["share", "createProgram"]);
  assert.ok(Object.isFrozen(prepared));
  assert.equal(providers, 0);
  assert.equal(fetch.mock.callCount(), 0);
});

test("prepared runtimes share a verified module, check identity again and allow snapshot retry", async () => {
  const h = await fixture();
  const wrongSnapshot = h.runtime.share();
  await assert.rejects(
    prepareRuntime({
      preparedRuntime: wrongSnapshot,
      expectedRuntimeContentId: "0".repeat(64),
    }),
    (error) => error.phase === "integrity" && /selected runtime content identity/.test(error.cause.message),
  );
  assert.equal(h.state.initialized, 0);

  const wrongProtocol = structuredClone(h.runtime.share());
  wrongProtocol.protocol = "other";
  await assert.rejects(
    prepareRuntime({
      preparedRuntime: wrongProtocol,
      expectedRuntimeContentId: h.runtimeManifest.contentId,
    }),
    (error) => error.phase === "integrity",
  );

  const wrongCompatibility = structuredClone(h.runtime.share());
  wrongCompatibility.compatibility.virVersion--;
  await assert.rejects(
    prepareRuntime({
      preparedRuntime: wrongCompatibility,
      expectedRuntimeContentId: h.runtimeManifest.contentId,
    }),
    (error) => error.phase === "compatibility",
  );

  await assert.rejects(
    prepareRuntime({
      preparedRuntime: h.runtime.share(),
      expectedRuntimeContentId: h.runtimeManifest.contentId,
      wasmBytes: wasm,
      runtimeManifest: h.runtimeManifest,
    }),
    TypeError,
  );
  const stopped = new Error("stop before snapshot adoption");
  await assert.rejects(
    prepareRuntime({
      preparedRuntime: h.runtime.share(),
      expectedRuntimeContentId: h.runtimeManifest.contentId,
      signal: AbortSignal.abort(stopped),
    }),
    (error) => error.name === "AbortError" && error.cause === stopped,
  );

  const adopted = await prepareRuntime({
    preparedRuntime: h.runtime.share(),
    expectedRuntimeContentId: h.runtimeManifest.contentId,
  });
  assert.ok(Object.isFrozen(adopted));
  assert.deepEqual(Object.keys(adopted), ["share", "createProgram"]);
  assert.equal(h.state.initialized, 0);
  const program = await adopted.createProgram({ irPackageSet: [packageBytes()], expectedExports: expected() });
  assert.equal(program.call("Root.run"), 42n);
  program.dispose();
  assert.equal(h.state.initialized, 1);
  assert.equal(h.state.disposed, 1);
});

for (const [label, prepare] of [["browser", prepareRuntime], ["Node", prepareNodeRuntime]]) {
  test(`${label} preparation honors null defaultHostBindings at instantiation`, async () => {
    const runtimeManifest = await envelope();
    const stopped = new Error("stop before package installation");
    const observed = [];
    for (const defaultHostBindings of [undefined, null]) {
      const creator = await prepare({ wasmBytes: wasm, runtimeManifest,
        expectedRuntimeContentId: runtimeManifest.contentId, defaultHostBindings,
        imports(_module, hostState) {
          observed.push(typeof hostState.defaultBindings["browser.console.log"]);
          throw stopped;
        },
      });
      await assert.rejects(creator.createProgram({ irPackageSet: [packageBytes()] }),
        error => error.phase === "runtime-creation" && error.cause === stopped);
    }
    assert.deepEqual(observed, ["function", "undefined"]);
  });
}

test("preparation snapshots non-enumerable own host options before awaiting", async () => {
  const runtimeManifest = await envelope();
  const stopped = new Error("stop before installation");
  const observed = [];
  const options = Object.create({ hostBindings: { unexpected: true } });
  Object.assign(options, {
    wasmBytes: wasm, runtimeManifest, expectedRuntimeContentId: runtimeManifest.contentId,
    imports(_module, host) {
      observed.push(host.requireHostBindings, host.userBindings, Object.keys(host.defaultBindings));
      throw stopped;
    },
  });
  Object.defineProperties(options, {
    requireHostBindings: { value: true, writable: true },
    defaultHostBindings: { value: null },
  });
  const pending = prepareRuntime(options);
  options.requireHostBindings = false;
  const creator = await pending;
  await assert.rejects(creator.createProgram({ irPackageSet: [packageBytes()] }),
    error => error.cause === stopped);
  assert.deepEqual(observed, [true, null, []]);
});

test("both public preparation entries reject invalid inputs through their promises", async () => {
  for (const prepare of [prepareRuntime, prepareNodeRuntime]) {
    for (const input of [null, [], "runtime", 0]) {
      const pending = prepare(input);
      assert.equal(typeof pending.then, "function");
      await assert.rejects(pending, TypeError);
    }
  }
});

test("preparation rejects invalid selected Wasm before publishing a creator", async () => {
  const bytes = Uint8Array.of(0);
  const runtimeManifest = await envelope({ bytes });
  let providers = 0;
  await assert.rejects(prepareRuntime({
    wasmBytes: bytes, runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId,
    defaultHostBindings: () => { providers++; return {}; },
  }), error => error.phase === "runtime-creation" && error.cause instanceof WebAssembly.CompileError);
  assert.equal(providers, 0);
});

test("pre-aborted preparation performs no hashing or initialization", async () => {
  const runtimeManifest = await envelope();
  const controller = new AbortController(), reason = { cancelled: "before preparation" };
  controller.abort(reason);
  const digest = mock.method(crypto.subtle, "digest");
  await assert.rejects(prepareRuntime({
    wasmBytes: wasm, runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId, signal: controller.signal,
  }), error => error.name === "AbortError" && error.cause === reason);
  assert.equal(digest.mock.callCount(), 0);
});

for (const stage of [1, 2]) {
  test(`preparation abort during ${stage === 1 ? "envelope" : "Wasm"} hashing returns no creator`, async () => {
    const runtimeManifest = await envelope();
    const reached = deferred(), resume = deferred(), controller = new AbortController();
    const digest = crypto.subtle.digest.bind(crypto.subtle);
    let calls = 0, providers = 0;
    mock.method(crypto.subtle, "digest", async (...args) => {
      if (++calls === stage) { reached.resolve(); await resume.promise; }
      return digest(...args);
    });
    const pending = prepareRuntime({
      wasmBytes: wasm, runtimeManifest,
      expectedRuntimeContentId: runtimeManifest.contentId, signal: controller.signal,
      defaultHostBindings: () => { providers++; return {}; },
    });
    await reached.promise;
    const reason = { cancelled: stage };
    controller.abort(reason);
    resume.resolve();
    await assert.rejects(pending, error => error.name === "AbortError" && error.cause === reason && error.phase === "integrity");
    assert.equal(providers, 0);
  });
}

test("successful preparation and program handoffs detach their cancellation scopes", async () => {
  const preparation = new AbortController();
  const h = await fixture({ signal: preparation.signal });
  preparation.abort("after preparation");
  const creation = new AbortController();
  const program = await h.open({ signal: creation.signal });
  creation.abort("after program creation");
  try {
    assert.equal(program.status, "active");
    assert.equal(program.call("Root.run"), 42n);
  } finally { program.dispose(); }
  const another = await h.open();
  another.dispose();
  assert.equal(h.state.disposed, 2);
});

test("preparation owns a late compiled module without initializing an aborted runtime", async () => {
  const runtimeManifest = await envelope();
  const reached = deferred(), resume = deferred(), controller = new AbortController();
  const compile = WebAssembly.compile.bind(WebAssembly);
  let providers = 0;
  mock.method(WebAssembly, "compile", async (bytes) => {
    reached.resolve();
    await resume.promise;
    return compile(bytes);
  });
  const pending = prepareRuntime({
    wasmBytes: wasm, runtimeManifest,
    expectedRuntimeContentId: runtimeManifest.contentId, signal: controller.signal,
    defaultHostBindings: () => { providers++; return {}; },
  });
  await reached.promise;
  controller.abort("during compilation");
  resume.resolve();
  await assert.rejects(pending, error => error.name === "AbortError" &&
    error.phase === "runtime-creation" && error.cause === "during compilation");
  assert.equal(providers, 0);
});

test("pre-aborted program creation does not read package or signature inputs", async () => {
  const h = await fixture();
  const reason = new Error("stopped before creation");
  const packages = [packageBytes()];
  const contracts = expected();
  const reads = [];
  await assert.rejects(
    h.runtime.createProgram({
      signal: AbortSignal.abort(reason),
      get irPackageSet() { reads.push("packages"); return packages; },
      get expectedExports() { reads.push("signatures"); return contracts; },
    }),
    (error) => error.name === "AbortError" &&
      error.phase === "program-validation" && error.cause === reason,
  );
  assert.deepEqual(reads, []);
  assert.equal(h.state.initialized, 0);
});

test("a later abort cannot mask a synchronous package input error", async () => {
  const h = await fixture();
  const controller = new AbortController();
  const primary = new Error("invalid package input");
  const pending = h.runtime.createProgram({
    signal: controller.signal,
    get irPackageSet() { throw primary; },
  });
  controller.abort("too late");
  await assert.rejects(pending, error =>
    error.phase === "program-validation" && error.cause === primary);
  assert.equal(h.state.initialized, 0);
});

test("cancelling a pending byte open leaves the compiled runtime reusable", async () => {
  const h = await fixture();
  const controller = new AbortController();
  const pending = h.open({ signal: controller.signal });
  controller.abort("no longer needed");
  await assert.rejects(pending, error =>
    error.name === "AbortError" && error.cause === "no longer needed");
  assert.equal(h.state.initialized, 0);
  const program = await h.open();
  program.dispose();
  assert.equal(h.state.initialized, 1);
  assert.equal(h.state.disposed, 1);
});

for (const abortFirst of [false, true]) {
  test(`provider rollback preserves the earlier ${abortFirst ? "abort" : "import failure"}`, async () => {
    const controller = new AbortController();
    const setup = new Error("host setup");
    const cleanup = new Error("provider cleanup");
    let disposed = 0;
    const runtimeManifest = await envelope();
    const prepared = await prepareRuntime({
      wasmBytes: wasm, runtimeManifest, expectedRuntimeContentId: runtimeManifest.contentId,
      imports() {
        if (abortFirst) controller.abort("before failure");
        throw setup;
      },
      defaultHostBindings: () => ({
        [VIR_HOST_DISPOSE]() {
          disposed++;
          controller.abort("during cleanup");
          throw cleanup;
        },
      }),
    });
    await assert.rejects(prepared.createProgram({
      irPackageSet: [packageBytes()], signal: controller.signal,
    }), error => {
      assert.equal(error.name, abortFirst ? "AbortError" : "ProgramCreationError");
      assert.equal(error.phase, "runtime-creation");
      assert.equal(error.cause, abortFirst ? "before failure" : setup);
      assert.equal(error.cleanupError, cleanup);
      assert.equal(Object.getOwnPropertyDescriptor(error, "cleanupError").writable, false);
      return true;
    });
    assert.equal(disposed, 1);
  });
}

test("raw factory keeps both import and provider cleanup errors in order", async () => {
  const setup = new Error("host setup");
  const cleanup = new Error("provider cleanup");
  const factory = createVirRuntimeFactory({
    wasmBytes: wasm,
    imports() { throw setup; },
    defaultHostBindings: () => ({ [VIR_HOST_DISPOSE]() { throw cleanup; } }),
  });
  await assert.rejects(factory.createRuntime(), error =>
    error instanceof AggregateError && error.errors.length === 2 &&
    error.errors[0] === setup && error.errors[1] === cleanup);
});

test("cancellation during initialization preserves primary abort and cleanup errors", async () => {
  const h = await fixture();
  const abort = new AbortController(),
    cleanup = new Error("cleanup");
  h.state.cleanupError = cleanup;
  h.state.onInitialize = () => queueMicrotask(() => abort.abort("late"));
  const opening = h.open({ signal: abort.signal });
  await assert.rejects(
    opening,
    (error) =>
      error.name === "AbortError" &&
      error.cause === "late" &&
      error.cleanupError === cleanup &&
      Object.getOwnPropertyDescriptor(error, "cleanupError").writable === false,
  );
  assert.equal(h.state.disposed, 1);
  assert.equal(h.state.installs, 0);
});

test("installation failure owns the instance and retains cleanup failure", async () => {
  const h = await fixture(),
    primary = new Error("install"),
    cleanup = new Error("cleanup");
  h.state.installError = primary;
  h.state.cleanupError = cleanup;
  await assert.rejects(
    h.open(),
    (error) => error.cause === primary && error.cleanupError === cleanup,
  );
  assert.equal(h.state.disposed, 1);
});

test("preparation and byte creation install no acquisition timer", async () => {
  const originalSet = globalThis.setTimeout,
    originalClear = globalThis.clearTimeout;
  let timers = 0,
    clears = 0;
  try {
    globalThis.setTimeout = (...args) => {
      timers++;
      return originalSet(...args);
    };
    globalThis.clearTimeout = (...args) => {
      clears++;
      return originalClear(...args);
    };
    const h = await fixture();
    const program = await h.open();
    program.dispose();
    assert.equal(timers, 0);
    assert.equal(clears, 0);
  } finally {
    globalThis.setTimeout = originalSet;
    globalThis.clearTimeout = originalClear;
  }
});

test("facade detaches ownership before reentrant or throwing cleanup", async () => {
  const h = await fixture(),
    cleanup = new Error("cleanup");
  const program = await h.open();
  h.state.onDispose = () => {
    assert.equal(program.status, "disposed");
    assert.throws(() => program.call("Root.run"), /disposed/);
    assert.throws(() => program.callWith({}, "Root.run"), /disposed/);
    program.dispose();
  };
  h.state.cleanupError = cleanup;
  assert.throws(
    () => program.dispose(),
    (error) => error === cleanup,
  );
  program.dispose();
  assert.equal(h.state.disposed, 1);
});
