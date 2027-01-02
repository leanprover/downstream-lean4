import assert from "node:assert/strict";
import test, { afterEach, mock } from "node:test";
import { prepareRuntime } from "../../web/src/vir-runtime.js";
import { build } from "esbuild";
import { readFileSync } from "node:fs";
import { gzipSync } from "node:zlib";
import {
  descriptorContentId,
  sha256Hex,
  RESOURCE_PACK_LIMIT,
} from "../../web/src/resources/descriptor.js";
import { packFixture } from "./pack-fixture.mjs";
import { PACKAGE_FORMAT_VERSION, VIR_COMPATIBILITY_VERSION } from "../../web/src/runtime/versions.js";
import { primitiveBoundary } from "../support/interface-fixtures.mjs";

// Exercise the real loader, envelope integrity and export resolver. Substitute
// only the expensive package/runtime boundaries; browser.mjs admits real IR/Wasm.
const compiled = await build({
  entryPoints: [
    new URL("../../web/src/resource-program.js", import.meta.url).pathname,
  ],
  bundle: true,
  format: "esm",
  platform: "browser",
  write: false,
  define: {
    "import.meta.url": JSON.stringify("http://vir.test/runtime/runtime.js"),
  },
  plugins: [
    {
      name: "creation-boundaries",
      setup(builder) {
        builder.onLoad({ filter: /\/runtime\/instance\.js$/ }, () => ({
          contents:
            "export const instantiateRuntimeModule = (module, host) => globalThis.resourceCreationTest.instantiate(module, host);",
        }));
        builder.onLoad({ filter: /\/runtime\/ir-package\.js$/ }, () => ({
          contents:
            `export const IR_PACKAGE_VERSION = ${PACKAGE_FORMAT_VERSION};
             export function snapshotPackageBytes() { throw new Error("packed bytes are already private"); }
             export function admitOwnedPackageSet(packages, packageInfo) {
               const { manifest } = globalThis.resourceCreationTest;
               return { packages, packageInfo, root: { manifest } };
             }`,
        }));
      },
    },
  ],
});
const { createProgram, prepareProgramAssets, ProgramCreationError } = await import(
  `data:text/javascript;base64,${Buffer.from(compiled.outputFiles[0].contents).toString("base64")}`
);
const nat = primitiveBoundary("nat", "bigint");
const entry = {
  entry: "Root.run",
  args: [],
  result: nat,
  effect: "pure",
};
const expected = () => ({
  "Root.run": { args: [], result: { ...nat }, effect: "pure" },
});
const runtimeNotices = ["LICENSE", "NOTICE", "legal/lean.txt", "legal/dependencies.txt"];
afterEach(() => mock.restoreAll());

// Real compilable Wasm for the byte route. Only URL instance/package boundaries
// are modeled; the public envelope/hash/compatibility checks run on both routes.
const runtimeWasm = Uint8Array.of(
  0, 97, 115, 109, 1, 0, 0, 0,
  5, 3, 1, 0, 1,
  7, 10, 1, 6, 109, 101, 109, 111, 114, 121, 2, 0,
);
const encodeSet = (packages) => new TextEncoder().encode(JSON.stringify({
  format: "lean-vir-ir-package-set", version: 2, packages,
}));

test("the documented independent contract creates a program through the public loader", async () =>
  fixture(async (s) => {
    const guide = readFileSync(new URL("../../docs/reference/RESOURCE_LIFETIME.md", import.meta.url), "utf8");
    const source = guide.match(/<!-- resource-contract-example -->\s*```js\n([\s\S]*?)\n```/)[1];
    const string = primitiveBoundary("string", "string");
    s.manifest.exports = [{
      entry: "Client.Program.greet", args: [{ name: "name", type: string }],
      result: string, effect: "pure",
    }];
    s.creation.resolve(s.runtime);
    const AsyncFunction = Object.getPrototypeOf(async function () {}).constructor;
    const runExample = new AsyncFunction("createProgram", "runtimeManifestUrl", "programPackUrl", `${source}\nreturn program;`);
    const program = await runExample(createProgram, s.options.runtimeManifestUrl, s.options.programPackUrl);
    try {
      assert.equal(s.instances, 1);
      assert.ok(s.requests.length > 0, "the example proceeds past signature validation to acquisition");
    } finally { program.dispose(); }
    assert.equal(s.disposed, 1);
  }));

test("runtime distribution notices do not require startup retrieval", async () =>
  fixture(async (s) => {
    s.fetchOverride = async (url) => {
      const path = new URL(url).pathname;
      if (runtimeNotices.some((name) => path === `/runtime/${name}`))
        throw new Error("notice download is not needed for execution");
      return s.respond(url);
    };
    s.creation.resolve(s.runtime);
    const program = await createProgram(s.options);
    try {
      assert.equal(program.call("Root.run"), 42n);
      assert.deepEqual(s.requests.map(({ path }) => path).sort(),
        ["/program.virres", "/runtime/bundle.json", "/runtime/runtime.js", "/runtime/runtime.wasm"]);
      for (const { cache, credentials, redirect } of s.requests)
        assert.deepEqual({ cache, credentials, redirect }, { cache: "default", credentials: "omit", redirect: "error" });
      assert.equal(s.requests.some((request) =>
        runtimeNotices.some((name) => request.path === `/runtime/${name}`)), false);
      // The descriptor and distribution still contain every notice.
      const envelope = await s.respond("http://vir.test/runtime/bundle.json").json();
      for (const name of runtimeNotices)
        assert.ok(envelope.descriptor.files.some((file) => file.path === name));
    } finally {
      program.dispose();
    }
    assert.equal(s.disposed, 1);
  }));

test("URL loading rejects a package from another Lean revision before instantiation", async () =>
  fixture(async (s) => {
    s.manifest.metadata.leanGithash = "another-revision";
    s.creation.resolve(s.runtime);
    await assert.rejects(createProgram(s.options), (error) =>
      error.phase === "program-validation" && /compiled identity/.test(error.cause.message));
    assert.equal(s.instances, 0);
  }));

test("URL loading snapshots host options and forwards their original values to instantiation", async () =>
  fixture(async (s) => {
    const hostBindings = { "test.label": () => "user" };
    const defaultHostBindings = null;
    const imports = () => ({});
    const options = { ...s.options, hostBindings, defaultHostBindings, requireHostBindings: true, imports };
    s.creation.resolve(s.runtime);
    const pending = createProgram(options);
    options.hostBindings = {};
    options.defaultHostBindings = () => ({});
    options.requireHostBindings = false;
    options.imports = {};
    const program = await pending;
    try {
      assert.equal(s.hostOptions.hostBindings, hostBindings);
      assert.equal(s.hostOptions.defaultHostBindings, null);
      assert.equal(s.hostOptions.imports, imports);
      assert.equal(s.hostOptions.requireHostBindings, true);
      assert.ok(s.wasmModule instanceof WebAssembly.Module);
    } finally { program.dispose(); }
    assert.equal(s.disposed, 1);
  }));

test("URL loading forwards non-enumerable own host options", async () =>
  fixture(async (s) => {
    const hostBindings = { "test.label": () => "user" };
    const imports = () => ({});
    Object.defineProperties(s.options, {
      hostBindings: { value: hostBindings },
      defaultHostBindings: { value: null },
      imports: { value: imports },
    });
    s.creation.resolve(s.runtime);
    const program = await createProgram(s.options);
    try {
      assert.equal(s.hostOptions.hostBindings, hostBindings);
      assert.equal(s.hostOptions.defaultHostBindings, null);
      assert.equal(s.hostOptions.imports, imports);
    } finally { program.dispose(); }
  }));

test("URL loading ignores inherited options and uses the browser provider by default", async () =>
  fixture(async (s) => {
    const inherited = { hostBindings: {}, defaultHostBindings: null, requireHostBindings: true, imports: () => ({}) };
    const options = Object.assign(Object.create(inherited), s.options);
    s.creation.resolve(s.runtime);
    const program = await createProgram(options);
    try {
      assert.deepEqual(Object.keys(s.hostOptions), ["defaultHostBindings"]);
      assert.equal(typeof s.hostOptions.defaultHostBindings, "function");
    } finally { program.dispose(); }
  }));

for (const [field, phase] of [
  ["runtimeManifestUrl", "runtime-manifest"],
  ["programPackUrl", "program-pack"],
  ["expectedExports", "program-validation"],
]) {
  test(`URL loading reports ${phase} when reading ${field} throws`, async () =>
    fixture(async (s) => {
      const cause = new Error(`cannot read ${field}`);
      Object.defineProperty(s.options, field, { get() { throw cause; } });
      await assert.rejects(createProgram(s.options), (error) => {
        assert.equal(error.phase, phase);
        assert.equal(error.cause, cause);
        return true;
      });
      assert.equal(s.requests.length, 0);
      assert.equal(s.instances, 0);
    }));
}

test("URL host configuration leaves unrelated options rejected before acquisition", async () =>
  fixture(async (s) => {
    await assert.rejects(
      createProgram({ ...s.options, hostBindings: {}, fetchBytes: () => {} }),
      TypeError,
    );
    assert.equal(s.requests.length, 0);
    assert.equal(s.instances, 0);
  }));

test("the verified pack supplies each program member after exactly one SHA-256", async () =>
  fixture(async (s) => {
    const members = ["dependency.irpkg", "root.irpkg"].map(path => s.programFiles.get(path));
    const counts = members.map(() => 0);
    const digest = crypto.subtle.digest.bind(crypto.subtle);
    mock.method(crypto.subtle, "digest", (algorithm, bytes) => {
      for (const [index, member] of members.entries()) {
        if (Buffer.compare(bytes, member) === 0) counts[index]++;
      }
      return digest(algorithm, bytes);
    });
    s.creation.resolve(s.runtime);
    const program = await createProgram(s.options);
    try { assert.equal(program.call("Root.run"), 42n); }
    finally { program.dispose(); }
    assert.deepEqual(counts, [1, 1]);
  }));

for (const fault of ["sha256", "byteLength", "missing"]) {
  test(`a fully verified pack rejects a package-set ${fault} mismatch`, async () =>
    fixture(async (s) => {
      const { packages } = JSON.parse(new TextDecoder().decode(s.programFiles.get("set.json")));
      const descriptor = structuredClone(s.programDescriptor);
      const files = new Map(s.programFiles);
      if (fault === "sha256") packages[1].sha256 = "0".repeat(64);
      if (fault === "byteLength") packages[1].byteLength++;
      if (fault === "missing") packages[1].path = "absent.irpkg";
      const bytes = encodeSet(packages);
      files.set("set.json", bytes);
      Object.assign(descriptor.files.find(file => file.path === "set.json"),
        { byteLength: bytes.length, sha256: await sha256Hex(bytes) });
      s.fetchOverride = (url) => new URL(url).pathname === "/program.virres"
        ? new Response(packFixture(descriptor, files))
        : s.respond(url);
      await assert.rejects(createProgram(s.options), (error) =>
        error.phase === "program-validation" && /verified inventory/.test(error.cause.message));
      assert.equal(s.instances, 0);
    }));
}

for (const presentLength of [true, false]) {
  test(`progress reports streamed bytes with ${presentLength ? "known" : "unknown"} length`, async () =>
    fixture(async (s) => {
      const firstChunkReported = deferred(), release = deferred();
      const bytes = new Uint8Array(await s.respond(s.options.programPackUrl).arrayBuffer());
      const events = [];
      s.fetchOverride = (url) => {
        const path = new URL(url).pathname;
        if (path === "/program.virres") {
          const stream = new ReadableStream({
            async start(controller) {
              controller.enqueue(bytes.subarray(0, 7));
              await release.promise;
              controller.enqueue(bytes.subarray(7));
              controller.close();
            },
          });
          return new Response(stream, {
            headers: presentLength ? { "content-length": String(bytes.length) } : {},
          });
        }
        const response = s.respond(url);
        // A body-less platform response uses the arrayBuffer fallback.
        return path === "/runtime/runtime.js" ? {
          ok: true, headers: response.headers, arrayBuffer: () => response.arrayBuffer(),
        } : response;
      };
      s.creation.resolve(s.runtime);
      const pending = createProgram({ ...s.options, onProgress(event) {
        events.push(event);
        if (event.phase === "program-pack" && event.loaded === 7) {
          firstChunkReported.resolve();
          throw new Error("progress observers may throw");
        }
        if (event.phase === "instantiate") return Promise.reject(new Error("asynchronous observer error"));
      } });
      await firstChunkReported.promise;
      release.resolve();
      const program = await pending;
      program.dispose();
      const pack = events.filter(({phase}) => phase === "program-pack");
      assert.deepEqual(pack.map(({loaded}) => loaded), [0, 7, bytes.length]);
      assert.ok(pack.every(({total}) => total === (presentLength ? bytes.length : null)));
      const payload = events.filter(({phase}) => phase === "runtime-payloads");
      const payloadSize = runtimeWasm.length + s.runtimeFiles.get("runtime.js").length;
      assert.equal(payload[0].loaded, 0);
      assert.equal(payload.at(-1).loaded, payloadSize);
      assert.ok(payload.every(({total, loaded}, index) =>
        total === payloadSize && (index === 0 || loaded > payload[index - 1].loaded)));
      assert.deepEqual(events.filter(({loaded}) => loaded === null), [
        { phase: "program-validation", loaded: null, total: null },
        { phase: "compile", loaded: null, total: null },
        { phase: "instantiate", loaded: null, total: null },
      ]);
    }));
}

test("prepared assets reuse validation and compilation across local and cloned-port instances", async () =>
  fixture(async (s) => {
    const progress = [];
    const compile = mock.method(WebAssembly, "compile");
    const digest = mock.method(crypto.subtle, "digest");
    const assets = await prepareProgramAssets({ ...s.options, onProgress: (event) => progress.push(event.phase) });
    assert.ok(Object.isFrozen(assets));
    assert.equal(s.instances, 0);
    assert.equal(compile.mock.callCount(), 1);
    assert.deepEqual(progress.slice(-2), ["program-validation", "compile"]);
    const numDigests = digest.mock.callCount();
    const requests = s.requests.length;
    const modules = [], disposed = [];
    s.instantiate = (wasmModule) => {
      const i = modules.push(wasmModule) - 1;
      return {
        ...s.runtime,
        dispose() { disposed.push(i); },
        callEntry() { return BigInt(i + 1); },
      };
    };
    const handoff = assets.share();
    const cloned = structuredClone(handoff, { transfer: [handoff] });
    const first = await createProgram({ prepared: assets });
    const second = await createProgram({ prepared: cloned });
    const third = await createProgram({ prepared: assets });
    try {
      assert.equal(modules[0], modules[2]);
      assert.ok(modules[1] instanceof WebAssembly.Module);
      assert.notEqual(modules[0], modules[1], "the port clones the compiled module object");
      first.dispose();
      assert.deepEqual(disposed, [0]);
      assert.equal(second.call("Root.run"), 2n);
      assert.equal(third.call("Root.run"), 3n);
      assert.equal(s.requests.length, requests);
      assert.equal(digest.mock.callCount(), numDigests);
      assert.equal(compile.mock.callCount(), 1);
      await assert.rejects(createProgram({ prepared: cloned }), /program-validation/);
      await assert.rejects(createProgram({ prepared: { wasmModule: modules[0] } }), TypeError);
      await assert.rejects(createProgram({ ...s.options, prepared: assets }), TypeError);
    } finally { first.dispose(); second.dispose(); third.dispose(); }
    assert.deepEqual(disposed, [0, 1, 2]);
  }));

test("asset preparation rejects corrupted Wasm before compiling", async () =>
  fixture(async (s) => {
    const compile = mock.method(WebAssembly, "compile");
    const otherWasm = Uint8Array.from(runtimeWasm);
    otherWasm[12] = 2;
    assert.ok(WebAssembly.validate(otherWasm));
    withResponseType(s, "/runtime/runtime.wasm", "application/wasm", otherWasm);
    await assert.rejects(prepareProgramAssets(s.options), (error) =>
      error.phase === "integrity" && /integrity mismatch/.test(error.cause.message));
    assert.equal(compile.mock.callCount(), 0);
    assert.equal(s.instances, 0);
  }));

test("an aborted prepared-port wait settles without instantiating", async () =>
  fixture(async (s) => {
    const { port1, port2 } = new MessageChannel();
    const controller = new AbortController();
    try {
      const pending = createProgram({ prepared: port1, signal: controller.signal });
      const reason = new Error("worker no longer needs the program");
      controller.abort(reason);
      await assert.rejects(pending, error =>
        error.name === "AbortError" && error.phase === "program-validation" && error.cause === reason);
      assert.equal(s.instances, 0);
    } finally { port1.close(); port2.close(); }
  }));

for (const timing of ["before creation", "from progress"]) {
  test(`aborting ${timing} consumes an accepted prepared port`, async () =>
    fixture(async (s) => {
      const assets = await prepareProgramAssets(s.options);
      const port = assets.share();
      const close = mock.method(port, "close");
      const controller = new AbortController();
      const reason = new Error("cancel prepared program");
      try {
        if (timing === "before creation") controller.abort(reason);
        await assert.rejects(createProgram({
          prepared: port,
          signal: controller.signal,
          onProgress: () => controller.abort(reason),
        }), (error) =>
          error.name === "AbortError" && error.phase === "program-validation" && error.cause === reason);
        assert.equal(close.mock.callCount(), 1);
        await assert.rejects(createProgram({ prepared: port }), (error) =>
          error.phase === "program-validation" && /port has already been consumed/.test(error.cause.message));
        assert.equal(close.mock.callCount(), 1);
        assert.equal(s.instances, 0);
      } finally {
        if (close.mock.callCount() === 0) port.close();
      }
    }));
}

test("sharing compacts verified package bytes once and keeps direct URL slices zero-copy", async () =>
  fixture(async (s) => {
    const descriptor = structuredClone(s.programDescriptor);
    const files = new Map(s.programFiles);
    const report = new Uint8Array(1024 * 1024);
    files.set("report.txt", report);
    descriptor.files.push({
      path: "report.txt", mediaType: "text/plain", byteLength: report.length,
      sha256: await sha256Hex(report),
    });
    const pack = packFixture(descriptor, files);
    s.fetchOverride = (url) => new URL(url).pathname === "/program.virres"
      ? new Response(pack) : s.respond(url);
    const members = ["dependency.irpkg", "root.irpkg"].map(path => files.get(path));
    const backingSize = (packages) =>
      [...new Set(packages.map(bytes => bytes.buffer))].reduce((size, buffer) => size + buffer.byteLength, 0);
    let direct;
    const install = s.runtime.installIrPackageSetBytes;
    s.runtime.installIrPackageSetBytes = function (packages, info, root) {
      direct = packages;
      install.call(this, packages, info, root);
    };
    s.creation.resolve(s.runtime);
    const program = await createProgram(s.options);
    program.dispose();
    assert.equal(backingSize(direct), pack.length);
    assert.equal(direct[0].buffer, direct[1].buffer);

    const assets = await prepareProgramAssets(s.options);
    const posts = mock.method(MessagePort.prototype, "postMessage");
    const ports = [assets.share(), assets.share()];
    try {
      const packets = await Promise.all(ports.map(port => new Promise((resolve, reject) => {
        port.onmessage = ({ data }) => resolve(data);
        port.onmessageerror = reject;
      })));
      const memberSize = members.reduce((size, bytes) => size + bytes.length, 0);
      for (const { packages } of packets) {
        assert.deepEqual(packages, members);
        assert.equal(backingSize(packages), memberSize);
      }
      assert.equal(posts.mock.calls[0].arguments[0].packages, posts.mock.calls[1].arguments[0].packages);
    } finally {
      for (const port of ports) port.close();
    }
  }));

for (const href of ["https://other.test/program.virres", "http://user@vir.test/program.virres",
  "http://vir.test/program.virres?", "http://vir.test/program.virres#"]) {
  test(`program URL rejects ${href} before acquisition`, async () => fixture(async s => {
    await assert.rejects(createProgram({ ...s.options, programPackUrl: new URL(href) }), error =>
      error.phase === "program-pack" && /same-origin/.test(error.cause.message));
    assert.equal(s.requests.length, 0);
  }));
}

test("the program URL rejects a runtime pack", async () => fixture(async s => {
  const { descriptor } = await s.respond(s.options.runtimeManifestUrl).json();
  s.fetchOverride = (url) => new URL(url).pathname === "/program.virres"
    ? new Response(packFixture(descriptor, s.runtimeFiles))
    : s.respond(url);
  await assert.rejects(createProgram(s.options), error =>
    error.phase === "program-pack" && /incorrect resource bundle kind/.test(error.cause.message));
  assert.equal(s.instances, 0);
}));

for (const fault of ["compatibility", "logicalId", "payload digest"]) {
  test(`program pack rejects ${fault} before instantiation`, async () => fixture(async s => {
    const { descriptor: runtime } = await s.respond(s.options.runtimeManifestUrl).json();
    const descriptor = structuredClone(s.programDescriptor);
    const files = new Map(s.programFiles);
    if (fault === "compatibility") descriptor.compatibility.virVersion--;
    if (fault === "logicalId") descriptor.logicalId = runtime.logicalId;
    if (fault === "payload digest") {
      const root = Uint8Array.from(files.get("root.irpkg"));
      root[0] ^= 1;
      files.set("root.irpkg", root);
    }
    const pack = packFixture(descriptor, files);
    s.fetchOverride = url => new URL(url).pathname === "/program.virres"
      ? new Response(pack) : s.respond(url);
    await assert.rejects(createProgram(s.options), error =>
      fault === "payload digest"
        ? error.phase === "integrity" && /resource integrity mismatch: root.irpkg/.test(error.cause.message)
        : error.phase === "compatibility" && /incompatible|logical identities conflict/.test(error.cause.message));
    assert.equal(s.instances, 0);
    assert.ok(!s.requests.some(({ path }) => path === "/runtime/runtime.wasm"));
  }));
}

// Exercise a split header and descriptor while withholding all program payloads.
function holdProgram(s, { incompatible = false, holdWasm = false } = {}) {
  const descriptor = structuredClone(s.programDescriptor);
  if (incompatible) descriptor.compatibility.virVersion--;
  const bytes = packFixture(descriptor, s.programFiles);
  const end = 12 + bytes.readUInt32LE(8);
  const wasmStarted = deferred();
  let stream;
  s.fetchOverride = (url, { signal }) => {
    const path = new URL(url).pathname;
    if (path === "/program.virres") {
      return new Response(new ReadableStream({
        start(controller) {
          stream = controller;
          signal.addEventListener("abort", () => stream.error(signal.reason), { once: true });
          stream.enqueue(bytes.subarray(0, 5));
          stream.enqueue(bytes.subarray(5, 17));
          stream.enqueue(bytes.subarray(17, end));
        },
      }));
    }
    if (path === "/runtime/runtime.wasm") {
      wasmStarted.resolve(signal);
      if (holdWasm)
        return new Promise((_, reject) =>
          signal.addEventListener("abort", () => reject(signal.reason), { once: true }));
    }
    return s.respond(url);
  };
  return {
    wasmStarted: wasmStarted.promise,
    finish({ corrupt = false } = {}) {
      if (corrupt) bytes[bytes.length - 1] ^= 1;
      stream.enqueue(bytes.subarray(end));
      stream.close();
    },
  };
}

test("streamed program descriptor gates runtime downloads: success", { timeout: 5000 }, async () =>
  fixture(async s => {
    const pack = holdProgram(s);
    const compile = mock.method(WebAssembly, "compile");
    const downloaded = deferred();
    s.creation.resolve(s.runtime);
    const pending = createProgram({ ...s.options, onProgress({ phase, loaded, total }) {
      if (phase === "runtime-payloads" && loaded === total) downloaded.resolve();
    } });
    await downloaded.promise;
    assert.equal(s.instances, 0);
    assert.equal(compile.mock.callCount(), 0);
    pack.finish();
    const program = await pending;
    try { assert.equal(program.call("Root.run"), 42n); }
    finally { program.dispose(); }
  }));

test("an incompatible streamed descriptor stops both runtime downloads", { timeout: 5000 }, async () =>
  fixture(async s => {
    holdProgram(s, { incompatible: true });
    await assert.rejects(createProgram(s.options), error => error.phase === "compatibility");
    assert.ok(!s.requests.some(({ path }) => /runtime\.(wasm|js)$/.test(path)));
    assert.equal(s.instances, 0);
  }));

test("runtime fetch failure aborts the unfinished program stream", { timeout: 5000 }, async () =>
  fixture(async s => {
    holdProgram(s);
    const compile = mock.method(WebAssembly, "compile");
    const failure = new Error("Wasm download failed");
    const respond = s.respond;
    s.respond = url => {
      if (new URL(url).pathname === "/runtime/runtime.wasm") throw failure;
      return respond(url);
    };
    await assert.rejects(createProgram(s.options), error => {
      const { signal } = s.requests.find(({ path }) => path === "/program.virres");
      assert.equal(signal.aborted, true);
      assert.equal(signal.reason, error);
      return error.phase === "resource-fetch" && error.cause === failure;
    });
    assert.equal(compile.mock.callCount(), 0);
    assert.equal(s.instances, 0);
  }));

for (const fault of ["abort", "corrupt payload"]) {
  test(`overlapping downloads stop on ${fault}`, { timeout: 5000 }, async () =>
    fixture(async s => {
      const pack = holdProgram(s, { holdWasm: true });
      const abort = new AbortController();
      const compile = mock.method(WebAssembly, "compile");
      const pending = createProgram({ ...s.options, signal: abort.signal });
      const signal = await pack.wasmStarted;
      if (fault === "abort") {
        abort.abort();
        await assert.rejects(pending, error =>
          error.name === "AbortError" && error.phase === "resource-fetch" && error.cause === abort.signal.reason);
      } else {
        pack.finish({ corrupt: true });
        await assert.rejects(pending, error =>
          error.phase === "integrity" && error.context.bundle === "program");
      }
      assert.equal(signal.aborted, true);
      assert.equal(compile.mock.callCount(), 0);
      assert.equal(s.instances, 0);
    }));
}

for (const source of ["length header", "body stream"]) {
  test(`program pack bounds the ${source}`, async () => fixture(async s => {
    let cancelled = false;
    const chunk = new Uint8Array(8 * 1024 * 1024);
    const body = new ReadableStream({
      pull(controller) { controller.enqueue(chunk); },
      cancel() { cancelled = true; },
    });
    const headers = source === "length header"
      ? { "content-length": String(RESOURCE_PACK_LIMIT + 1) } : {};
    s.fetchOverride = url => new URL(url).pathname === "/program.virres"
      ? new Response(body, { headers }) : s.respond(url);
    await assert.rejects(createProgram(s.options), error =>
      error.phase === "program-pack" && /length exceeds/.test(error.cause.message));
    assert.equal(cancelled, true);
    assert.equal(s.instances, 0);
  }));
}

function withResponseType(s, pathname, type, body = undefined) {
  s.fetchOverride = async (url) => {
    const response = s.respond(url);
    if (new URL(url).pathname !== pathname) return response;
    const headers = new Headers(response.headers);
    if (type === null) headers.delete("content-type");
    else headers.set("content-type", type);
    return new Response(body ?? response.body, { headers });
  };
}

for (const fault of ["none", "decoded size", "decoded digest"]) {
  test(`encoded response uses decoded bytes for ${fault === "none" ? "successful verification" : fault}`, async () => fixture(async s => {
    s.fetchOverride = async url => {
      const response = s.respond(url);
      if (new URL(url).pathname !== "/runtime/runtime.wasm") return response;
      // Fetch exposes decoded bytes while retaining the compressed wire length.
      const bytes = new Uint8Array(runtimeWasm.length + (fault === "decoded size" ? 1 : 0));
      bytes.set(runtimeWasm);
      if (fault === "decoded digest") bytes[0] ^= 1;
      const length = gzipSync(bytes, { level: 0 }).length;
      assert.ok(length > runtimeWasm.length);
      return new Response(bytes, { headers: { "content-type": "application/wasm",
        "content-encoding": "gzip", "content-length": String(length) } });
    };
    if (fault === "none") {
      s.creation.resolve(s.runtime);
      const program = await createProgram(s.options);
      try { assert.equal(program.call("Root.run"), 42n); }
      finally { program.dispose(); }
    } else {
      await assert.rejects(createProgram(s.options), error =>
        fault === "decoded size"
          ? error.phase === "resource-fetch" && /length exceeds/.test(error.cause.message)
          : error.phase === "integrity" && /integrity mismatch/.test(error.cause.message));
      assert.equal(s.instances, 0);
    }
  }));
}

for (const type of [
  "text/javascript", "text/javascript; charset=utf-8",
  "application/javascript", "Application/JavaScript; charset=UTF-8",
]) {
  test(`JavaScript response MIME ${type} admits an intact runtime`, async () =>
    fixture(async (s) => {
      withResponseType(s, "/runtime/runtime.js", type);
      s.creation.resolve(s.runtime);
      const program = await createProgram(s.options);
      assert.equal(s.instances, 1);
      assert.equal(program.call("Root.run"), 42n);
      program.dispose();
      assert.equal(s.disposed, 1);
    }));
}

for (const type of ["text/html", "text/plain", "application/json", "application/octet-stream", null]) {
  test(`JavaScript response MIME ${type} rejects before instantiation`, async () =>
    fixture(async (s) => {
      withResponseType(s, "/runtime/runtime.js", type);
      await assert.rejects(createProgram(s.options), (error) =>
        error.phase === "resource-fetch" && /Content-Type/.test(error.cause.message));
      assert.equal(s.instances, 0);
    }));
}

test("the JavaScript role still checks HTTP type with an application/javascript inventory entry", async () =>
  fixture(async (s) => {
    s.creation.resolve(s.runtime);
    withResponseType(s, "/runtime/runtime.js", "text/plain");
    await assert.rejects(createProgram(s.options), error =>
      error.phase === "resource-fetch" && /Content-Type/.test(error.cause.message));
    assert.equal(s.instances, 0);
    for (const type of ["text/javascript", "application/javascript"]) {
      withResponseType(s, "/runtime/runtime.js", type);
      const program = await createProgram(s.options);
      program.dispose();
    }
    assert.equal(s.disposed, 2);
  }, { scriptType: "application/javascript" }));

test("the module and Wasm cannot share a payload path", async () =>
  fixture(async (s) => {
    const runtime = await s.respond(s.options.runtimeManifestUrl).json();
    runtime.descriptor.fileEntries.find(entry => entry.role === "wasm").path = "runtime.js";
    runtime.contentId = await descriptorContentId(runtime.descriptor);
    s.fetchOverride = url => url.pathname === "/runtime/bundle.json"
      ? Response.json(runtime) : s.respond(url);
    await assert.rejects(prepareProgramAssets(s.options), error =>
      error.phase === "program-validation" && /distinct files/.test(error.cause.message));
    assert.ok(!s.requests.some(({ path }) => /runtime\.(wasm|js)$/.test(path)));
  }, { scriptType: "application/wasm" }));

test("JavaScript alias does not admit an incorrect Wasm MIME", async () =>
  fixture(async (s) => {
    withResponseType(s, "/runtime/runtime.wasm", "application/javascript");
    await assert.rejects(createProgram(s.options), (error) =>
      error.phase === "resource-fetch" && /Content-Type/.test(error.cause.message));
    assert.equal(s.instances, 0);
  }));

test("JavaScript alias retains payload integrity checks", async () =>
  fixture(async (s) => {
    withResponseType(s, "/runtime/runtime.js", "application/javascript", "export []");
    await assert.rejects(createProgram(s.options), (error) => error.phase === "integrity");
    assert.equal(s.instances, 0);
  }));
const deferred = () => {
  let resolve, reject;
  const promise = new Promise((a, b) => {
    resolve = a;
    reject = b;
  });
  return { promise, resolve, reject };
};

async function fixture(body, { scriptType = "text/javascript" } = {}) {
  const oldFetch = globalThis.fetch,
    oldState = globalThis.resourceCreationTest;
  const oldSetTimeout = globalThis.setTimeout,
    oldClearTimeout = globalThis.clearTimeout;
  const timers = new Map();
  globalThis.setTimeout = (callback, delay) => {
    const token = {};
    timers.set(token, { callback, delay });
    return token;
  };
  globalThis.clearTimeout = (token) => timers.delete(token);
  const inventory = new Map(),
    requests = [];
  const compatibility = { leanRevision: "test-revision", virVersion: VIR_COMPATIBILITY_VERSION };
  const runtimeFiles = new Map(), programFiles = new Map();
  let programDescriptor;
  for (const kind of ["runtime", "program"]) {
    const contents = kind === "runtime" ? runtimeFiles : programFiles;
    const files =
      kind === "runtime"
        ? [
            ["runtime.js", "export {}", scriptType],
            ["runtime.wasm", runtimeWasm, "application/wasm"],
            ...runtimeNotices.map((path) => [path, `notice for ${path}`, "text/plain"]),
          ]
        : [
            ["dependency.irpkg", "dependency bytes", "application/octet-stream"],
            ["root.irpkg", "root bytes", "application/octet-stream"],
          ];
    const descriptor = {
      schemaVersion: 2,
      logicalId: `test/${kind}`,
      kind,
      compatibility,
      files: await Promise.all(
        files.map(async ([path, text, mediaType]) => {
          const bytes = typeof text === "string" ? new TextEncoder().encode(text) : text;
          contents.set(path, bytes);
          if (kind === "runtime") inventory.set(`/runtime/${path}`, { bytes, mediaType });
          return {
            path,
            mediaType,
            byteLength: bytes.length,
            sha256: await sha256Hex(bytes),
          };
        }),
      ),
      fileEntries:
        kind === "runtime"
          ? [
              { role: "runtimeModule", path: "runtime.js" },
              { role: "wasm", path: "runtime.wasm" },
            ]
          : [{ role: "programSet", path: "set.json" }],
    };
    if (kind === "program") {
      const bytes = encodeSet(descriptor.files.map((file, index) => ({
        path: file.path, byteLength: file.byteLength, sha256: file.sha256,
        module: index === 0 ? "Dependency" : "Root",
        role: index === 0 ? "dependency" : "root",
      })));
      programFiles.set("set.json", bytes);
      descriptor.files.push({
        path: "set.json", byteLength: bytes.length, sha256: await sha256Hex(bytes),
        mediaType: "application/json",
      });
      programDescriptor = descriptor;
      inventory.set("/program.virres", {
        bytes: packFixture(descriptor, contents), mediaType: "application/octet-stream",
      });
      continue;
    }
    inventory.set("/runtime/bundle.json", {
      mediaType: "application/json",
      bytes: new TextEncoder().encode(
        JSON.stringify({
          descriptor,
          contentId: await descriptorContentId(descriptor),
        }),
      ),
    });
  }
  const started = deferred(),
    creation = deferred();
  const state = {
    requests,
    runtimeFiles,
    programFiles,
    programDescriptor,
    started,
    creation,
    timers,
    instances: 0,
    disposed: 0,
    calls: 0,
    manifest: {
      metadata: { leanGithash: compatibility.leanRevision },
      exports: [
        structuredClone(entry),
        { ...entry, entry: "Root.extra" },
      ],
    },
    instantiate(module, host) {
      state.wasmModule = module;
      state.hostOptions = host;
      state.instances++;
      started.resolve();
      return creation.promise;
    },
    runtime: {
      failure: null,
      installIrPackageSetBytes(_packages, _info, root) {
        this.interfaceManifest = root.manifest;
      },
      findManifestEntry(name) {
        return this.interfaceManifest.exports.find(entry => entry.entry === name) ?? null;
      },
      callEntry() {
        state.calls++;
        return 42n;
      },
      dispose() {
        state.disposed++;
      },
    },
    options: {
      runtimeManifestUrl: new URL("http://vir.test/runtime/bundle.json"),
      programPackUrl: new URL("http://vir.test/program.virres"),
    },
  };
  globalThis.resourceCreationTest = state;
  state.respond = (url) => {
    const item = inventory.get(new URL(url).pathname);
    return new Response(item.bytes, {
      headers: { "content-type": item.mediaType },
    });
  };
  globalThis.fetch = async (url, options) => {
    requests.push({ path: new URL(url).pathname, ...options });
    if (state.fetchOverride) return state.fetchOverride(url, options);
    return state.respond(url);
  };
  try {
    await body(state);
    assert.equal(timers.size, 0, "all creation timers detached");
  } finally {
    globalThis.fetch = oldFetch;
    globalThis.resourceCreationTest = oldState;
    globalThis.setTimeout = oldSetTimeout;
    globalThis.clearTimeout = oldClearTimeout;
  }
}

function trackedController() {
  const controller = new AbortController(),
    listeners = new Set();
  const add = controller.signal.addEventListener.bind(controller.signal);
  const remove = controller.signal.removeEventListener.bind(controller.signal);
  controller.signal.addEventListener = (name, listener, options) => {
    if (name === "abort") listeners.add(listener);
    return add(name, listener, options);
  };
  controller.signal.removeEventListener = (name, listener) => {
    if (name === "abort") listeners.delete(listener);
    return remove(name, listener);
  };
  return { controller, listeners };
}

// Expectations come from RESOURCE_BUNDLES.md's public error contract, not an
// implementation classification helper. Run the same faults through both APIs.
const errorContract = [
  { fault: "envelope-id", phase: "integrity", cause: /CONTENT_ID_MISMATCH/ },
  { fault: "envelope-shape", phase: "integrity", cause: /INVALID_DESCRIPTOR/ },
  { fault: "wasm-type", phases: { url: "program-validation", bytes: "integrity" }, cause: /Wasm|wasm/ },
  { fault: "wasm-length", phase: "integrity", cause: /inventory|integrity/ },
  { fault: "wasm-digest", phase: "integrity", cause: /inventory|integrity/ },
  { fault: "profile", phase: "compatibility", cause: /unsupported resource runtime compatibility/ },
  { fault: "hash-failure", phase: "integrity" },
  { fault: "preabort", phases: { url: "runtime-manifest", bytes: "runtime-creation" }, name: "AbortError" },
];
for (const route of ["url", "bytes"]) {
  for (const contract of errorContract) {
    test(`${route} public error contract: ${contract.fault}`, async () => fixture(async s => {
      const runtime = await s.respond("http://vir.test/runtime/bundle.json").json();
      const program = structuredClone(s.programDescriptor);
      let expectedRuntimeContentId = runtime.contentId;
      let wasm = Uint8Array.from(runtimeWasm);
      const primary = new Error("private dependency failure");
      const controller = new AbortController();
      switch (contract.fault) {
        case "envelope-id": runtime.contentId = "0".repeat(64); break;
        case "envelope-shape": delete runtime.descriptor.files; break;
        case "wasm-type":
          runtime.descriptor.files.find(file => file.path === "runtime.wasm").mediaType = "text/plain";
          runtime.contentId = await descriptorContentId(runtime.descriptor);
          expectedRuntimeContentId = runtime.contentId;
          break;
        case "wasm-length": wasm = wasm.slice(0, -1); break;
        case "wasm-digest":
          wasm[12] = 2; // Another valid module, with two initial memory pages.
          assert.ok(WebAssembly.validate(wasm), "integrity refusal must not rely on compilation failure");
          break;
        case "profile":
          runtime.descriptor.compatibility.virVersion += 1;
          runtime.contentId = await descriptorContentId(runtime.descriptor);
          program.compatibility.virVersion += 1;
          expectedRuntimeContentId = runtime.contentId;
          break;
        case "hash-failure": mock.method(crypto.subtle, "digest", async () => { throw primary; }); break;
        case "preabort": controller.abort(primary); break;
        default: throw new Error(`unhandled contract fault ${contract.fault}`);
      }
      s.fetchOverride = async url => {
        const path = new URL(url).pathname;
        if (path === "/runtime/runtime.wasm")
          return new Response(wasm, { headers: { "content-type": "application/wasm" } });
        if (path === "/runtime/bundle.json")
          return new Response(JSON.stringify(runtime), { headers: { "content-type": "application/json" } });
        if (path === "/program.virres")
          return new Response(packFixture(program, s.programFiles), { headers: { "content-type": "application/octet-stream" } });
        return s.respond(url);
      };
      let providers = 0;
      const pending = route === "url"
        ? createProgram({ ...s.options, signal: controller.signal })
        : prepareRuntime({ wasmBytes: wasm, runtimeManifest: runtime, expectedRuntimeContentId,
          signal: controller.signal, defaultHostBindings: () => { providers++; return {}; } });
      await assert.rejects(pending, error => {
        const phase = contract.phases?.[route] ?? contract.phase;
        assert.equal(error.name, contract.name ?? "ProgramCreationError");
        assert.equal(error.phase, phase);
        assert.equal(error.message, `${route === "url" ? "program creation" : "runtime preparation"} failed during ${phase}`);
        assert.ok(error.cause instanceof Error);
        assert.ok(Object.isFrozen(error.context));
        if (contract.cause) assert.match(error.cause.message, contract.cause);
        if (["hash-failure", "preabort"].includes(contract.fault)) assert.equal(error.cause, primary);
        assert.equal(error.message.includes(primary.message), false, "primary text does not expose dependency details");
        return true;
      });
      assert.equal(s.instances, 0, "rejected artifacts never reach instantiation");
      assert.equal(providers, 0);
      if (contract.fault === "preabort") assert.equal(s.requests.length, 0);
      if (contract.fault === "wasm-type")
        assert.ok(!s.requests.some(({ path }) => /runtime\.(wasm|js)$/.test(path)));
    }));
  }
}

test("wrong ABI is rejected before compilation or runtime creation", async () =>
  fixture(async (s) => {
    const compile = mock.method(WebAssembly, "compile");
    const exports = expected();
    exports["Root.run"].result = primitiveBoundary("string", "string");
    // The public option is recognized by own-property presence, not enumeration.
    Object.defineProperty(s.options, "expectedExports", { value: exports });
    s.creation.resolve(s.runtime);
    await assert.rejects(
      createProgram(s.options),
      (e) => e.phase === "program-validation",
    );
    assert.equal(compile.mock.callCount(), 0);
    assert.equal(s.instances, 0);
  }));

for (const phase of ["compile", "instantiate"]) {
  test(`abort from ${phase} progress stops before that work begins`, async () =>
    fixture(async (s) => {
      const controller = new AbortController();
      const compile = mock.method(WebAssembly, "compile");
      s.creation.resolve(s.runtime);
      await assert.rejects(createProgram({
        ...s.options,
        signal: controller.signal,
        onProgress(event) {
          if (event.phase === phase) controller.abort(phase);
        },
      }), error => error.name === "AbortError" &&
        error.phase === "runtime-creation" && error.cause === phase);
      assert.equal(compile.mock.callCount(), phase === "compile" ? 0 : 1);
      assert.equal(s.instances, 0);
    }));
}

test("immediate cancellation of a local prepared open acquires no host", async () =>
  fixture(async (s) => {
    const prepared = await prepareProgramAssets(s.options);
    const controller = new AbortController();
    s.creation.resolve(s.runtime);
    const pending = createProgram({ prepared, signal: controller.signal });
    controller.abort("no longer needed");
    await assert.rejects(pending, error =>
      error.name === "AbortError" && error.phase === "program-validation");
    assert.equal(s.instances, 0);
  }));

test("prepared assets check each caller's contract before creating a host", async () =>
  fixture(async (s) => {
    const prepared = await prepareProgramAssets(s.options);
    const wrong = expected();
    wrong["Root.run"].effect = "runtime";
    s.creation.resolve(s.runtime);
    for (const input of [prepared, prepared.share()]) {
      await assert.rejects(createProgram({ prepared: input, expectedExports: wrong }),
        error => error.phase === "program-validation" && /signature/.test(error.cause.message));
    }
    assert.equal(s.instances, 0);
    const program = await createProgram({ prepared, expectedExports: expected() });
    program.dispose();
    assert.equal(s.disposed, 1);
  }));

test("abort during deferred creation disposes the late instance instead of handing it off", async () =>
  fixture(async (s) => {
    const controller = new AbortController(),
      reason = { cancelled: true };
    Object.defineProperty(s.options, "signal", { value: controller.signal });
    const pending = createProgram(s.options);
    const rejected = assert.rejects(
      pending,
      (e) => e.name === "AbortError" && e.cause === reason,
    );
    await s.started.promise;
    controller.abort(reason);
    s.creation.resolve(s.runtime);
    await rejected;
    assert.equal(s.disposed, 1);
    assert.equal(s.calls, 0);
  }));

for (const [name, change] of [
  [
    "missing declaration",
    (e) => {
      e["Dependency.run"] = e["Root.run"];
    },
  ],
  [
    "convenience alias",
    (e) => {
      e.run = e["Root.run"];
      delete e["Root.run"];
    },
  ],
  [
    "argument count",
    (e) => {
      e["Root.run"].args.push(nat);
    },
  ],
  [
    "result type",
    (e) => {
      e["Root.run"].result = primitiveBoundary("string", "string");
    },
  ],
  [
    "effect",
    (e) => {
      e["Root.run"].effect = "runtime";
    },
  ],
])
  test(`strict admission rejects ${name} before runtime creation`, async () =>
    fixture(async (s) => {
      const exports = expected();
      change(exports);
      await assert.rejects(
        createProgram({ ...s.options, expectedExports: exports }),
        (e) => e.phase === "program-validation",
      );
      assert.equal(s.instances, 0);
      assert.equal(s.calls, 0);
      assert.ok(s.requests.some((r) => r.path === "/program.virres"));
    }));

test("selected calls keep the program export boundary and disposal checks", async () =>
  fixture(async (s) => {
    const options = { argumentRepresentation: "json-safe-v1" };
    const input = { amount: "9007199254740993" };
    let calls = 0;
    s.runtime.callWith = (selected, declaration, ...args) => {
      calls++;
      assert.equal(selected, options);
      assert.equal(declaration, "Root.run");
      assert.deepEqual(args, [input]);
      return 42n;
    };
    s.creation.resolve(s.runtime);
    const program = await createProgram(s.options);
    assert.equal(program.callWith(options, "Root.run", input), 42n);
    assert.throws(() => program.callWith(options, "Dependency.hidden", input), /unknown program export/);
    assert.equal(calls, 1);
    program.dispose();
    assert.throws(() => program.callWith(options, "Root.run", input), /program has been disposed/);
    assert.equal(calls, 1);
  }));

test("expected full name and signature snapshot survive caller mutation", async () =>
  fixture(async (s) => {
    const exports = expected(),
      saved = structuredClone(exports);
    s.manifest.exports[0].args = [{ name: "display parameter", type: nat }];
    exports["Root.run"].args = [structuredClone(nat)];
    const pending = createProgram({ ...s.options, expectedExports: exports });
    exports["Root.run"].args[0].native.type.tag = "string";
    await s.started.promise;
    s.creation.resolve(s.runtime);
    const program = await pending;
    assert.equal(program.call("Root.run"), 42n);
    assert.throws(
      () => program.call("Dependency.hidden"),
      /unknown program export Dependency.hidden/,
    );
    assert.throws(() => program.call("run"), /unknown program export run/);
    assert.equal(program.status, "active");
    program.dispose();
    program.dispose();
    assert.equal(s.disposed, 1);
    assert.deepEqual(saved, {
      "Root.run": { args: [], result: { ...nat }, effect: "pure" },
    });
  }));

for (const value of [
  null,
  [],
  { "Root.run": {} },
  {
    "Root.run": { args: [], result: nat },
  },
])
  test(`malformed expectation rejects before I/O: ${JSON.stringify(value)}`, async () =>
    fixture(async (s) => {
      await assert.rejects(
        createProgram({ ...s.options, expectedExports: value }),
        (e) => e.phase === "program-validation",
      );
      assert.equal(s.requests.length, 0);
      assert.equal(s.instances, 0);
    }));

test("already aborted request performs no I/O/allocation or listener registration", async () =>
  fixture(async (s) => {
    const { controller, listeners } = trackedController();
    const reason = { reason: "stop" };
    controller.abort(reason);
    await assert.rejects(
      createProgram({ ...s.options, signal: controller.signal }),
      (e) => e.name === "AbortError" && e.cause === reason,
    );
    assert.equal(s.requests.length, 0);
    assert.equal(s.instances, 0);
    assert.equal(listeners.size, 0);
  }));

for (const path of [
  "/runtime/bundle.json",
  "/program.virres",
  "/runtime/runtime.wasm",
])
  test(`abort while fetching ${path} cancels acquired request and detaches`, async () =>
    fixture(async (s) => {
      const waiting = deferred(),
        { controller, listeners } = trackedController();
      let requestSignal;
      s.fetchOverride = (url, options) => {
        if (new URL(url).pathname !== path) return s.respond(url);
        requestSignal = options.signal;
        waiting.resolve();
        return new Promise((_, reject) =>
          options.signal.addEventListener(
            "abort",
            () => reject(options.signal.reason),
            { once: true },
          ),
        );
      };
      const pending = createProgram({
        ...s.options,
        signal: controller.signal,
      });
      const rejected = assert.rejects(pending, (e) => e.name === "AbortError");
      await waiting.promise;
      controller.abort();
      await rejected;
      assert.equal(requestSignal.aborted, true);
      assert.equal(listeners.size, 0);
      assert.equal(s.instances, 0);
    }));

for (const [heldPath, phase] of [
  ["/runtime/bundle.json", "runtime-manifest"],
  ["/program.virres", "program-pack"],
]) {
  test(`abort reports the still-pending ${phase}`, async () => fixture(async s => {
    const { controller, listeners } = trackedController();
    const siblingHashed = deferred();
    const decoder = new TextDecoder();
    const digest = crypto.subtle.digest.bind(crypto.subtle);
    mock.method(crypto.subtle, "digest", async (algorithm, bytes) => {
      const result = await digest(algorithm, bytes);
      if (decoder.decode(bytes).startsWith("vir-resource-bundle-v2\n"))
        siblingHashed.resolve();
      return result;
    });
    s.fetchOverride = (url, { signal }) => new URL(url).pathname === heldPath
      ? new Promise((_, reject) => signal.addEventListener("abort",
        () => reject(signal.reason), { once: true }))
      : s.respond(url);
    const reason = new Error("cancel remaining fetch");
    const pending = createProgram({ ...s.options, signal: controller.signal });
    const rejected = assert.rejects(pending, error =>
      error.name === "AbortError" && error.phase === phase && error.cause === reason);
    await siblingHashed.promise;
    // Let the sibling finish its post-digest manifest or pack validation.
    await new Promise(resolve => setImmediate(resolve));
    controller.abort(reason);
    await rejected;
    assert.equal(s.instances, 0);
    assert.equal(listeners.size, 0);
  }));
}

for (const [file, cancellation] of [
  ["dependency.irpkg", "abort"],
  ["set.json", "timeout"],
]) {
  test(`${cancellation} during the ${file} digest starts no further digests`, async () => fixture(async s => {
    const { controller, listeners } = trackedController();
    const target = s.programFiles.get(file);
    const entered = deferred(), release = deferred();
    const digest = crypto.subtle.digest.bind(crypto.subtle);
    let stopped = false, lateDigests = 0;
    mock.method(crypto.subtle, "digest", async (algorithm, bytes) => {
      if (stopped) lateDigests++;
      const result = digest(algorithm, bytes);
      if (bytes.length === target.length && target.every((byte, index) => byte === bytes[index])) {
        entered.resolve();
        await release.promise;
      }
      return result;
    });
    const reason = new Error("cancel pack digest");
    const pending = createProgram({ ...s.options, signal: controller.signal });
    const rejected = assert.rejects(pending, error => error.phase === "integrity" &&
      (cancellation === "abort"
        ? error.name === "AbortError" && error.cause === reason
        : error.name === "TimeoutError" && /resource acquisition timeout/.test(error.cause.message)));
    await entered.promise;
    stopped = true;
    if (cancellation === "abort") controller.abort(reason);
    else [...s.timers.values()][0].callback();
    release.resolve();
    await rejected;
    assert.equal(lateDigests, 0);
    assert.equal(s.instances, 0);
    assert.equal(listeners.size, 0);
  }));
}

for (const cleanup of [
  new Error("cleanup"),
  undefined,
  null,
  { raw: "cleanup" },
])
  test(`cancellation keeps own readonly cleanup diagnostic (${String(cleanup)})`, async () =>
    fixture(async (s) => {
      const { controller, listeners } = trackedController(),
        reason = { raw: "abort" };
      s.runtime.dispose = () => {
        s.disposed++;
        throw cleanup;
      };
      const pending = createProgram({
        ...s.options,
        signal: controller.signal,
      });
      const rejected = assert.rejects(pending, (e) => {
        assert.equal(e.name, "AbortError");
        assert.equal(e.cause, reason);
        assert.equal(Object.hasOwn(e, "cleanupError"), true);
        assert.equal(e.cleanupError, cleanup);
        assert.equal(
          Object.getOwnPropertyDescriptor(e, "cleanupError").writable,
          false,
        );
        return true;
      });
      await s.started.promise;
      controller.abort(reason);
      s.creation.resolve(s.runtime);
      await rejected;
      assert.equal(s.disposed, 1);
      assert.equal(listeners.size, 0);
    }));

test("post-handoff abort owns nothing; explicit throwing disposal is terminal and attempted once", async () =>
  fixture(async (s) => {
    const { controller, listeners } = trackedController(),
      raw = { cleanup: true };
    s.creation.resolve(s.runtime);
    const program = await createProgram({
      ...s.options,
      signal: controller.signal,
      expectedExports: expected(),
    });
    assert.equal(listeners.size, 0);
    assert.equal(s.timers.size, 0);
    controller.abort();
    assert.equal(program.call("Root.run"), 42n);
    assert.equal(s.disposed, 0);
    s.runtime.dispose = () => {
      s.disposed++;
      throw raw;
    };
    assert.throws(
      () => program.dispose(),
      (e) => e === raw,
    );
    assert.equal(program.status, "disposed");
    program.dispose();
    assert.equal(s.disposed, 1);
  }));

test("timeout stays primary when creation settles and a later caller abort arrives during throwing cleanup", async () =>
  fixture(async (s) => {
    const controller = new AbortController(),
      cleanup = { raw: true };
    s.runtime.dispose = () => {
      s.disposed++;
      controller.abort("late");
      throw cleanup;
    };
    const pending = createProgram({ ...s.options, signal: controller.signal });
    const rejected = assert.rejects(
      pending,
      (e) =>
        e.name === "TimeoutError" &&
        e.phase === "runtime-creation" &&
        e.cleanupError === cleanup,
    );
    await s.started.promise;
    assert.equal([...s.timers.values()][0].delay, 120000);
    [...s.timers.values()][0].callback();
    s.creation.resolve(s.runtime);
    await rejected;
    assert.equal(s.disposed, 1);
  }));

test("non-cancellation error preserves raw primary cause and secondary cleanup, without inspecting either", async () =>
  fixture(async (s) => {
    const controller = new AbortController(),
      raw = new Proxy(
        {},
        {
          get() {
            throw new Error("must not inspect raw cause");
          },
        },
      );
    s.runtime.installIrPackageSetBytes = () => {};
    s.runtime.interfaceManifest = {
      get exports() {
        throw raw;
      },
    };
    s.runtime.dispose = () => {
      s.disposed++;
      controller.abort("late");
      throw undefined;
    };
    s.creation.resolve(s.runtime);
    await assert.rejects(
      createProgram({ ...s.options, signal: controller.signal }),
      (e) =>
        e instanceof ProgramCreationError && e.name === "ProgramCreationError" &&
        e.phase === "program-validation" &&
        e.cause === raw &&
        Object.hasOwn(e, "cleanupError") &&
        e.cleanupError === undefined,
    );
    assert.equal(s.disposed, 1);
  }));

for (const order of [
  [0, 1],
  [1, 0],
])
  test(`independent attempts with aborted A and healthy B (${order})`, async () =>
    fixture(async (s) => {
      const attempts = [deferred(), deferred()],
        starts = [deferred(), deferred()];
      const disposed = [0, 0];
      let next = 0;
      s.instantiate = () => {
        const i = next++;
        starts[i].resolve();
        return attempts[i].promise;
      };
      const controllers = [new AbortController(), new AbortController()];
      const pendingA = createProgram({
        ...s.options,
        signal: controllers[0].signal,
      });
      const rejectedA = assert.rejects(
        pendingA,
        (e) => e.name === "AbortError",
      );
      await starts[0].promise;
      const pendingB = createProgram({
        ...s.options,
        signal: controllers[1].signal,
      });
      await starts[1].promise;
      controllers[0].abort();
      for (const i of order)
        attempts[i].resolve({
          ...s.runtime,
          dispose() {
            disposed[i]++;
          },
        });
      await rejectedA;
      const program = await pendingB;
      assert.deepEqual(disposed, [1, 0]);
      assert.equal(program.call("Root.run"), 42n);
      program.dispose();
      assert.deepEqual(disposed, [1, 1]);
    }));

test("late runtime rejection after cancellation retains abort reason and cannot invent an owned instance", async () =>
  fixture(async (s) => {
    const controller = new AbortController(),
      reason = { cancel: true };
    const pending = createProgram({ ...s.options, signal: controller.signal });
    const rejected = assert.rejects(
      pending,
      (e) =>
        e.name === "AbortError" &&
        e.cause === reason &&
        !Object.hasOwn(e, "cleanupError"),
    );
    await s.started.promise;
    controller.abort(reason);
    s.creation.reject({ raw: "creation failure" });
    await rejected;
    assert.equal(s.disposed, 0);
  }));

test("same arity with wrong argument type rejects at admission", async () =>
  fixture(async (s) => {
    s.manifest.exports[0].args = [{ name: "n", type: nat }];
    const exports = expected();
    exports["Root.run"].args = [primitiveBoundary("string", "string")];
    await assert.rejects(
      createProgram({ ...s.options, expectedExports: exports }),
      (e) => e.phase === "program-validation",
    );
    assert.equal(s.instances, 0);
  }));

test("a replacement export list cannot supply the validated root's call slots", async () =>
  fixture(async (s) => {
    s.creation.resolve({
      ...s.runtime,
      installIrPackageSetBytes() {},
      interfaceManifest: structuredClone(s.manifest),
    });
    await assert.rejects(
      createProgram({ ...s.options, expectedExports: expected() }),
      (error) => error.phase === "program-validation" &&
        /installed program exports differ/.test(error.cause.message),
    );
    assert.equal(s.instances, 1);
    assert.equal(s.disposed, 1);
  }));

test("abort at the final installed-interface boundary cannot race a successful handoff", async () =>
  fixture(async (s) => {
    const controller = new AbortController();
    const entries = s.manifest.exports;
    s.runtime.installIrPackageSetBytes = () => {};
    s.runtime.interfaceManifest = {
      get exports() {
        controller.abort("at handoff");
        return entries;
      },
    };
    s.creation.resolve(s.runtime);
    await assert.rejects(
      createProgram({ ...s.options, signal: controller.signal }),
      (e) => e.name === "AbortError" && e.cause === "at handoff",
    );
    assert.equal(s.disposed, 1);
  }));
