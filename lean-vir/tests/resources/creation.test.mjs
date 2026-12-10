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
import { VIR_COMPATIBILITY_VERSION } from "../../web/src/runtime/versions.js";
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
        builder.onLoad({ filter: /\/vir-runtime\.js$/ }, () => ({
          contents:
            "export const createVirRuntimeFactory = options => globalThis.resourceCreationTest.factory(options);",
        }));
        builder.onLoad({ filter: /\/runtime\/ir-package\.js$/ }, () => ({
          contents:
            "export const IR_PACKAGE_VERSION = 11; export const validateIrPackageSetMembers = () => ({manifests: [globalThis.resourceCreationTest.manifest]});",
        }));
      },
    },
  ],
});
const { createProgram } = await import(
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

test("the documented independent contract creates a program through the public loader", async () =>
  fixture(async (s) => {
    const guide = readFileSync(new URL("../../docs/guides/RESOURCE_LIFETIME.md", import.meta.url), "utf8");
    const source = guide.match(/<!-- resource-contract-example -->\s*```js\n([\s\S]*?)\n```/)[1];
    const string = primitiveBoundary("string", "string");
    s.manifest.exports = [{
      entry: "Client.Program.greet", args: [{ name: "name", type: string }],
      result: string, effect: "pure",
    }];
    s.runtime.interfaceManifest = s.manifest;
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

test("URL loading snapshots host options and forwards their original values to the factory", async () =>
  fixture(async (s) => {
    const hostBindings = { "test.label": () => "user" };
    const defaultHostBindings = null;
    const imports = () => ({});
    const options = { ...s.options, hostBindings, defaultHostBindings, imports };
    s.creation.resolve(s.runtime);
    const pending = createProgram(options);
    options.hostBindings = {};
    options.defaultHostBindings = () => ({});
    options.imports = {};
    const program = await pending;
    try {
      assert.equal(s.factoryOptions.hostBindings, hostBindings);
      assert.equal(s.factoryOptions.defaultHostBindings, null);
      assert.equal(s.factoryOptions.imports, imports);
      await assert.rejects(
        s.factoryOptions.fetchBytes(new URL("http://vir.test/unverified")),
        /outside verified inventory/,
      );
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
      assert.equal(s.factoryOptions.hostBindings, hostBindings);
      assert.equal(s.factoryOptions.defaultHostBindings, null);
      assert.equal(s.factoryOptions.imports, imports);
    } finally { program.dispose(); }
  }));

test("URL loading leaves omitted host options absent from the factory configuration", async () =>
  fixture(async (s) => {
    const inherited = { hostBindings: {}, defaultHostBindings: null, imports: () => ({}) };
    const options = Object.assign(Object.create(inherited), s.options);
    s.creation.resolve(s.runtime);
    const program = await createProgram(options);
    try {
      for (const key of Object.keys(inherited))
        assert.equal(Object.hasOwn(s.factoryOptions, key), false, key);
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

async function fixture(body) {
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
            ["runtime.js", "export {}", "text/javascript"],
            ["runtime.wasm", runtimeWasm, "application/wasm"],
            ...runtimeNotices.map((path) => [path, `notice for ${path}`, "text/plain"]),
          ]
        : [
            ["set.json", "{}", "application/json"],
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
    factory(options) {
      state.factoryOptions = options;
      return {
        async fetchIrPackageSet(url) {
          const members = await Promise.all(["dependency.irpkg", "root.irpkg"].map(async path => ({
            bytes: await options.fetchBytes(new URL(path, url)),
          })));
          return { members };
        },
        async instantiate() {
          state.instances++;
          started.resolve();
          return creation.promise;
        },
      };
    },
    runtime: {
      failure: null,
      installIrPackageSetBytes() {},
      interfaceManifest: {
        exports: [
          structuredClone(entry),
          { ...entry, entry: "Root.extra" },
          {
            ...entry,
            entry: "Dependency.hidden",
          },
        ],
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
        assert.equal(error.name, contract.name ?? "Error");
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
    }));
  }
}

test("wrong ABI is rejected before runtime creation", async () =>
  fixture(async (s) => {
    const exports = expected();
    exports["Root.run"].result = primitiveBoundary("string", "string");
    // The public option is recognized by own-property presence, not enumeration.
    Object.defineProperty(s.options, "expectedExports", { value: exports });
    s.creation.resolve(s.runtime);
    await assert.rejects(
      createProgram(s.options),
      (e) => e.phase === "program-validation",
    );
    assert.equal(s.instances, 0);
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
      e["Root.run"].effect = "io";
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
    s.runtime.interfaceManifest.exports[0].args = [
      { name: "other display name", type: nat },
    ];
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
        e.name === "Error" &&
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
      s.factory = (options) => ({
        async fetchIrPackageSet(url) {
          const members = await Promise.all(["dependency.irpkg", "root.irpkg"].map(async path => ({
            bytes: await options.fetchBytes(new URL(path, url)),
          })));
          return { members };
        },
        async instantiate() {
          const i = next++;
          starts[i].resolve();
          return attempts[i].promise;
        },
      });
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

test("installed interface is checked again and rejected instances are disposed", async () =>
  fixture(async (s) => {
    s.creation.resolve({
      ...s.runtime,
      interfaceManifest: {
        exports: [
          {
            ...entry,
            result: primitiveBoundary("string", "string"),
          },
        ],
      },
    });
    await assert.rejects(
      createProgram({ ...s.options, expectedExports: expected() }),
      (error) => error.phase === "program-validation",
    );
    assert.equal(s.instances, 1);
    assert.equal(s.disposed, 1);
  }));

test("abort at the final installed-interface boundary cannot race a successful handoff", async () =>
  fixture(async (s) => {
    const controller = new AbortController();
    const entries = s.runtime.interfaceManifest.exports;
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
