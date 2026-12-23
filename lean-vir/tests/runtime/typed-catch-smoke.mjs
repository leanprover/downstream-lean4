/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import { pathToFileURL } from "node:url";
import { cp, mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import vm from "node:vm";
import { IR_PACKAGE_SECTION, readIrPackageInfo, replaceIrPackageManifest } from "../../scripts/packages/irpkg-format.mjs";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { recoverable } from "../../web/src/runtime/recoverable.js";
import { registerHostCallRollback } from "../../web/src/host-boundary.js";
import { readUleb, sectionBytes } from "./irpkg-fixture.mjs";
import { assert, generateIrPackage, join, readFile } from "./shared.mjs";

const temp = await mkdtemp(join(tmpdir(), "vir-typed-catch-"));
try {
  const pkg = join(temp, "typed.irpkg");
  await generateIrPackage("TypedCatch", new URL("TypedCatch.lean", import.meta.url), pkg, "marked");
  const startup = join(temp, "startup.irpkg");
  await generateIrPackage("TypedCatchStartup", new URL("TypedCatchStartup.lean", import.meta.url), startup, "marked");
  const startupBytes = await readFile(startup);
  // Simulate a browser bundle with a separate copy of the provider modules.
  const second = join(temp, "second");
  await cp(new URL("../../web/src/", import.meta.url), second, { recursive: true });
  await writeFile(join(second, "package.json"), '{"type":"module"}');
  const { createBrowserHostBindings } = await import(pathToFileURL(join(second, "vir-host-bindings.js")));
  for (const name of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    const wasmBytes = await readFile(new URL("../../web/public/" + name, import.meta.url));
    const input = { wasmBytes, irPackageSet: [await readFile(pkg)] };
    await checkLayouts(name, input);
    await checkProviders(name, input, createBrowserHostBindings);
    await check(name, input, createBrowserHostBindings);
    await checkLifetime(name, input);
    await checkStartup(name, wasmBytes, startupBytes);
  }
} finally {
  await rm(temp, { recursive: true, force: true });
}

async function checkLayouts(name, { wasmBytes, irPackageSet: [bytes] }) {
  const runtime = await createVirRuntime({ wasmBytes });
  const manifest = readIrPackageInfo(bytes).manifest;
  const mutate = (change, message) => {
    const copy = structuredClone(manifest);
    change(copy);
    const altered = replaceIrPackageManifest(bytes, copy);
    assert.throws(() => runtime.loadIrPackageSetBytes([altered]), message);
    assert.equal(runtime.interfaceManifest, null);
    assert.equal(runtime.failure, null);
  };
  const entry = (m, id) => m.exports.find(e => e.entry === "TypedCatch." + id);
  try {
    mutate(m => { entry(m, "direct").effect = "pure"; }, /export .* effect/);
    // Lean's IO has the world arity of RuntimeM but another error layout. No
    // package interface may declare it.
    for (const change of [
      m => { entry(m, "direct").effect = "io"; },
      m => { m.hostImports.find(h => h.target === "test.probe").effect = "io"; },
    ]) {
      const copy = structuredClone(manifest);
      change(copy);
      assert.throws(() => replaceIrPackageManifest(bytes, copy), /effect must be one of/);
    }
    // Nested signatures are validated by the manifest codec itself.
    const invalid = structuredClone(manifest);
    const outer = entry(invalid, "nestedCallback").result.native.metadata.signature;
    outer.result.metadata.signature.effect = "unknown";
    assert.throws(() => replaceIrPackageManifest(bytes, invalid), /effect must be one of/);
    const altered = Uint8Array.from(bytes);
    const table = sectionBytes(altered, IR_PACKAGE_SECTION.EXPORT_SUMMARIES);
    const firstName = readUleb(table, readUleb(table).offset);
    for (const tag of [1, 3]) {
      table[firstName.offset] = tag;
      assert.throws(() => runtime.loadIrPackageSetBytes([altered]),
        new RegExp(`invalid call effect tag ${tag}`));
    }
    runtime.loadIrPackageSetBytes([bytes]);
    assert.equal(runtime.call("TypedCatch.plainLean"), true);
    console.log(name, "invalid call effects rejected before initialization PASS");
  } finally {
    runtime.dispose();
  }
}

async function checkProviders(name, input, createBrowserHostBindings) {
  const bare = await createVirRuntime({ ...input, defaultHostBindings: null });
  try {
    assert.equal(bare.interfaceManifest.hostImports.some(h => h.target === "js.rethrow"), false);
    const alias = bare.interfaceManifest.exports.find(e => e.entry === "TypedCatch.explicitThrow");
    assert.equal(alias.effect, "runtime");
    const error = new Error("original");
    assert.throws(() => bare.call("TypedCatch.explicitThrow", error), e => e === error);
    assert.throws(() => bare.call("TypedCatch.explicitThrow", undefined),
      e => Object.hasOwn(e, "cause") && e.cause === undefined);
    assert.equal(bare.hostState.resourceRootCounts().active, 0);
    assert.equal(bare.call("TypedCatch.plainLean"), true);
  } finally {
    bare.dispose();
  }

  const split = await createVirRuntime({ ...input, defaultHostBindings: createBrowserHostBindings });
  try {
    assert.deepEqual(split.call("TypedCatch.checked", "{"), []);
    assert.deepEqual(split.call("TypedCatch.checked", "[1]"), [1]);
    assert.ok(split.call("TypedCatch.decode", "%ZZ") instanceof URIError);
    assert.equal(split.hostState.resourceRootCounts().active, 0);
  } finally {
    split.dispose();
  }
  console.log(name, "escape without bindings and separately bundled providers PASS");
}

async function check(name, input, createBrowserHostBindings) {
  const events = [];
  const original = new TypeError("identity");
  const rollbackFailure = new Error("rollback failed");
  const cleanupFailure = new Error("finally failed");
  const outerFailure = new Error("outer failed");
  let mode = "throw";
  const runtime = await createVirRuntime({
    ...input,
    hostBindings: {
      "test.record": recoverable(() => {
        events.push("finally");
        if (mode === "cleanup" || mode === "both") throw cleanupFailure;
        if (mode === "reenter") assert.deepEqual(call("checked", "{"), []);
      }),
      "test.caught": () => { events.push("catch"); },
      "test.outer": recoverable(() => {
        events.push("outer");
        if (mode === "both") throw outerFailure;
      }),
      "test.throw": recoverable(value => { throw value; }),
      "test.probe": recoverable(() => {
        registerHostCallRollback(() => {
          events.push("rollback");
          if (mode === "broken") throw rollbackFailure;
        });
        if (mode === "promise") return Promise.resolve(true);
        if (mode === "bad-result") return "not a boolean";
        if (mode === "success") return true;
        throw original;
      }),
    },
  });
  const call = (op, ...args) => runtime.call("TypedCatch." + op, ...args);
  try {
    for (const op of ["checked", "checkedDOM"]) {
      assert.deepEqual(call(op, "{"), []);
      assert.deepEqual(call(op, "[1]"), [1]);
      assert.equal(call(op, "null"), null);
    }
    assert.equal(call("decode", "%2F"), "/");
    assert.ok(call("decode", "%ZZ") instanceof URIError);
    assert.equal(call("both", original, true), 42);
    assert.equal(call("plainLean"), true);
    assert.deepEqual(call("orElse", "{"), []);
    assert.deepEqual(call("orElse", "[2]"), [2]);
    assert.throws(() => call("escapeLean"), /ordinary Lean error/);
    for (const text of ["{", "null"]) {
      assert.equal(call("cleanup", text), true);
      for (const op of ["innerFinally", "outerFinally"]) {
        assert.equal(call(op, text), text === "null");
        assert.deepEqual(events.splice(0), ["finally"]);
      }
    }
    console.log(name, "JSON, URI, untyped catch, mixed Lean and JS errors, nested finally PASS");

    // What a handler reads from a thrown value: e.name?, e.message, e.as? Js.Error.
    const throwing = new Proxy({}, { get() { throw new Error("getter"); } });
    const frameError = new (vm.runInNewContext("RangeError"))("other realm");
    const cases = [
      [new TypeError("bad type"), "TypeError|bad type|true"],
      [new DOMException("bad selector", "SyntaxError"), "SyntaxError|bad selector|true"],
      [frameError, "RangeError|other realm|true"],
      [{ name: "Custom", message: "plain object" }, "Custom|plain object|false"],
      ["oops", "-|oops|false"],
      [42, "-|42|false"],
      [null, "-|null|false"],
      [undefined, "-|undefined|false"],
      [throwing, "-|[object Object]|false"],
    ];
    for (const [value, expected] of cases) assert.equal(call("inspect", value), expected);
    assert.equal(call("inspectLean"), "Error|lean message|false");
    const created = call("leanErrorToJs");
    assert.ok(created instanceof Error);
    assert.equal(created.message, "lean message");
    assert.equal(call("thrownToJs", original), original);
    assert.equal(call("nullOnSyntaxError", "{"), null);
    assert.deepEqual(call("nullOnSyntaxError", "[3]"), [3]);
    console.log(name, "error name, message, instanceof Error and toJs PASS");

    const nested = call("nestedCallback");
    assert.throws(() => nested(0n), /outer Lean error/);
    const inner = nested(1n);
    assert.throws(() => inner(original), e => e === original);
    const callback = call("escapeCallback");
    const baseline = runtime.hostState.resourceRootCounts().active;
    for (const value of [original, {}, 0, false, "x", null, undefined, Symbol("test")]) {
      assert.equal(call("both", value, false), value);
    }
    for (let i = 0; i < 100; ++i) {
      assert.equal(call("both", original, false), original);
      assert.throws(() => call("rethrow", original), e => e === original);
      assert.throws(() => runtime.callTimed("TypedCatch.rethrow", original), e => e === original);
      assert.throws(() => callback(original), e => e === original);
    }
    assert.throws(() => call("rethrow", undefined), e => e instanceof Error &&
      Object.hasOwn(e, "cause") && e.cause === undefined);
    assert.equal(runtime.hostState.resourceRootCounts().active, baseline);
    console.log(name, "raw values and 100 rounds of named, timed and callback escape PASS");

    assert.equal(call("ordered"), original);
    assert.deepEqual(events.splice(0), ["rollback", "finally", "catch"]);
    mode = "cleanup";
    assert.equal(call("ordered"), cleanupFailure);
    assert.deepEqual(events.splice(0), ["rollback", "finally", "catch"]);
    for (mode of ["throw", "cleanup", "both", "reenter"]) {
      const expected = mode === "both" ? outerFailure : mode === "cleanup" ? cleanupFailure : original;
      assert.equal(call("deep"), expected);
      assert.deepEqual(events.splice(0), ["rollback", "finally", "outer", "catch"]);
    }
    for (mode of ["broken", "promise", "bad-result"]) {
      assert.throws(() => call("ordered"), error => {
        if (mode === "broken") {
          assert.ok(error instanceof AggregateError);
          assert.deepEqual(error.errors, [original, rollbackFailure]);
        } else if (mode === "promise") assert.match(error.message, /Promise/);
        else assert.match(error.message, /bool/i);
        return true;
      });
      assert.deepEqual(events.splice(0), ["rollback"]);
    }
    mode = "success";
    assert.equal(call("ordered"), true);
    assert.deepEqual(events, ["finally"]);
    assert.equal(runtime.hostState.callError, null);
    assert.equal(runtime.hostState.resourceRootCounts().active, baseline);
    assert.equal(runtime.failure, null);
    console.log(name, "rollback order, broken rollback, Promise and lowering quarantine, reuse PASS");
  } finally {
    runtime.dispose();
  }

  const override = await createVirRuntime({
    ...input,
    hostBindings: {
      "js.json.parse": () => { throw original; },
      "test.throw": () => {},
      "test.caught": () => {},
      "test.outer": () => {},
      "test.record": () => {},
      "test.probe": () => true,
    },
  });
  try {
    assert.throws(() => override.call("TypedCatch.checked", "{"), e => e === original);
    console.log(name, "override keeps its own recovery policy PASS");
  } finally {
    override.dispose();
  }

  const builtInParse = createBrowserHostBindings()["js.json.parse"];
  let wrappedCalls = 0;
  const wrapped = await createVirRuntime({
    ...input,
    hostBindings: {
      "js.json.parse": text => {
        wrappedCalls += 1;
        return builtInParse(text);
      },
      "test.throw": () => {},
      "test.caught": () => {},
      "test.outer": () => {},
      "test.record": () => {},
      "test.probe": () => true,
    },
  });
  try {
    // Wrapping a built-in drops function-identity opt-in; neither typed nor
    // untyped Lean catch can rescue the original JS invocation.
    assert.throws(() => wrapped.call("TypedCatch.checked", "{"), SyntaxError);
    assert.equal(wrappedCalls, 1);
    assert.throws(() => wrapped.call("TypedCatch.orElse", "{"), SyntaxError);
    assert.equal(wrappedCalls, 2);
    assert.equal(wrapped.failure, null);
    assert.equal(wrapped.hostState.callError, null);
    assert.equal(wrapped.hostState.resourceRootCounts().active, 0);
    assert.equal(wrapped.call("TypedCatch.plainLean"), true);
    assert.deepEqual(wrapped.call("TypedCatch.checked", "[1]"), [1]);
    assert.equal(wrappedCalls, 3);
    console.log(name, "wrapped built-in loses opt-in, Lean catch cannot rescue, subsequent call works PASS");
  } finally {
    wrapped.dispose();
  }
}

async function checkLifetime(name, input) {
  for (const mode of ["dispose", "rollback", "cleanup", "trap", "swallowed"]) {
    const fatal = mode === "trap" || mode === "swallowed";
    for (const eligible of mode === "cleanup" ? [true] : [true, false]) {
      for (const op of mode === "cleanup" || fatal ? ["deep"] : ["direct", "deep"]) {
        const events = [];
        const original = new Error("provider failed");
        const probe = () => {
          registerHostCallRollback(() => {
            events.push("rollback");
            if (mode === "rollback") runtime.dispose();
          });
          if (mode === "dispose") runtime.dispose();
          if (fatal) {
            try {
              runtime.call("TypedCatch.trap", 1n);
            } catch (error) {
              if (mode === "trap") throw error;
            }
          }
          throw original;
        };
        const runtime = await createVirRuntime({
          ...input,
          hostBindings: {
            "test.throw": value => { throw value; },
            "test.probe": eligible ? recoverable(probe) : probe,
            "test.record": () => {
              events.push("cleanup");
              if (mode === "cleanup") runtime.dispose();
            },
            "test.outer": () => { events.push("outer"); },
            "test.caught": () => { events.push("catch"); },
          },
        });
        try {
          const label = [name, mode, eligible, op].join(" ");
          const invoke = () => runtime.call("TypedCatch." + op);
          if (fatal) {
            assert.throws(invoke, e => e === runtime.failure && /unreachable code/.test(e.message), label);
            assert.throws(invoke, /fresh runtime/, label);
          } else {
            const cleanup = mode === "cleanup" && eligible;
            assert.throws(invoke, cleanup ? /disposed/ : e => e === original, label);
            assert.equal(runtime.disposed, true, label);
            assert.equal(runtime.failure, null, label);
            assert.throws(invoke, /disposed/, label);
          }
          assert.deepEqual(events, mode === "cleanup" ? ["rollback", "cleanup"] : ["rollback"], label);
        } finally {
          runtime.dispose();
        }
      }
    }
  }
  console.log(name, "disposal and nested trap precedence PASS");
}

async function checkStartup(name, wasmBytes, bytes) {
  for (const useIO of [true, false]) {
    const original = new Error("startup JS failure");
    let calls = 0;
    const runtime = await createVirRuntime({
      wasmBytes, irPackageSet: [bytes],
      hostBindings: {
        "test.startup.useIO": () => { calls++; return useIO; },
        "test.startup.original": () => original,
      },
    });
    try {
      // A second attempt must replay the failure without rerunning the hook.
      let first;
      for (let i = 0; i < 2; ++i) {
        assert.throws(() => runtime.runStartupEntries(), error => {
          if (i === 0) first = error;
          assert.equal(error, first);
          return useIO ? /startup Lean failure/.test(error.message) : error === original;
        });
      }
      assert.equal(calls, 1);
      assert.equal(runtime.call("TypedCatchStartup.reactCatch", "{"), true);
      assert.equal(runtime.call("TypedCatchStartup.reactCatch", "{}"), false);
      assert.equal(runtime.hostState.resourceRootCounts().active, 0);
      assert.equal(runtime.failure, null);
    } finally {
      runtime.dispose();
    }
  }
  console.log(name, "startup IO and JS failures, replay, ReactM catch and reuse PASS");
}
