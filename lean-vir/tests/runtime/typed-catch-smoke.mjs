/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import { spawnSync } from "node:child_process";
import { pathToFileURL } from "node:url";
import { cp, mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import vm from "node:vm";
import { IR_PACKAGE_SECTION, readIrPackageInfo, replaceIrPackageManifest } from "../../scripts/packages/irpkg-format.mjs";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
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
  const secondHostBindings = await import(pathToFileURL(join(second, "vir-host-bindings.js")));
  for (const name of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    const wasmUrl = new URL("../../web/public/" + name, import.meta.url);
    const wasmBytes = await readFile(wasmUrl);
    const input = { wasmBytes, irPackageSet: [await readFile(pkg)] };
    await checkLayouts(name, input);
    await checkProviders(name, input, secondHostBindings);
    await check(name, input, secondHostBindings);
    await checkBrokenRollbackFaults(name, input);
    await checkSplitSdkConversionRollback(name, input, secondHostBindings);
    await checkRootTableExhaustion(name, temp, wasmUrl.pathname, pkg);
    await checkLifetime(name, input);
    await checkStartup(name, wasmBytes, startupBytes);
  }
} finally {
  await rm(temp, { recursive: true, force: true });
}

function makeSilentProxy() {
  const traps = [];
  const proxy = new Proxy({}, {
    get(_t, prop) { traps.push(`get:${String(prop)}`); throw new Error("proxy trap"); },
    getPrototypeOf() { traps.push("getPrototypeOf"); throw new Error("proxy trap"); },
    has(_t, prop) { traps.push(`has:${String(prop)}`); throw new Error("proxy trap"); },
    ownKeys() { traps.push("ownKeys"); throw new Error("proxy trap"); },
    getOwnPropertyDescriptor(_t, prop) { traps.push(`gopd:${String(prop)}`); throw new Error("proxy trap"); },
  });
  return { proxy, traps };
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
    for (const change of [
      m => { entry(m, "direct").effect = "io"; },
      m => { m.hostImports.find(h => h.target === "test.probe").effect = "io"; },
    ]) {
      const copy = structuredClone(manifest);
      change(copy);
      assert.throws(() => replaceIrPackageManifest(bytes, copy), /effect must be one of/);
    }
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

async function checkProviders(name, input, { createBrowserHostBindings }) {
  const bare = await createVirRuntime({ ...input, defaultHostBindings: null });
  try {
    assert.equal(bare.interfaceManifest.hostImports.some(h => h.target === "js.rethrow"), false);
    const alias = bare.interfaceManifest.exports.find(e => e.entry === "TypedCatch.explicitThrow");
    assert.equal(alias.effect, "runtime");
    const error = new Error("original");
    const frameError = new (vm.runInNewContext("RangeError"))("other realm");
    const { proxy, traps } = makeSilentProxy();
    for (const value of [error, frameError, proxy, undefined, null, false, 0, "", Symbol("bare")]) {
      assert.throws(() => bare.call("TypedCatch.explicitThrow", value), e => Object.is(e, value));
    }
    assert.deepEqual(traps, [], "exact rethrow must not touch any Proxy trap");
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
    // A DOMException narrows; any other value is rethrown exactly.
    const element = (failure) => ({ matches() { if (failure) throw failure; return true; } });
    assert.equal(split.call("TypedCatch.selectorError", element(null), "div"), "matched");
    assert.equal(split.call("TypedCatch.selectorError",
      element(new DOMException("bad selector", "SyntaxError")), "[["), "SyntaxError");
    const other = new TypeError("not a DOMException");
    assert.throws(() => split.call("TypedCatch.selectorError", element(other), "[["), e => e === other);
    class Sub extends DOMException {}
    assert.equal(split.call("TypedCatch.selectorError", element(new Sub("x", "SyntaxError")), "[["), "SyntaxError");
    // A cast must not send the caught object through the host result's
    // Promise check. Even reading a subclass's `then` can throw another error.
    class WithGetter extends DOMException {
      get then() { throw new Error("unexpected then read"); }
    }
    class WithMethod extends DOMException {
      then() { throw new Error("unexpected then call"); }
    }
    for (const Type of [WithGetter, WithMethod]) {
      const error = new Type("bad selector", "SyntaxError");
      assert.equal(split.call("TypedCatch.selectorError", element(error), "[["), "SyntaxError");
    }
    for (const value of [42, "SyntaxError", { name: "SyntaxError" }, new Proxy(new DOMException("x"), {})]) {
      assert.throws(() => split.call("TypedCatch.selectorError", element(value), "[["),
        e => Object.is(e, value));
    }
    // Node has no document, and Lean can catch that too.
    assert.equal(globalThis.document, undefined);
    assert.equal(split.call("TypedCatch.currentDocument"), "caught");
    assert.deepEqual(split.call("TypedCatch.checked", "{"), []);
    assert.equal(split.call("TypedCatch.parseURL", "https://example.com/").href, "https://example.com/");
    assert.ok(split.call("TypedCatch.parseURL", "not a url") instanceof TypeError);
    // Only the constants "[]", "matched" and "caught" stay live.
    const kept = 3;
    assert.equal(split.hostState.resourceRootCounts().active, kept);
    for (let i = 0; i < 20; i++) {
      assert.equal(split.call("TypedCatch.selectorError", element(null), "div"), "matched");
      assert.equal(split.call("TypedCatch.selectorError",
        element(new DOMException("bad selector", "SyntaxError")), "[["), "SyntaxError");
      assert.throws(() => split.call("TypedCatch.selectorError", element(other), "[["), e => e === other);
      assert.equal(split.call("TypedCatch.currentDocument"), "caught");
      assert.deepEqual(split.call("TypedCatch.checked", "{"), []);
      assert.ok(split.call("TypedCatch.parseURL", "not a url") instanceof TypeError);
      assert.equal(split.hostState.resourceRootCounts().active, kept);
    }
  } finally {
    split.dispose();
  }
  console.log(name, "exact rethrow without bindings and separately bundled providers PASS");
}

async function check(name, input, { createBrowserHostBindings }) {
  const events = [];
  const original = new TypeError("identity");
  const cleanupFailure = new Error("finally failed");
  const outerFailure = new Error("outer failed");
  let mode = "throw";
  const runtime = await createVirRuntime({
    ...input,
    hostBindings: {
      "test.record": () => {
        events.push("finally");
        if (mode === "cleanup" || mode === "both") throw cleanupFailure;
        if (mode === "reenter") assert.deepEqual(call("checked", "{"), []);
      },
      "test.caught": () => { events.push("catch"); },
      "test.outer": () => {
        events.push("outer");
        if (mode === "both") throw outerFailure;
      },
      "test.throw": value => { throw value; },
      "test.probe": () => {
        registerHostCallRollback(() => { events.push("rollback"); });
        if (mode === "promise") return Promise.resolve(true);
        if (mode === "bad-result") return "not a boolean";
        if (mode === "success") return true;
        throw original;
      },
      "test.invokeOuter": cb => { cb(); return true; },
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
    assert.throws(() => call("escapeLean"), e => e instanceof Error && e.message === "ordinary Lean error");
    const leanCb = call("escapeLeanCallback");
    for (const message of ["", "ok", "a\0b", "⚑", "\uFEFFfirst"]) {
      for (const invoke of [
        () => runtime.call("TypedCatch.escapeLeanMessage", message),
        () => runtime.callWith({}, "TypedCatch.escapeLeanMessage", message),
        () => runtime.callTimed("TypedCatch.escapeLeanMessage", message),
        () => leanCb(message),
      ]) {
        assert.throws(invoke, e => e instanceof Error && e.message === message, JSON.stringify(message));
      }
      assert.equal(runtime.failure, null);
    }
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

    // Exact-value rethrow across named, timed and callback exits (including falsy & silent Proxy).
    const nested = call("nestedCallback");
    assert.throws(() => nested(0n), e => e instanceof Error && e.message === "outer Lean error");
    const inner = nested(1n);
    assert.throws(() => inner(original), e => e === original);
    const callback = call("escapeCallback");
    const baseline = runtime.hostState.resourceRootCounts().active;
    const { proxy: silentProxy, traps } = makeSilentProxy();
    for (const value of [original, frameError, silentProxy, {}, 0, false, "", null, undefined, Symbol("test")]) {
      assert.ok(Object.is(call("both", value, false), value));
      assert.throws(() => call("rethrow", value), e => Object.is(e, value));
      assert.throws(() => runtime.callTimed("TypedCatch.rethrow", value), e => Object.is(e, value));
      assert.throws(() => callback(value), e => Object.is(e, value));
    }
    assert.deepEqual(traps, [], "exact rethrow must keep thrown Proxy traps silent");
    for (let i = 0; i < 100; ++i) {
      assert.equal(call("both", original, false), original);
      assert.throws(() => call("rethrow", original), e => e === original);
      assert.throws(() => runtime.callTimed("TypedCatch.rethrow", original), e => e === original);
      assert.throws(() => callback(original), e => e === original);
    }
    assert.equal(runtime.hostState.resourceRootCounts().active, baseline);
    console.log(name, "exact raw values, silent Proxy and 100 rounds of named, timed and callback escape PASS");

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
    // Missing binding, unexpected Promise and result lowering mismatch are catchable TypeErrors after rollback.
    assert.equal(call("catchMissing"), "TypeError");
    for (mode of ["promise", "bad-result"]) {
      assert.equal(call("catchProbeName"), "TypeError");
      assert.deepEqual(events.splice(0), ["rollback"]);
      const caught = call("ordered");
      assert.ok(caught instanceof TypeError);
      assert.match(caught.message, mode === "promise" ? /Promise/ : /bool/i);
      assert.deepEqual(events.splice(0), ["rollback", "finally", "catch"]);
    }
    mode = "success";
    assert.equal(call("ordered"), true);
    assert.deepEqual(events, ["finally"]);
    assert.deepEqual(runtime.hostState.callFrames, []);
    assert.equal(runtime.hostState.resourceRootCounts().active, baseline);
    assert.equal(runtime.failure, null);
    console.log(name, "rollback order, missing binding, Promise and lowering TypeError recovery PASS");
  } finally {
    runtime.dispose();
  }

  // Overridden and wrapped built-ins are equally catchable (no marker gate).
  let overrideCalls = 0;
  const override = await createVirRuntime({
    ...input,
    hostBindings: {
      "js.json.parse": text => {
        overrideCalls += 1;
        if (text === "{") throw original;
        return JSON.parse(text);
      },
      "test.throw": () => {},
      "test.caught": () => {},
      "test.outer": () => {},
      "test.record": () => {},
      "test.probe": () => true,
      "test.invokeOuter": () => true,
    },
  });
  try {
    assert.deepEqual(override.call("TypedCatch.checked", "{"), []);
    assert.equal(overrideCalls, 2);
    assert.equal(override.failure, null);
    console.log(name, "overridden built-in is catchable PASS");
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
      "test.invokeOuter": () => true,
    },
  });
  try {
    assert.deepEqual(wrapped.call("TypedCatch.checked", "{"), []);
    assert.equal(wrappedCalls, 2);
    assert.deepEqual(wrapped.call("TypedCatch.orElse", "{"), []);
    assert.equal(wrappedCalls, 4);
    assert.equal(wrapped.failure, null);
    assert.deepEqual(wrapped.hostState.callFrames, []);
    // Only the constant "[]" stays live.
    assert.equal(wrapped.hostState.resourceRootCounts().active, 1);
    assert.deepEqual(wrapped.call("TypedCatch.checked", "{"), []);
    assert.deepEqual(wrapped.call("TypedCatch.orElse", "{"), []);
    assert.equal(wrappedCalls, 8);
    assert.equal(wrapped.hostState.resourceRootCounts().active, 1);
    assert.equal(wrapped.call("TypedCatch.plainLean"), true);
    assert.deepEqual(wrapped.call("TypedCatch.checked", "[1]"), [1]);
    assert.equal(wrappedCalls, 9);
    console.log(name, "wrapped built-in is catchable and reusable PASS");
  } finally {
    wrapped.dispose();
  }
}

// Astra §1: a failed rollback permanently retires the runtime across direct
// calls, nested propagation, and an outer JS provider that swallows the error.
async function checkBrokenRollbackFaults(name, input) {
  for (const scenario of ["direct-call", "direct-timed", "direct-closure", "nested-propagate", "nested-swallow"]) {
    const original = new TypeError("inner provider threw");
    const rollbackFailure = new Error("rollback threw");
    const events = [];
    const runtime = await createVirRuntime({
      ...input,
      hostBindings: {
        "test.throw": value => { throw value; },
        "test.record": () => { events.push("finally"); },
        "test.outer": () => { events.push("outer"); },
        "test.caught": () => { events.push("catch"); },
        "test.probe": () => {
          registerHostCallRollback(() => {
            events.push("rollback");
            throw rollbackFailure;
          });
          throw original;
        },
        "test.invokeOuter": cb => {
          if (scenario === "nested-swallow") {
            try { cb(); } catch { /* intentionally swallow */ }
            return true;
          }
          cb();
          return true;
        },
      },
    });
    try {
      const cb = runtime.call("TypedCatch.makeProbeCallback");
      const invoke = () => {
        if (scenario === "direct-call") return runtime.call("TypedCatch.ordered");
        if (scenario === "direct-timed") return runtime.callTimed("TypedCatch.ordered");
        if (scenario === "direct-closure") return cb();
        return runtime.call("TypedCatch.catchOuterInvoke", cb);
      };
      assert.throws(invoke, error =>
        error === runtime.failure &&
        error instanceof AggregateError &&
        error.errors[0] === original &&
        error.errors[1] === rollbackFailure,
        `${name} ${scenario}`);
      assert.deepEqual(events, ["rollback"], `${name} ${scenario}: outer catch/finally must not run`);
      assert.throws(() => runtime.call("TypedCatch.plainLean"), /fresh runtime/,
        `${name} ${scenario}: retired runtime must reject subsequent calls`);
    } finally {
      runtime.dispose();
    }
  }
  console.log(name, "broken rollback retires runtime across direct, nested-propagate and nested-swallow PASS");
}

// Astra §2: a timer allocated by a second copy of the same SDK bundle must
// roll back when result lowering fails, while Lean catches TypeError.
async function checkSplitSdkConversionRollback(name, input, { createBrowserHostBindings, createHostLifecycle }) {
  const lifecycle = createHostLifecycle();
  const secondBindings = createBrowserHostBindings({ lifecycle });
  const runtime = await createVirRuntime({
    ...input,
    hostBindings: {
      "test.throw": () => {},
      "test.record": () => {},
      "test.outer": () => {},
      "test.caught": () => {},
      "test.invokeOuter": () => true,
      "test.probe": () => {
        secondBindings["browser.timer.setTimeout"](() => {}, 60_000);
        return "not a boolean";
      },
    },
  });
  try {
    assert.equal(runtime.call("TypedCatch.catchProbeName"), "TypeError");
    assert.equal(lifecycle.debugResourceCounts().active, 0,
      "timer from separately bundled SDK copy must roll back on result conversion failure");
    assert.equal(runtime.failure, null);
  } finally {
    lifecycle.dispose();
    runtime.dispose();
  }
  console.log(name, "split-SDK allocation rolls back on result conversion failure PASS");
}

async function checkLifetime(name, input) {
  for (const mode of ["dispose", "rollback", "cleanup", "trap", "swallowed"]) {
    const fatal = mode === "trap" || mode === "swallowed";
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
          "test.probe": probe,
          "test.invokeOuter": () => true,
          "test.record": () => {
            events.push("cleanup");
            if (mode === "cleanup") runtime.dispose();
          },
          "test.outer": () => { events.push("outer"); },
          "test.caught": () => { events.push("catch"); },
        },
      });
      try {
        const label = [name, mode, op].join(" ");
        const invoke = () => runtime.call("TypedCatch." + op);
        if (fatal) {
          assert.throws(invoke, e => e === runtime.failure && /unreachable code/.test(e.message), label);
          assert.throws(invoke, /fresh runtime/, label);
        } else {
          const cleanup = mode === "cleanup";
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
  // Explicit disposal followed by a pure import (directly or in a finally block)
  // must keep runtime.failure null, never fire onFailure, and report the primary error.
  for (const op of ["directPure", "disposeThenPure"]) {
    for (const throwPrimary of [false, true]) {
      const primary = new Error(`${op} primary`);
      let failureNotifications = 0;
      const runtime = await createVirRuntime({
        ...input,
        hostBindings: {
          "test.throw": () => {},
          "test.record": () => {},
          "test.outer": () => {},
          "test.caught": () => {},
          "test.invokeOuter": () => true,
          "test.probe": () => {
            runtime.dispose();
            if (throwPrimary) throw primary;
            return true;
          },
          "test.pure": b => {
            if (op === "directPure") {
              runtime.dispose();
              if (throwPrimary) throw primary;
            }
            return b;
          },
        },
      });
      runtime.onFailure(() => { failureNotifications += 1; });
      try {
        const label = `${name} ${op} throw=${throwPrimary}`;
        assert.throws(
          () => runtime.call("TypedCatch." + op, true),
          throwPrimary ? e => e === primary : /disposed/,
          label,
        );
        assert.equal(runtime.disposed, true, label);
        assert.equal(runtime.failure, null, label);
        await Promise.resolve();
        assert.equal(failureNotifications, 0, label);
      } finally {
        runtime.dispose();
      }
    }
  }
  console.log(name, "disposal and nested trap precedence PASS");
}

async function checkRootTableExhaustion(name, temp, wasmPath, pkgPath) {
  const runtimeUrl = new URL("../../web/src/vir-runtime-node.js", import.meta.url).href;
  const driverPath = join(temp, `root-limit-${name}.mjs`);
  await writeFile(driverPath, `import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createVirRuntime } from ${JSON.stringify(runtimeUrl)};

const wasmBytes = await readFile(${JSON.stringify(wasmPath)});
const pkgBytes = await readFile(${JSON.stringify(pkgPath)});
const noopBindings = {
  "test.throw": () => {},
  "test.record": () => {},
  "test.outer": () => {},
  "test.caught": () => {},
  "test.probe": () => true,
  "test.invokeOuter": () => true,
};

for (const mode of ["direct", "nested-swallow"]) {
  let caughtByOuter = null;
  let leanCaught = 0;
  let runtime;
  runtime = await createVirRuntime({
    wasmBytes,
    irPackageSet: [pkgBytes],
    hostBindings: {
      ...noopBindings,
      "test.caught": () => { leanCaught += 1; },
      "test.invokeOuter": () => {
        try {
          runtime.call("TypedCatch.countMany", Array.from({ length: 8192 }, () => ({})));
        } catch (error) {
          caughtByOuter = error;
        }
        return true;
      },
    },
  });
  try {
    assert.equal(runtime.call("TypedCatch.countMany", Array.from({ length: 7 }, () => ({}))), 7n);
    const noopCb = runtime.call("TypedCatch.makeProbeCallback");
    const invoke = mode === "direct"
      ? () => runtime.call("TypedCatch.countMany", Array.from({ length: 8192 }, () => ({})))
      : () => runtime.call("TypedCatch.catchOuterInvoke", noopCb);
    assert.throws(
      invoke,
      error => error === runtime.failure && /could not be lowered to a Lean host resource object/.test(error.message),
      mode,
    );
    if (mode === "nested-swallow") {
      assert.equal(caughtByOuter, runtime.failure);
      assert.equal(leanCaught, 0, "Lean catch must not run after nested root exhaustion");
    }
    assert.throws(() => runtime.call("TypedCatch.plainLean"), /fresh runtime/, mode);
  } finally {
    runtime.dispose();
  }
  assert.equal(runtime.exports.vir_resource_roots_active(), 0, mode);
}

for (const size of [4094, 4095]) {
  const marker = { kind: "root-exhaustion-cause" };
  const runtime = await createVirRuntime({
    wasmBytes,
    irPackageSet: [pkgBytes],
    hostBindings: {
      ...noopBindings,
      "test.probe": () => { throw marker; },
    },
  });
  try {
    const items = Array.from({ length: size }, () => ({}));
    if (size === 4094) {
      assert.equal(runtime.call("TypedCatch.busyCount", items), 4094n);
      assert.equal(runtime.failure, null);
    } else {
      assert.throws(
        () => runtime.call("TypedCatch.busyCount", items),
        error => error === runtime.failure && /resource root table exhausted/.test(error.message) && error.cause === marker,
      );
      assert.throws(() => runtime.call("TypedCatch.plainLean"), /fresh runtime/);
    }
  } finally {
    runtime.dispose();
  }
  assert.equal(runtime.exports.vir_resource_roots_active(), 0);
}
`);
  const result = spawnSync(process.execPath, ["--wasm-max-table-size=4096", driverPath], {
    encoding: "utf8",
    timeout: 60_000,
  });
  assert.equal(result.status, 0, `${name} root exhaustion subprocess failed:\n${result.stderr}\n${result.stdout}`);
  console.log(name, "root-table exhaustion (direct, nested-swallow and exception-cause) PASS");
}

async function checkStartup(name, wasmBytes, bytes) {
  const { proxy: silentProxy, traps } = makeSilentProxy();
  for (const [useLean, thrown] of [
    [true, null],
    [false, new Error("startup JS failure")],
    [false, undefined],
    [false, null],
    [false, false],
    [false, 0],
    [false, ""],
    [false, silentProxy],
  ]) {
    let calls = 0;
    const runtime = await createVirRuntime({
      wasmBytes, irPackageSet: [bytes],
      hostBindings: {
        "test.startup.useIO": () => { calls++; return useLean; },
        "test.startup.original": () => thrown,
      },
    });
    try {
      // A second attempt must replay the exact failure without rerunning the hook.
      let first;
      for (let i = 0; i < 2; ++i) {
        assert.throws(() => runtime.runStartupEntries(), error => {
          if (i === 0) first = error;
          assert.ok(Object.is(error, first));
          return useLean
            ? error instanceof Error && error.message === "startup Lean failure"
            : Object.is(error, thrown);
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
  assert.deepEqual(traps, [], "startup exact rethrow must keep Proxy traps silent");
  console.log(name, "startup Lean and exact JS failures (including falsy/Proxy), replay, ReactM catch and reuse PASS");
}
