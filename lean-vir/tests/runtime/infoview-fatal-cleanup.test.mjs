/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import test from "node:test";
import { build } from "esbuild";
import { VirRuntime } from "../../web/src/runtime/core.js";

// Observe the real shell's effects while controlling their order. The browser
// shell-lifetime smoke separately exercises React and compiled Lean together.
const bundled = await build({
  entryPoints: [new URL("../../web/app/vir-infoview-widget.js", import.meta.url).pathname],
  write: false, bundle: true, format: "esm",
  plugins: [{ name: "shell-effect-order", setup(builder) {
    const replacements = {
      react: `export const { createElement, Component, useRef, useState, useLayoutEffect, useEffect, useSyncExternalStore } =
        globalThis.virFatalCleanupTest.react;`,
      "@leanprover/infoview": `export const DocumentPosition = {}, EditorContext = {}, InteractiveCode = {},
        TaggedText_stripTags = {}, useClientNotificationEffect = {},
        useServerNotificationEffect = () => {}, useEvent = () => {};
        export const useRpcSession = () => globalThis.virFatalCleanupTest.rpc;`,
      "../src/runtime/instance.js": `export const createRuntimeFromPackage = () => globalThis.virFatalCleanupTest.runtime;`,
      "../src/vir-runtime.js": `export const prepareRuntime = {}, LeanError = {}, LeanArgumentError = {}, ProgramCreationError = {};`,
      "../src/vir-host-bindings.js": `export function createBrowserHostBindings() {}`,
      "../src/vir-react-host-bindings.js": `export function createBrowserReactHostBindings() {}`,
    };
    builder.onResolve({ filter: /^(react|@leanprover\/infoview|\.\.\/src\/(runtime\/instance|vir-runtime|vir-host-bindings|vir-react-host-bindings)\.js)$/ }, ({ path }) =>
      ({ path, namespace: "effect-order" }));
    builder.onLoad({ filter: /.*/, namespace: "effect-order" }, ({ path }) => ({ contents: replacements[path] }));
  } }],
});

for (const mode of ["initial render", "subscribed trap", "same-tick unmount", "healthy removal"]) {
  test(`Infoview ${mode} cleanup uses the generation's actual failure`, async t => {
    const trap = new Error("Wasm trap");
    const state = [];
    let index = 0, layout = [], passive = [], disposals = 0;
    const { promise: prepared, resolve: preparedNow } = Promise.withResolvers();
    // Use actual failure notifications, including the queued delivery after
    // removal. Only component construction and the trapping export are fixtures.
    const runtime = new VirRuntime({
      memory: new WebAssembly.Memory({ initial: 1 }),
      trap() { throw trap; },
    });
    runtime.findManifestEntry = entry => ({ entry, effect: "react", args: [],
      result: { native: { type: { tag: "resource" } } } });
    runtime.call = () => {
      preparedNow();
      return () => {
        if (mode === "initial render") runtime.exports.trap();
        return null;
      };
    };
    const dispose = runtime.dispose.bind(runtime);
    runtime.dispose = () => { disposals++; dispose(); };
    const slot = initial => {
      const i = index++;
      if (i === state.length) state.push(initial);
      return i;
    };
    // Only commit effects from successful renders. Track the current
    // cleanup by hook slot so adding another effect cannot reorder the test.
    const mounted = new Map();
    const effect = (phase, setup, deps) => {
      const i = slot(null);
      const previous = mounted.get(i);
      if (deps && previous?.deps?.length === deps.length &&
          deps.every((value, j) => Object.is(value, previous.deps[j]))) return;
      phase.push(() => {
        previous?.cleanup?.();
        mounted.set(i, { deps, cleanup: setup() });
      });
    };
    const commit = () => {
      for (const setup of [...layout, ...passive]) setup();
    };
    let notifications = 0;
    globalThis.virFatalCleanupTest = { runtime, rpc: {
      call(method, args) {
        if (method.endsWith(".readAsset")) return { path: args.path, dataBase64: "AGFzbQEAAAA=" };
        return { ...args.package, dataBase64: "AA==" };
      },
    }, react: {
      createElement: (type, props, ...children) => ({ type, props, children }),
      Component: class {},
      useRef(initial) { return state[slot({ current: initial })]; },
      useState(initial) {
        const i = slot(initial);
        return [state[i], next => {
          state[i] = typeof next === "function" ? next(state[i]) : next;
        }];
      },
      useLayoutEffect: (run, deps) => effect(layout, run, deps),
      useEffect: (run, deps) => effect(passive, run, deps),
      useSyncExternalStore(subscribe, getSnapshot) {
        effect(passive, () => subscribe(() => { notifications++; }), [subscribe]);
        return getSnapshot();
      },
    } };
    t.after(() => { delete globalThis.virFatalCleanupTest; });
    const source = `${bundled.outputFiles[0].text}\n//# sourceURL=vir-infoview-effect-test.mjs`;
    const { default: Shell } = await import(
      `data:text/javascript;base64,${Buffer.from(source).toString("base64")}#${encodeURIComponent(mode)}`);
    const render = () => {
      index = 0; layout = []; passive = [];
      const shell = Shell({ pos: { uri: "file:///Widget.lean", line: 0, character: 0 },
        wasmPath: "test.wasm", irPackage: { entry: "Widget.create", fingerprint: "test" } });
      return shell.type(shell.props);
    };
    render();
    commit();
    await prepared;
    // Commit the pending replacement before rendering its component.
    render();
    commit();

    const component = render().children[0].children[0];
    if (mode === "initial render") {
      assert.throws(() => component.type(component.props), error => error === trap);
    } else {
      component.type(component.props);
      commit();
      if (mode === "same-tick unmount" || mode === "subscribed trap") {
        assert.throws(() => runtime.exports.trap(), error => error === trap);
      }
    }
    if (mode === "subscribed trap") await Promise.resolve();
    const expectedNotifications = mode === "subscribed trap" ? 1 : 0;
    assert.equal(notifications, expectedNotifications);
    for (const { cleanup } of mounted.values()) cleanup?.();
    assert.equal(disposals, 0, "child cleanup can still identify the original failure");
    await Promise.resolve();
    assert.equal(notifications, expectedNotifications, "no notification reaches the detached subscriber");
    assert.equal(runtime.failure, mode === "healthy removal" ? null : trap);
    assert.equal(disposals, mode === "healthy removal" ? 0 : 1);
  });
}
