/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import test from "node:test";
import { build } from "esbuild";

// Observe the real shell's effects while controlling their order. The browser
// shell-lifetime smoke separately exercises React and compiled Lean together.
const bundled = await build({
  entryPoints: [new URL("../../web/app/vir-infoview-widget.js", import.meta.url).pathname],
  write: false, bundle: true, format: "esm",
  plugins: [{ name: "shell-effect-order", setup(builder) {
    const replacements = {
      react: `export const { createElement, Component, useRef, useState, useLayoutEffect, useEffect } =
        globalThis.virFatalCleanupTest.react;`,
      "@leanprover/infoview": `export const DocumentPosition = {}, EditorContext = {}, InteractiveCode = {},
        TaggedText_stripTags = {}, useClientNotificationEffect = {};
        export const useRpcSession = () => globalThis.virFatalCleanupTest.rpc;`,
      "../src/vir-runtime.js": `export const createVirRuntime = () => globalThis.virFatalCleanupTest.runtime;`,
      "../src/vir-host-bindings.js": `export function createBrowserHostBindings() {}`,
      "../src/vir-react-host-bindings.js": `export function createBrowserReactHostBindings() {}`,
    };
    builder.onResolve({ filter: /^(react|@leanprover\/infoview|\.\.\/src\/vir-(runtime|host-bindings|react-host-bindings)\.js)$/ }, ({ path }) =>
      ({ path, namespace: "effect-order" }));
    builder.onLoad({ filter: /.*/, namespace: "effect-order" }, ({ path }) => ({ contents: replacements[path] }));
  } }],
});

for (const mode of ["initial render", "same-tick unmount", "healthy removal"]) {
  test(`Infoview ${mode} cleanup uses the generation's actual failure`, async t => {
    const trap = new Error("Wasm trap");
    const state = [];
    let index = 0, layout = [], passive = [], disposals = 0;
    const { promise: ready, resolve: readyNow } = Promise.withResolvers();
    const runtime = {
      failure: null,
      findManifestEntry: entry => ({ entry, effect: "react", args: [],
        result: { native: { type: { tag: "resource" } } } }),
      call: () => () => {
        if (mode === "initial render") {
          runtime.failure = trap;
          throw trap;
        }
        return null;
      },
      onFailure: () => () => {}, // Notification stays queued until after removal.
      dispose: () => { disposals++; },
    };
    const slot = initial => {
      const i = index++;
      if (i === state.length) state.push(initial);
      return i;
    };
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
          if (state[i]?.kind === "ready") readyNow();
        }];
      },
      useLayoutEffect: run => layout.push(run),
      useEffect: run => passive.push(run),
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
    const invalidate = layout[0]();
    const releaseShell = passive[0]();
    passive[2](); // Acquire with the real shell code and controlled RPC peer.
    await ready;

    const component = render().children[0].children[0];
    if (mode === "initial render") {
      assert.throws(() => component.type(component.props), error => error === trap);
      invalidate();
      releaseShell();  // The candidate never committed its own effects.
    } else {
      const unsubscribe = layout[1]();
      const releaseLoaded = passive[1]();
      if (mode === "same-tick unmount") runtime.failure = trap;
      invalidate();
      unsubscribe();
      releaseShell();
      releaseLoaded?.();
    }
    assert.equal(disposals, mode === "healthy removal" ? 0 : 1);
  });
}
