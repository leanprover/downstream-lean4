/* Copyright (c) 2027 Lean FRO LLC. Released under Apache 2.0. */
import { fileURLToPath } from "node:url";

// Wrap the widget's real initialization boundary in the test bundle only.
// Observe the exact private bytes and provider, without changing scheduling.
export function observeWidgetRuntime(builder, harness) {
  const instance = fileURLToPath(new URL("../../web/src/runtime/instance.js", import.meta.url));
  builder.onResolve({ filter: /^\.\.\/src\/runtime\/instance\.js$/ }, () =>
    ({ path: instance, namespace: "widget-runtime-test" }));
  builder.onLoad({ filter: /.*/, namespace: "widget-runtime-test" }, () => ({
    contents: `
      import { createRuntimeFromPackage as create } from ${JSON.stringify(instance)};
      export function createRuntimeFromPackage(module, bytes, host) {
        const test = globalThis[${JSON.stringify(harness)}];
        const observed = test.observe(host, bytes);
        const runtime = create(module, bytes, observed.options);
        test.created(runtime, observed.state);
        return runtime;
      }`,
    resolveDir: builder.initialOptions.absWorkingDir,
  }));
}
