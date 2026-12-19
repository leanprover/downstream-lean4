/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { createJsValueHostBindings } from "./vir-js-value-bindings.js";
import { BROWSER_FORWARDS } from "./generated/browser-forwards.js";
import { createJsCollectionHostBindings } from "./vir-js-collection-bindings.js";

// Generated forwards for the given binding interfaces. The table holds only
// inert member accesses, so Node hosts can share it. A target belongs to the
// interface named before its last dot, so the selected sets never overlap.
export function browserForwards(...interfaces) {
  const selected = new Set(interfaces);
  return Object.fromEntries(Object.entries(BROWSER_FORWARDS)
    .filter(([target]) => selected.has(target.slice(0, target.lastIndexOf(".")))));
}

export const COMMON_BINDINGS = Object.freeze({
  ...createJsValueHostBindings(),
  ...createJsCollectionHostBindings(),
  "js.strictEqual": (left, right) => left === right,
});

export function createCommonHostBindings() {
  return { ...COMMON_BINDINGS };
}

export const CONSOLE_BINDINGS = Object.freeze(browserForwards("browser.console"));

export function createConsoleHostBindings() {
  return { ...CONSOLE_BINDINGS };
}
