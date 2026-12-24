/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { createHostLifecycle } from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";

const resultKey = "__leanVirInfoviewHoverLifecycleSmoke";

globalThis[resultKey] = runHoverLifecycleSmoke().then(
  (value) => ({ ok: true, value }),
  (error) => ({
    ok: false,
    error: {
      message: error instanceof Error ? error.message : String(error),
      stack: error instanceof Error ? error.stack : null,
    },
  }),
);

async function runHoverLifecycleSmoke() {
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserHostBindings({ lifecycle });
  const reference = document.createElement("div");
  const popup = document.createElement("div");
  document.body.append(reference, popup);
  const view = reference.ownerDocument.defaultView;
  const NativeResizeObserver = view.ResizeObserver;
  let constructed = 0;
  let disconnected = 0;
  let updates = 0;
  const dispatch = () => {
    view.dispatchEvent(new Event("resize"));
    view.dispatchEvent(new Event("scroll"));
    return updates;
  };
  view.ResizeObserver = class extends NativeResizeObserver {
    constructor(...args) {
      super(...args);
      constructed++;
    }

    disconnect() {
      disconnected++;
      return super.disconnect();
    }
  };
  const observe = reference => bindings["browser.abortSignal.setup"](signal => {
    const update = () => { updates++; };
    const owner = bindings["browser.abortSignal.observeResize"](signal, [reference, popup], update);
    bindings["browser.eventTarget.addEventListener"](owner, "resize", update, { signal });
    bindings["browser.eventTarget.addEventListener"](owner, "scroll", update, { capture: true, signal });
  })();
  let cleanup = null;
  let reentrantError = null;
  const reentrantTarget = document.createElement("div");
  try {
    cleanup = observe(reference);
    const updatesBeforeDispose = dispatch();
    const activeBeforeDispose = lifecycle.debugResourceCounts().active;
    lifecycle.addDisposable({}, () => {
      try {
        observe(reentrantTarget);
      } catch (error) {
        reentrantError = error;
      }
    });
    lifecycle.dispose();
    const result = {
      activeBeforeDispose,
      activeAfterDispose: lifecycle.debugResourceCounts().active,
      constructed,
      disconnected,
      updatesBeforeDispose,
      updatesAfterDispose: dispatch(),
      reentrantError: reentrantError?.message ?? null,
    };
    cleanup();
    return result;
  } finally {
    view.ResizeObserver = NativeResizeObserver;
    reference.remove();
    popup.remove();
  }
}
