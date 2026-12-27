/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import * as React from "react";
import { flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime.js";

function check(condition, message) {
  if (!condition) throw new Error(message);
}

async function runScenario(wasmBytes, packageBytes, { strict, memo, startHidden }) {
  const runtime = await createVirRuntime({
    wasmBytes,
    irPackageSet: [packageBytes],
    defaultHostBindings: () =>
      createBrowserHostBindings({ reactHostBindings: createBrowserReactHostBindings }),
  });
  const h = React.createElement;
  const host = document.body.appendChild(document.createElement("div"));
  const errors = [];
  const root = createRoot(host, { onUncaughtError: error => errors.push(String(error)) });
  const pending = new Promise(() => {});
  const handles = new Map();

  function Inner({ id, initial, step }) {
    const out = runtime.call("ReactLeanRef.useTracker", initial);
    handles.set(id, { bump: out.fst, readEffects: out.snd });
    return h("span", null, `${id}:${step}`);
  }
  const Owner = memo ? React.memo(Inner) : Inner;
  function Gate({ hidden }) {
    if (hidden) throw pending;
    return null;
  }
  const render = ({ mounted = true, hidden = false, initialA = 0n, initialB = 10n, step = 1n }) => {
    const tree = !mounted
      ? null
      : h(
          React.Suspense,
          { fallback: "waiting" },
          h(Owner, { id: "a", initial: initialA, step }),
          h(Owner, { id: "b", initial: initialB, step }),
          h(Gate, { hidden }),
        );
    flushSync(() => root.render(strict ? h(React.StrictMode, null, tree) : tree));
  };

  const jslCount = () =>
    [...runtime.hostState.leanObjectHandleCells].filter(cell => cell.callType == null).length;

  try {
    if (startHidden) {
      // An initially suspended render attempt may be discarded before commit;
      // once revealed, committed state must start cleanly from initial values.
      render({ hidden: true, initialA: 0n, initialB: 10n, step: 0n });
    }
    render({ hidden: false, initialA: 0n, initialB: 10n, step: 1n });
    const committedJsl = jslCount();
    if (!startHidden) {
      check(committedJsl === 4,
        `expected 4 persistent JSL cells for 2 instances after mount, got ${committedJsl}`);
    }
    check(handles.get("a").bump() === 1n, "instance a first click must equal 1");
    check(handles.get("b").bump() === 11n, "instance b first click must equal 11");
    const effectsAfterMount = handles.get("a").readEffects();
    check(effectsAfterMount >= 1n, `expected layout effect count >= 1, got ${effectsAfterMount}`);

    // Re-rendering with a changed initial argument reuses existing cells and keeps counts.
    render({ hidden: false, initialA: 99n, initialB: 99n, step: 2n });
    check(jslCount() === committedJsl,
      `rerender must reuse the same JSL cells (${committedJsl} vs ${jslCount()})`);
    check(handles.get("a").bump() === 2n, "instance a second click must ignore new initial arg");
    check(handles.get("b").bump() === 12n, "instance b second click must ignore new initial arg");

    // Suspense hide + reveal keeps both cells and replays layout effect into the same ref.
    const beforeHideEffects = handles.get("a").readEffects();
    render({ hidden: true, initialA: 99n, initialB: 99n, step: 2n });
    render({ hidden: false, initialA: 99n, initialB: 99n, step: 2n });
    check(jslCount() === committedJsl,
      `Suspense reveal must keep the same JSL cells (${committedJsl} vs ${jslCount()})`);
    check(handles.get("a").bump() === 3n, "instance a must keep its cell across Suspense hide/reveal");
    check(handles.get("b").bump() === 13n, "instance b must keep its cell across Suspense hide/reveal");
    const afterRevealEffects = handles.get("a").readEffects();
    check(afterRevealEffects > beforeHideEffects,
      `expected layout replay to increment shared effects ref (${beforeHideEffects} -> ${afterRevealEffects})`);

    // Unmount and remount allocates fresh cells starting from the new initial values.
    render({ mounted: false });
    render({ mounted: true, hidden: false, initialA: 5n, initialB: 20n, step: 3n });
    check(handles.get("a").bump() === 6n, "remounted instance a must start from new initial 5");
    check(handles.get("b").bump() === 21n, "remounted instance b must start from new initial 20");
    check(errors.length === 0, `unexpected React errors: ${errors.join("; ")}`);
  } finally {
    try {
      root.unmount();
    } finally {
      runtime.dispose();
      host.remove();
    }
  }
  check(runtime.exports.vir_resource_roots_active() === 0, "dispose must clear resource roots");
}

export async function checkUseLeanRef(wasmBytes, packageBytes) {
  for (const strict of [false, true]) {
    for (const memo of [false, true]) {
      for (const startHidden of [false, true]) {
        await runScenario(wasmBytes, packageBytes, { strict, memo, startHidden });
      }
    }
  }
}
