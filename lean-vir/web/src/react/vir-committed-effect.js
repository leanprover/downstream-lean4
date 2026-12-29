/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { callbackRetired, hostContext } from "../host-boundary.js";
import { collectCleanupError, throwCollectedErrors, throwWithCleanup } from "../runtime/cleanup.js";

export function createCommittedEffectHostBindings(lifecycle, React) {
  return {
    "react.useCommittedEffectIsCurrent": (predicate) => Boolean(predicate()),
    "react.useCommittedEffect": (setup, deps, externalSignal) =>
      useCommittedEffectFor(React, setup, deps, externalSignal, lifecycle),
  };
}

// Native children have no interpreter owner. Both callers use the same React
// commit identity and one cancellation signal per passive setup.
export function useCommittedEffectFor(React, setup, deps, externalSignal, lifecycle) {
  const inputs = deps === undefined ? undefined : [externalSignal, ...deps];
  const token = React.useMemo(() => ({}), inputs);
  const committed = React.useRef(null);

  // Only update identity here. No user callbacks, Wasm entry or abort events.
  // Suspense may disconnect layout effects without replacing this attempt.
  React.useInsertionEffect(() => {
    committed.current = token;
    return () => {
      if (committed.current === token) committed.current = null;
    };
  }, [token]);

  React.useEffect(() => {
    const active = () => !lifecycle || (
      lifecycle.phase === "active" && !lifecycle.signal?.aborted && !callbackRetired(setup)
    );
    if (!active() || externalSignal?.aborted) return;

    const parents = [];
    if (lifecycle?.signal) parents.push(lifecycle.signal);
    if (externalSignal) parents.push(externalSignal);
    let controller = new AbortController();
    const signal = parents.length
      ? AbortSignal.any([controller.signal, ...parents])
      : controller.signal;
    const { signalResources } = hostContext();
    signalResources.set(signal, null);

    // Strict Mode can replay setup under the same token. Revoke this setup
    // before abort listeners run, even if a later setup is already current.
    const isCurrent = () =>
      controller !== null && committed.current === token && !signal.aborted && active();

    function cleanup() {
      if (!controller) return;
      const current = controller;
      controller = null;
      const errors = [];
      collectCleanupError(errors, () => lifecycle?.removeDisposable(cleanup));
      collectCleanupError(errors, () => current.abort());
      collectCleanupError(errors, () => signalResources.get(signal)?.dispose());
      throwCollectedErrors(errors, "committed effect cleanup failed");
    }

    lifecycle?.addDisposable(cleanup, cleanup);
    if (parents.length) {
      // A private dependent signal also observes cancellation if a parent
      // listener stops propagation. Remove the listener on passive cleanup.
      AbortSignal.any(parents).addEventListener("abort", cleanup, {
        once: true,
        signal: controller.signal,
      });
    }

    try {
      setup(signal, isCurrent);
    } catch (error) {
      throwWithCleanup(error, cleanup, "committed effect setup failed during cleanup");
    }
    if (signal.aborted) {
      cleanup();
      return;
    }
    return cleanup;
  }, [token]);
}
