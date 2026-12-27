/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { registerHostCallRollback } from "../host-boundary.js";

export function createReactRootHostBindings(lifecycle, createRoot, hydrateRoot = null) {
  function releaseRoot(root) {
    root.unmount();
    lifecycle.removeDisposable(root);
  }

  function registerRoot(root, onRelease = null) {
    lifecycle.addDisposable(root, () => {
      onRelease?.();
      root.unmount();
    });
    registerHostCallRollback(() => {
      onRelease?.();
      releaseRoot(root);
    });
    return root;
  }

  function guardRecoverableError(callback) {
    if (typeof callback !== "function") {
      throw new TypeError("onRecoverableError must be a function");
    }
    const guarded = lifecycle.guard(callback);
    // Drop React's second errorInfo argument while preserving exact error identity.
    const dispatch = (error) => guarded(error);
    dispatch.detach = guarded.detach;
    return dispatch;
  }

  const bindings = {
    "react.root.create": (container) => registerRoot(createRoot(container)),
    "react.root.createWithPrefix": (container, identifierPrefix) =>
      registerRoot(createRoot(container, { identifierPrefix })),
    "react.root.renderNode": (root, node) => root.render(node),
    "react.root.unmount": (root) => releaseRoot(root),
  };

  if (typeof hydrateRoot === "function") {
    bindings["react.root.hydrate"] = (
      container,
      initialChildren,
      identifierPrefix,
      onRecoverableError,
    ) => {
      lifecycle.requireActive();
      const options = {};
      let hasOptions = false;
      if (identifierPrefix !== undefined) {
        options.identifierPrefix = identifierPrefix;
        hasOptions = true;
      }
      let guardedError = null;
      if (onRecoverableError !== undefined) {
        guardedError = guardRecoverableError(onRecoverableError);
        options.onRecoverableError = guardedError;
        hasOptions = true;
      }
      let root;
      try {
        root = hasOptions
          ? hydrateRoot(container, initialChildren, options)
          : hydrateRoot(container, initialChildren);
      } catch (error) {
        guardedError?.detach();
        throw error;
      }
      return registerRoot(root, guardedError ? () => guardedError.detach() : null);
    };
  }

  return bindings;
}
