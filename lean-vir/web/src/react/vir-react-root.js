/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { registerHostCallRollback } from "../host-boundary.js";

export function createReactRootHostBindings(lifecycle, createRoot) {
  function releaseRoot(root) {
    root.unmount();
    lifecycle.removeDisposable(root);
  }

  function registerRoot(root) {
    lifecycle.addDisposable(root, () => root.unmount());
    registerHostCallRollback(() => releaseRoot(root));
    return root;
  }

  return {
    "react.root.create": (container) => registerRoot(createRoot(container)),
    "react.root.createWithPrefix": (container, identifierPrefix) =>
      registerRoot(createRoot(container, { identifierPrefix })),
    "react.root.renderNode": (root, node) => root.render(node),
    "react.root.unmount": (root) => releaseRoot(root),
  };
}
