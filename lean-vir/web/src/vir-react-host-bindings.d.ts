/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import type { HostLifecycle } from "./vir-host-bindings.js";
import type { HostBindings } from "./vir-runtime.js";

/** React 19 bindings. Pass this function as `reactHostBindings`. */
export declare function createBrowserReactHostBindings(lifecycle: HostLifecycle): HostBindings;

/** Current `AbortSignal` of the nearest enclosing `UI.React.errorBoundary`, or `null` outside one.
 * Survives Activity hide. Removal of an already hidden Activity aborts in the next microtask. */
export declare function useBoundarySignal(): AbortSignal | null;

/** VIR helper for a synchronous setup that starts abortable work.
 * Check isCurrent() when publishing a result, including in deferred updates.
 * The signal aborts on cleanup or parent cancellation. Pass useBoundarySignal()
 * explicitly to link the task to a boundary. Setup errors propagate to React. */
export declare function useCommittedEffect(
  setup: (signal: AbortSignal, isCurrent: () => boolean) => void | undefined,
  deps?: readonly unknown[],
  parent?: AbortSignal | null,
): void;
