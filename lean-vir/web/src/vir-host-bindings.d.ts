/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import type { HostBindings } from "./vir-runtime.js";

export type { HostBinding, HostBindings } from "./vir-runtime.js";
export { hasExternrefTableSupport, requireExternrefTableSupport } from "./vir-runtime.js";

declare const lifecycleBrand: unique symbol;
/** Owns the timers, listeners and other active resources of host bindings. */
export interface HostLifecycle {
  readonly [lifecycleBrand]: true;
  dispose(): void;
}

export declare function createHostLifecycle(): HostLifecycle;

export interface BrowserHostBindingsOptions {
  readonly lifecycle?: HostLifecycle | undefined;
  /** Pass `createBrowserReactHostBindings` itself, not its result. */
  readonly reactHostBindings?: ((lifecycle: HostLifecycle) => HostBindings) | null | undefined;
  /** Members of `@leanprover/infoview`, for widgets that run in the Infoview. */
  readonly infoviewUseRpcSession?: ((...args: any[]) => unknown) | null | undefined;
  readonly infoviewInteractiveCode?: unknown;
  readonly infoviewStripTags?: ((...args: any[]) => unknown) | null | undefined;
  readonly infoviewUseClientNotificationEffect?: ((...args: any[]) => unknown) | null | undefined;
  readonly infoviewUseServerNotificationEffect?: ((...args: any[]) => unknown) | null | undefined;
  readonly infoviewUseEvent?: ((...args: any[]) => unknown) | null | undefined;
  readonly infoviewEditorContext?: unknown;
  readonly infoviewPositionToTdpp?: ((...args: any[]) => unknown) | null | undefined;
}

/** Every built-in browser binding. */
export declare function createBrowserHostBindings(options?: BrowserHostBindingsOptions): HostBindings;

export declare function createCommonHostBindings(): HostBindings;
export declare function createConsoleHostBindings(): HostBindings;
export declare function createBrowserDocumentHostBindings(): HostBindings;
export declare function createBrowserCanvasHostBindings(): HostBindings;
export declare function createBrowserElementHostBindings(): HostBindings;
export declare function createBrowserEventHostBindings(): HostBindings;
export declare function createBrowserHtmlInputElementHostBindings(): HostBindings;
export declare function createBrowserAnimationHostBindings(lifecycle: HostLifecycle): HostBindings;
export declare function createInfoviewHostBindings(options?: {
  readonly useClientNotificationEffect?: ((...args: any[]) => unknown) | null | undefined;
}): HostBindings;
