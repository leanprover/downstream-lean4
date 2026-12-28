/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import type {
  BoundaryInterface,
  CallableInterface,
  Effect,
} from "./native-value-interfaces.js";

export type { BoundaryInterface, CallableInterface, Effect } from "./native-value-interfaces.js";

/** Bytes accepted wherever the runtime loads a Wasm binary or package. */
export type Bytes = ArrayBuffer | ArrayBufferView;

/**
 * Exports of a Lean program, keyed by full declaration name. Without a more
 * specific type, calls accept any arguments and return `unknown`. Describe the
 * exports you use to have calls checked:
 *
 * ```ts
 * interface GreeterExports {
 *   "Greeter.greet": (name: string) => string;
 *   "Greeter.count": () => bigint;
 * }
 * const vir = await createVirRuntime<GreeterExports>({ wasmUrl, irPackageSet });
 * const text = vir.call("Greeter.greet", "Ada"); // string
 * ```
 *
 * VIR does not compare this description with the loaded program.
 */
export type LeanExports = Record<string, (...args: any[]) => unknown>;

/** Constraint for {@link LeanExports} that also accepts interfaces. */
export type LeanExportsOf<Exports> = {
  readonly [Name in keyof Exports]: (...args: any[]) => unknown;
};

/** Arguments of one export, or those that suit every export a union can name. */
export type LeanArguments<Function> =
  // The tuple stops TypeScript from accepting the arguments of any one member.
  [Function] extends [(...args: infer Args) => unknown]
    // TypeScript 5.0 would let a call omit rest arguments of type never.
    ? [Args] extends [never] ? [never] : Args
    : [never];

/** Encoding of call arguments or results. */
export type ValueRepresentation = "native" | "json-safe-v1";

export interface CallOptions {
  readonly argumentRepresentation?: ValueRepresentation | undefined;
  readonly resultRepresentation?: ValueRepresentation | undefined;
}

export interface CallTimings {
  readonly marshalMs: number;
  readonly executeMs: number;
  readonly decodeMs: number;
  readonly hostMs: number;
  readonly totalMs: number;
}

/** Calls shared by runtimes and programs. */
export interface LeanCaller<Exports extends LeanExportsOf<Exports> = LeanExports> {
  /** Call an export by its full Lean declaration name. */
  call<Name extends keyof Exports & string>(
    entry: Name,
    ...args: LeanArguments<Exports[Name]>
  ): ReturnType<Exports[Name]>;
  /** Call an export with the selected argument and result encodings. */
  callWith(options: CallOptions, entry: keyof Exports & string, ...args: unknown[]): unknown;
}

/** One live Lean instance and the package set installed in it. */
export interface VirRuntime<Exports extends LeanExportsOf<Exports> = LeanExports>
  extends LeanCaller<Exports> {
  /** Like `call`, and also reports where the time went. */
  callTimed<Name extends keyof Exports & string>(
    entry: Name,
    ...args: LeanArguments<Exports[Name]>
  ): { value: ReturnType<Exports[Name]>; timings: CallTimings };
  /** Run the `@[vir_startup]` hooks once, in manifest order. */
  runStartupEntries(): void;
  /** Install a package set in a runtime created without one. */
  loadIrPackageSetBytes(members: readonly Bytes[]): PackageInfo;
  /** `null` until a package set is installed. */
  readonly interfaceManifest: InterfaceManifest | null;
  readonly packageMetadata: PackageMetadata | null;
  readonly packageInfo: PackageInfo | null;
  /** The first fatal error. A failed runtime cannot be used again. */
  readonly failure: Error | null;
  /** Observe the first fatal error. Returns an unsubscribe function. */
  onFailure(listener: (error: Error) => void): () => void;
  /** Release the instance. Safe to call more than once. */
  dispose(): void;
}

export interface ManifestArgument {
  readonly name: string;
  readonly type: BoundaryInterface;
}

export interface ManifestExport {
  /** Full Lean declaration name, as passed to `call`. */
  readonly entry: string;
  readonly nameKey: string;
  readonly source?: string;
  readonly args: readonly ManifestArgument[];
  readonly result: BoundaryInterface;
  readonly effect: Effect;
  readonly startup: boolean;
}

export interface ManifestHostImport {
  readonly slot: number;
  readonly name: string;
  readonly nameKey: string;
  readonly source: string;
  /** Key looked up in the host bindings. */
  readonly target: string;
  readonly boundary: "hostResource" | "explicitConversion" | "objectHandle";
  readonly arity: number;
  readonly erasedPrefixArgs: number;
  readonly args: readonly ManifestArgument[];
  readonly result: BoundaryInterface;
  readonly effect: Effect;
}

export interface InterfaceManifest {
  readonly version: number;
  readonly artifact?: string;
  readonly metadata: PackageMetadata;
  readonly exports: readonly ManifestExport[];
  readonly hostImports: readonly ManifestHostImport[];
}

export type PackageTargetMode = "explicit" | "packageOnly" | "all" | "marked" | "markedModule";

export interface PackageTarget {
  readonly module?: string;
  readonly source?: string;
  readonly mode: PackageTargetMode;
  readonly roots?: readonly string[];
  readonly resolvedRoots?: readonly string[];
}

export interface PackageMetadata {
  readonly generator?: string;
  readonly packageFormatVersion?: number;
  readonly manifestVersion?: number;
  readonly leanVersion?: string;
  readonly leanToolchain?: string;
  readonly leanGithash?: string;
  readonly targets?: readonly PackageTarget[];
}

export interface PackageSetMemberInfo {
  readonly module: string;
  readonly role: "dependency" | "root";
  readonly path: string;
  readonly byteLength: number;
  readonly sha256: string;
  readonly url: string;
}

export interface PackageSetInfo {
  readonly format: string;
  readonly version: number;
  readonly descriptorUrl: string;
  readonly members: readonly PackageSetMemberInfo[];
}

export interface PackageInfo {
  readonly count: number;
  readonly byteLength: number;
  readonly packageCount: number;
  readonly interfaceExports: number;
  readonly hostImports: number;
  readonly metadata: PackageMetadata;
  /** `null` when the package set was given as bytes. */
  readonly packageSet: PackageSetInfo | null;
}

declare const fetchedPackageSet: unique symbol;
/** A verified package set returned by `fetchIrPackageSet`. */
export interface IrPackageSet {
  readonly [fetchedPackageSet]: true;
  readonly format: string;
  readonly version: number;
  readonly descriptorUrl: string | URL;
  readonly members: readonly {
    readonly module: string;
    readonly role: "dependency" | "root";
    readonly path: string;
    readonly byteLength: number;
    readonly sha256: string;
    readonly url: URL;
    readonly bytes: Uint8Array;
  }[];
}

/** A descriptor URL, a fetched set, or member bytes with the root last. */
export type IrPackageSetInput = string | URL | IrPackageSet | readonly Bytes[];

/** Key of an optional cleanup function in a host binding map. */
export declare const VIR_HOST_DISPOSE: unique symbol;

/**
 * Implementation of one `@[vir_js]` target. It must return synchronously. A
 * promise is a valid result only for targets that return `Js.Promise` or `Js.Any`.
 */
export type HostBinding = (...args: any[]) => unknown;

/** Implementations keyed by `@[vir_js]` target name. */
export interface HostBindings {
  readonly [target: string]: HostBinding;
  readonly [VIR_HOST_DISPOSE]?: (() => void) | undefined;
}

/** Bindings supplied by the application, as an object or a `Map`. */
export type HostBindingsInput =
  | HostBindings
  | (Map<string, HostBinding> & { readonly [VIR_HOST_DISPOSE]?: (() => void) | undefined });

export interface HostOptions {
  /** Application bindings. They take precedence over the defaults. */
  readonly hostBindings?: HostBindingsInput | null | undefined;
  /**
   * Omit for the platform defaults, or pass `null` for none. VIR owns and
   * disposes the bindings that a function returns.
   */
  readonly defaultHostBindings?: HostBindingsInput | (() => HostBindingsInput) | null | undefined;
  /**
   * Fail when a program is installed, before any Lean code runs, if a host
   * import has no binding. The error lists every missing target, including
   * those that the program never calls. By default, a missing binding throws
   * only when Lean calls it.
   */
  readonly requireHostBindings?: boolean | undefined;
  readonly imports?:
    | WebAssembly.Imports
    | ((module: WebAssembly.Module, hostState: VirHostState) => WebAssembly.Imports)
    | null
    | undefined;
}

declare const hostState: unique symbol;
/** Opaque state to pass from an `imports` function to `createVirImports`. */
export interface VirHostState {
  readonly [hostState]: true;
}

export interface VirRuntimeFactoryOptions extends HostOptions {
  readonly wasmUrl?: string | URL | null | undefined;
  readonly wasmBytes?: Bytes | null | undefined;
  readonly wasmModule?: WebAssembly.Module | null | undefined;
  /** Load the unstripped companion of `wasmUrl`. */
  readonly debugWasm?: boolean | undefined;
  readonly wasmDebugUrl?: string | URL | null | undefined;
  readonly fetchBytes?: ((url: string | URL) => Bytes | Promise<Bytes>) | undefined;
}

export interface CreateRuntimeOptions {
  readonly irPackageSet?: IrPackageSetInput | null | undefined;
}

/** Compiles the interpreter once and creates independent runtimes. */
export declare class VirRuntimeFactory {
  constructor(options?: VirRuntimeFactoryOptions);
  /** The compiled Wasm module, shared by every runtime of this factory. */
  module(): Promise<WebAssembly.Module>;
  createRuntime<Exports extends LeanExportsOf<Exports> = LeanExports>(
    options?: CreateRuntimeOptions,
  ): Promise<VirRuntime<Exports>>;
  /** Fetch and verify a package set for later use. */
  fetchIrPackageSet(descriptorUrl: string | URL): Promise<IrPackageSet>;
}

export declare function createVirRuntimeFactory(
  options?: VirRuntimeFactoryOptions,
): VirRuntimeFactory;

export declare function createVirRuntime<Exports extends LeanExportsOf<Exports> = LeanExports>(
  options?: VirRuntimeFactoryOptions & CreateRuntimeOptions,
): Promise<VirRuntime<Exports>>;

/** An owned Lean program. */
export interface Program<Exports extends LeanExportsOf<Exports> = LeanExports>
  extends LeanCaller<Exports> {
  readonly status: "active" | "failed" | "disposed";
  /** Release the program. Safe to call more than once. */
  dispose(): void;
}

/** Signatures that the loaded program must have, keyed by declaration name. */
export type ExpectedExports = Readonly<Record<string, CallableInterface>>;

export interface PreparedProgramOptions {
  /** Member bytes with the root last. */
  readonly irPackageSet: readonly Bytes[];
  readonly expectedExports?: ExpectedExports | undefined;
  /** Cancels creation only. */
  readonly signal?: AbortSignal | undefined;
}

export interface PreparedRuntime {
  /** Return a structured-clone snapshot of this verified module preparation. */
  share(): SharedPreparedRuntime;
  createProgram<Exports extends LeanExportsOf<Exports> = LeanExports>(
    options: PreparedProgramOptions,
  ): Promise<Program<Exports>>;
}

/** Runtime preparation metadata paired with its compiled Wasm module. */
export interface SharedPreparedRuntime {
  readonly protocol: "lean-vir-prepared-runtime-v1";
  readonly module: WebAssembly.Module;
  readonly compatibility: Readonly<{ leanRevision: string; virVersion: number }>;
  readonly runtimeContentId: string;
}

export interface PrepareRuntimeFromBytesOptions extends HostOptions {
  readonly wasmBytes: Bytes;
  /** Parsed `bundle.json` of the resource runtime bundle. */
  readonly runtimeManifest: unknown;
  /** Content ID selected by your build, not read from the manifest. */
  readonly expectedRuntimeContentId: string;
  readonly signal?: AbortSignal | undefined;
  readonly preparedRuntime?: never;
}

/** Adopt one prepared runtime handoff in a worker. Host bindings are local. */
export interface PrepareRuntimeFromSnapshotOptions extends HostOptions {
  readonly preparedRuntime: SharedPreparedRuntime;
  /** Independently selected runtime content ID; it is checked against the handoff. */
  readonly expectedRuntimeContentId: string;
  readonly signal?: AbortSignal | undefined;
  readonly wasmBytes?: never;
  readonly runtimeManifest?: never;
}

export type PrepareRuntimeOptions =
  | PrepareRuntimeFromBytesOptions
  | PrepareRuntimeFromSnapshotOptions;

/** Verify runtime bytes once and return a creator of owned programs. */
export declare function prepareRuntime(options: PrepareRuntimeOptions): Promise<PreparedRuntime>;

export type ProgramCreationPhase =
  | "runtime-manifest"
  | "program-pack"
  | "resource-fetch"
  | "integrity"
  | "compatibility"
  | "program-validation"
  | "runtime-creation";

/**
 * An uncaught error that Lean code raised, as in `throw (.new "message")`.
 * JavaScript values that Lean rethrows arrive unchanged.
 *
 * The error can come from an inner call that host code made. Check
 * `runtime.failure` or `program.status` before you use the runtime again.
 *
 * Each SDK copy and resource bundle has its own error classes. Compare
 * `error?.name` with `"LeanError"` when an error can come from another copy.
 */
export declare class LeanError extends Error {
  constructor(message?: string);
}

/**
 * An argument of a call or callback does not fit its Lean type. The function
 * that it was passed to did not run. Like a `LeanError`, it can come from an
 * inner call. `name` is `"LeanArgumentError"`.
 */
export declare class LeanArgumentError extends TypeError {
  private constructor();
  /** The Lean parameter name, or `null` for a callback argument. */
  readonly argument: string | null;
  /** Position in the call, from 0. */
  readonly index: number;
  /** The underlying failure, when there is one. */
  readonly cause?: unknown;
}

/**
 * Preparing a runtime, or loading or creating a program, failed. `name` is
 * `"ProgramCreationError"`, `"AbortError"` after cancellation, or
 * `"TimeoutError"` after the acquisition deadline.
 */
export declare class ProgramCreationError extends Error {
  private constructor();
  readonly phase: ProgramCreationPhase;
  readonly context: Readonly<Record<string, unknown>>;
  readonly cause?: unknown;
  /** Present when cleanup also failed. The value can be anything. */
  readonly cleanupError?: unknown;
}

/** Build the import object for a custom `imports` function. */
export declare function createVirImports(
  module: WebAssembly.Module,
  overrides?: WebAssembly.Imports,
  hostState?: VirHostState | null,
): WebAssembly.Imports;

export declare function fetchBytes(url: string | URL, init?: RequestInit): Promise<Uint8Array>;
export declare function debugWasmUrlFor(wasmUrl?: string | URL): string;
export declare function hasExternrefTableSupport(): boolean;
/** Throws when the engine cannot hold JavaScript values in Wasm tables. */
export declare function requireExternrefTableSupport(): void;

export declare const IR_PACKAGE_SET_FORMAT: string;
export declare const IR_PACKAGE_SET_VERSION: number;
export declare const VIR_WASM_RELEASE_FILE: string;
export declare const VIR_WASM_DEV_FILE: string;
export declare const PACKAGE_TARGET_MODE: {
  readonly EXPLICIT: "explicit";
  readonly PACKAGE_ONLY: "packageOnly";
  readonly ALL: "all";
  readonly MARKED: "marked";
  readonly MARKED_MODULE: "markedModule";
};
export declare function packageTargetModeLabel(mode: unknown): string | null;
export declare function formatPackageTarget(
  target: PackageTarget | null | undefined,
  options?: { readonly compact?: boolean | undefined },
): string;
