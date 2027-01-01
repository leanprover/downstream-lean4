/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Types of the `runtime.js` module in a resource bundle. Applications import
// that module by URL, so name its type at the import:
//
//   type Loader = typeof import("./js/resource-program.js");
//   const { createProgram }: Loader = await import(runtimeModuleUrl);

import type {
  ExpectedExports,
  HostOptions,
  LeanExports,
  LeanExportsOf,
  Program,
} from "./vir-runtime.js";

// Listed one by one: `export type *` would also list the names of runtime values
// that this module does not have.
export type {
  BoundaryInterface, Bytes, CallableInterface, CallOptions, Effect, ExpectedExports, HostBinding,
  HostBindings, HostBindingsInput, HostOptions, LeanArguments, LeanCaller, LeanExports, LeanExportsOf,
  Program, ProgramCreationPhase, ValueRepresentation, VirHostState,
} from "./vir-runtime.js";
export { LeanArgumentError, LeanError, ProgramCreationError } from "./vir-runtime.js";

export interface ProgramProgress {
  /** Track bytes per phase. Events for `program-pack` and `runtime-payloads` can interleave. */
  readonly phase:
    | "runtime-manifest"
    | "program-pack"
    | "runtime-payloads"
    | "program-validation"
    | "compile"
    | "instantiate";
  /** Decoded bytes, or `null` for phases that download nothing. */
  readonly loaded: number | null;
  /** `null` when the size is unknown. */
  readonly total: number | null;
}

export interface ProgramUrls {
  /** Same-origin URL without credentials, query or fragment. */
  readonly runtimeManifestUrl: URL;
  /** Same-origin URL without credentials, query or fragment. */
  readonly programPackUrl: URL;
}

export interface LoadOptions {
  readonly onProgress?: ((event: ProgramProgress) => void) | undefined;
  /** Cancels loading only. */
  readonly signal?: AbortSignal | undefined;
}

declare const preparedAssets: unique symbol;
/**
 * Verified assets that can create any number of programs in this realm. Pass
 * the original handle to `createProgram`. Copies and wrappers are rejected.
 */
export interface PreparedProgramAssets {
  readonly [preparedAssets]: true;
  /** A one-shot port for creating a program in another thread. */
  share(): MessagePort;
}

export type CreateProgramOptions = LoadOptions &
  HostOptions & { readonly expectedExports?: ExpectedExports | undefined } & (
    | (ProgramUrls & { readonly prepared?: never })
    | {
        readonly prepared: PreparedProgramAssets | MessagePort;
        readonly runtimeManifestUrl?: never;
        readonly programPackUrl?: never;
      }
  );

/** Load and verify a program once, to create it later. */
export declare function prepareProgramAssets(
  options: ProgramUrls & LoadOptions,
): Promise<PreparedProgramAssets>;

/** Create an independent Lean program. */
export declare function createProgram<Exports extends LeanExportsOf<Exports> = LeanExports>(
  options: CreateProgramOptions,
): Promise<Program<Exports>>;
