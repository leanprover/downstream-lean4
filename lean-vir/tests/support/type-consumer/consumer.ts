/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Compiled by tests/packages/type-declarations.test.mjs in strict mode beside
// the SDK files. Every @ts-expect-error must stay an error. Never executed.

import {
  createVirImports, createVirRuntime, createVirRuntimeFactory, prepareRuntime, VirRuntimeFactory,
  LeanArgumentError, LeanError, ProgramCreationError,
  PACKAGE_TARGET_MODE, VIR_HOST_DISPOSE, type HostBinding, type HostBindings,
  type PreparedRuntime, type SharedPreparedRuntime, type VirRuntime,
} from "SDK/vir-runtime.js";
import { createVirRuntime as createNodeRuntime } from "SDK/vir-runtime-node.js";
import { createBrowserHostBindings, createHostLifecycle } from "SDK/vir-host-bindings.js";
import { createBrowserReactHostBindings, useBoundarySignal, useCommittedEffect } from "SDK/vir-react-host-bindings.js";
import type { CreateProgramOptions } from "SDK/resource-program.js";
import type { CallableInterface } from "SDK/native-value-interfaces.js";

type Equal<A, B> = (<T>() => T extends A ? 1 : 2) extends <T>() => T extends B ? 1 : 2 ? true : false;
function same<A, B>(_equal: Equal<A, B>): void {}

interface Greeter {
  "Greeter.greet": (name: string) => string;
  "Greeter.count": () => bigint;
}

export async function untyped(member: Uint8Array) {
  const vir = await createVirRuntime({ wasmUrl: "vir-upstream.wasm", irPackageSet: [member] });
  const value = vir.call("Any.name", 1n, "two", [3]);
  same<typeof value, unknown>(true);
  // @ts-expect-error results are unknown until the caller narrows them
  value.length;
  // @ts-expect-error the entry is a string
  vir.call(1);
  const { timings } = vir.callTimed("Any.name");
  same<typeof timings.totalMs, number>(true);
  vir.callWith({ resultRepresentation: "json-safe-v1" }, "Any.name", {});
  // @ts-expect-error unknown representation
  vir.callWith({ resultRepresentation: "json" }, "Any.name");
  const stop = vir.onFailure((error) => console.error(error.message));
  stop();
  if (vir.failure !== null) console.error(vir.failure.message);
  // @ts-expect-error the manifest is null before a package is installed
  vir.interfaceManifest.exports;
  for (const { entry, args } of vir.interfaceManifest?.exports ?? [])
    console.log(entry, args.map((arg) => arg.type.value.tag));
  // @ts-expect-error read-only
  vir.failure = null;
  // @ts-expect-error internal members are not part of the API
  vir.hostState;
  vir.dispose();
}

export async function typed() {
  const vir = await createVirRuntime<Greeter>({ wasmUrl: new URL("https://example.org/vir.wasm") });
  const text = vir.call("Greeter.greet", "Ada");
  same<typeof text, string>(true);
  const count = vir.callTimed("Greeter.count");
  same<typeof count.value, bigint>(true);
  // @ts-expect-error unknown export
  vir.call("Greeter.gret", "Ada");
  // @ts-expect-error wrong argument type
  vir.call("Greeter.greet", 1);
  // @ts-expect-error missing argument
  vir.call("Greeter.greet");
  const loose: VirRuntime = await createNodeRuntime();
  loose.loadIrPackageSetBytes([new ArrayBuffer(8)]);
}

interface Labels extends Greeter {
  "Labels.first": (name: string) => string;
}
export function byName(vir: VirRuntime<Labels>, any: keyof Labels, label: "Greeter.greet" | "Labels.first") {
  const text = vir.call(label, "Ada");
  same<typeof text, string>(true);
  vir.callTimed(label, "Ada");
  // @ts-expect-error one of these exports takes no arguments
  vir.call(any, "Ada");
  // @ts-expect-error one of these exports takes no arguments
  vir.callTimed(any, "Ada");
  // @ts-expect-error the others need an argument
  vir.call(any);
  // @ts-expect-error the others need an argument
  vir.callTimed(any);
}
// @ts-expect-error exports must be functions
export type NotCallable = VirRuntime<{ value: string }>;

export async function factories(wasmModule: WebAssembly.Module) {
  const factory: VirRuntimeFactory = createVirRuntimeFactory({
    wasmModule,
    defaultHostBindings: () => createBrowserHostBindings({ reactHostBindings: createBrowserReactHostBindings }),
    hostBindings: { "app.log": (text: string) => console.log(text) },
    imports: (module, hostState) => createVirImports(module, {}, hostState),
  });
  const set = await factory.fetchIrPackageSet("Root.irpkg-set.json");
  await factory.createRuntime<Greeter>({ irPackageSet: set });
  await factory.createRuntime({ irPackageSet: "Root.irpkg-set.json" });
  new VirRuntimeFactory({ wasmBytes: new Uint8Array(), defaultHostBindings: null, requireHostBindings: true });
  // @ts-expect-error unknown option
  createVirRuntimeFactory({ wasmURL: "vir-upstream.wasm" });
  // @ts-expect-error only fetchIrPackageSet creates a package set object
  await factory.createRuntime({ irPackageSet: { format: "x", version: 1, descriptorUrl: "", members: [] } });
  // @ts-expect-error pass the React factory, not its result
  createBrowserHostBindings({ reactHostBindings: createBrowserReactHostBindings(createHostLifecycle()) });
  // @ts-expect-error bindings are functions
  const bad: HostBindings = { "app.log": "text" };
  const map = new Map<string, HostBinding>([["app.flip", (value: boolean) => !value]]);
  createVirRuntimeFactory({ hostBindings: map, defaultHostBindings: map });
  createVirRuntimeFactory({ defaultHostBindings: () => Object.assign(map, { [VIR_HOST_DISPOSE]: () => {} }) });
  // @ts-expect-error map values are functions
  createVirRuntimeFactory({ hostBindings: new Map([["app.flip", true]]) });
  const owned: HostBindings = { ...createBrowserHostBindings(), [VIR_HOST_DISPOSE]: () => {} };
  const boundarySignal = useBoundarySignal();
  same<typeof boundarySignal, AbortSignal | null>(true);
  useCommittedEffect((signal, isCurrent) => {
    same<typeof signal, AbortSignal>(true);
    same<typeof isCurrent, () => boolean>(true);
  }, [] as const, boundarySignal);
  const startTask = (signal: AbortSignal): void => { signal.throwIfAborted(); };
  useCommittedEffect(signal => startTask(signal), [startTask], boundarySignal);
  // @ts-expect-error start the task synchronously, with signal-based cleanup
  useCommittedEffect(async () => {});
  // @ts-expect-error a returned cleanup function would be ignored
  useCommittedEffect(() => () => {});
  same<typeof PACKAGE_TARGET_MODE.ALL, "all">(true);
  return [bad, owned];
}

export async function programs(runtimeManifest: unknown, wasmBytes: Bytes, signal: AbortSignal | undefined) {
  const greet: CallableInterface = {
    args: [{ native: { type: { tag: "string" } }, value: { tag: "string" } }],
    result: { native: { type: { tag: "string" } }, value: { tag: "string" } },
    effect: "pure",
  };
  try {
    const runtime = await prepareRuntime({ wasmBytes, runtimeManifest, expectedRuntimeContentId: "0", signal });
    const program = await runtime.createProgram<Greeter>({
      irPackageSet: [wasmBytes], expectedExports: { "Greeter.greet": greet },
    });
    same<typeof program.status, "active" | "failed" | "disposed">(true);
    program.call("Greeter.greet", "Ada").toUpperCase();
    // @ts-expect-error host options belong to prepareRuntime
    await runtime.createProgram({ irPackageSet: [wasmBytes], hostBindings: {} });
    program.dispose();
  } catch (error) {
    if (!(error instanceof ProgramCreationError)) throw error;
    const { phase, cause } = error;
    if (phase === "integrity") console.error(cause);
    // @ts-expect-error unknown phase
    if (phase === "download") return;
  }
}

export async function workerPreparation(
  prepared: PreparedRuntime,
  expectedRuntimeContentId: string,
  worker: Worker,
) {
  const snapshot: SharedPreparedRuntime = prepared.share();
  worker.postMessage({ preparedRuntime: snapshot });
  return prepareRuntime({ preparedRuntime: snapshot, expectedRuntimeContentId });
}
type Bytes = Uint8Array | ArrayBuffer;

export function describe(error: unknown): string {
  if (error instanceof LeanError) return error.message;
  if (error instanceof LeanArgumentError) {
    same<typeof error.argument, string | null>(true);
    same<typeof error.cause, unknown>(true);
    return `${error.argument ?? error.index}: ${error.message}`;
  }
  // @ts-expect-error not an Error yet
  return error.message;
}
// @ts-expect-error only VIR creates these
new LeanArgumentError("no");

type Loader = typeof import("SDK/resource-program.js");
same<keyof Loader,
  "createProgram" | "prepareProgramAssets" | "LeanArgumentError" | "LeanError" | "ProgramCreationError">(true);
export async function application(url: string, urls: { runtimeManifestUrl: URL; programPackUrl: URL }) {
  const { createProgram, prepareProgramAssets }: Loader = await import(url);
  const program = await createProgram<Greeter>({
    ...urls, onProgress: ({ phase, loaded, total }) => console.log(phase, loaded, total),
  });
  same<ReturnType<typeof program.call<"Greeter.count">>, bigint>(true);
  const prepared = await prepareProgramAssets(urls);
  await createProgram({ prepared, requireHostBindings: true });
  await createProgram({ prepared: prepared.share() });
  // @ts-expect-error a wrapper is not the original handle
  await createProgram({ prepared: { share: () => prepared.share() } });
  // @ts-expect-error URLs and prepared assets exclude each other
  await createProgram({ ...urls, prepared });
  // @ts-expect-error URL objects, not strings
  const strings: CreateProgramOptions = { runtimeManifestUrl: "bundle.json", programPackUrl: "app.virres" };
  return strings;
}
