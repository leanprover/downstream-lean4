/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { admitOwnedPackageSet } from "../runtime/ir-package.js";
import { ProgramCreationError } from "../runtime/errors.js";
import { resolveProgramExports } from "./program-exports.js";

// All members agree on the compiler identity after package admission.
// Both resource routes must also match the selected runtime.
export function admitProgramPackages(leanRevision, packages, packageInfo = null) {
  const snapshot = admitOwnedPackageSet(packages, packageInfo);
  if (snapshot.root.manifest.metadata.leanGithash !== leanRevision)
    throw new Error("program compiled identity does not match resource compatibility");
  return snapshot;
}

export function creationError(phase, cause, context = {}, name = undefined, operation = "program creation") {
  return new ProgramCreationError(`${operation} failed during ${phase}`, { phase, context, cause, name });
}

export async function runProgramOperation({
  signal,
  initialPhase = "program-validation",
  acquisitionTimeoutMs = null,
  operation = "program creation",
}, run) {
  const errorAt = (phase, cause, context, name) =>
    creationError(phase, cause, context, name, operation);
  if (signal?.aborted)
    throw errorAt(initialPhase, signal.reason, {}, "AbortError");
  const controller = new AbortController();
  let primary = null;
  let phase = initialPhase;
  const pendingPhases = [];
  const currentPhase = () => pendingPhases.at(-1)?.phase ?? phase;
  const stop = (error) => {
    if (primary === null) {
      primary = error;
      controller.abort(error);
    }
    return primary;
  };
  const checkStopped = () => {
    if (primary !== null) throw primary;
  };
  const abort = () =>
    stop(errorAt(currentPhase(), signal.reason, {}, "AbortError"));
  signal?.addEventListener("abort", abort, { once: true });
  const timeout =
    acquisitionTimeoutMs === null
      ? null
      : setTimeout(
          () =>
            stop(
              errorAt(
                currentPhase(),
                new Error("resource acquisition timeout"),
                {},
                "TimeoutError",
              ),
            ),
          acquisitionTimeoutMs,
        );
  let detached = false;
  const detach = () => {
    if (detached) return;
    detached = true;
    if (timeout !== null) clearTimeout(timeout);
    signal?.removeEventListener("abort", abort);
  };
  const fail = (cause, at = currentPhase(), context = {}) =>
    stop(primary ?? errorAt(at, cause, context));
  const perform = async (nextPhase, action, context = {}) => {
    const pending = { phase: nextPhase };
    pendingPhases.push(pending);
    try {
      checkStopped();
      const value = await action();
      checkStopped();
      return value;
    } catch (cause) {
      throw fail(cause, nextPhase, context);
    } finally {
      pendingPhases.splice(pendingPhases.indexOf(pending), 1);
    }
  };
  try {
    const result = await run({
      signal: controller.signal, perform, checkStopped, fail, detach,
      setPhase(nextPhase) { phase = nextPhase; },
    });
    checkStopped();
    return result;
  } catch (error) {
    throw fail(error);
  } finally {
    detach();
  }
}

// prepare supplies private, verified bytes and an instantiator.
export function openOwnedProgram({ expected, prepare, ...options }) {
  return runProgramOperation(options, async (operation) => {
    const { perform, checkStopped, fail, detach, setPhase } = operation;
    let runtime = null;
    try {
      const { packageSet, instantiate } = await prepare(operation);
      const { packages, packageInfo, root } = packageSet;
      checkStopped();
      setPhase("program-validation");
      // Admission already checked that the root export names are unique.
      if (expected?.size) resolveProgramExports(root.manifest.exports, expected);
      // Assign before the post-await abort check so a late owned instance cannot
      // escape cleanup. Creation itself may be non-preemptible.
      await perform("runtime-creation", async () => {
        runtime = await instantiate();
        // Own the instance before installation: partial initialization or an abort
        // must still dispose it, preserving the primary creation error.
        checkStopped();
        runtime.installIrPackageSetBytes(packages, packageInfo, root);
      });
      setPhase("program-validation");
      // Installation binds the exact admitted entries to this instance's
      // call cache. A different export list cannot satisfy that invariant.
      if (runtime.interfaceManifest.exports !== root.manifest.exports)
        throw new Error("installed program exports differ from the validated root");
      checkStopped();
      detach(); // Final check and ownership handoff have no intervening await.
      return programFacade(runtime);
    } catch (error) {
      const failure = fail(error);
      if (runtime !== null) {
        try {
          runtime.dispose();
        } catch (cleanupError) {
          Object.defineProperty(failure, "cleanupError", {
            value: cleanupError,
            enumerable: true,
          });
        }
      }
      throw failure;
    }
  });
}

// Retain only the installed runtime. The preflight map, acquisition callbacks
// and private byte snapshot have no role in the published program.
function programFacade(runtime) {
  function requireEntry(declaration) {
    if (runtime === null) throw new Error("program has been disposed");
    const entry = runtime.findManifestEntry(declaration);
    if (entry === null) throw new Error(`unknown program export ${declaration}`);
    return entry;
  }

  return Object.freeze({
    get status() {
      if (runtime === null) return "disposed";
      return runtime.failure === null ? "active" : "failed";
    },
    call(declaration, ...args) {
      const entry = requireEntry(declaration);
      return runtime.callEntry(entry, args);
    },
    callWith(options, declaration, ...args) {
      requireEntry(declaration);
      return runtime.callWith(options, declaration, ...args);
    },
    dispose() {
      const owned = runtime;
      runtime = null; // Detach before cleanup, including reentrant disposal.
      owned?.dispose();
    },
  });
}
