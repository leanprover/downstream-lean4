/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { validateIrPackageSetMembers } from "../runtime/ir-package.js";
import { resolveProgramExports } from "./program-exports.js";

export function creationError(phase, cause, context = {}, name = "Error", operation = "program creation") {
  const error = new Error(`${operation} failed during ${phase}`, { cause });
  error.name = name;
  error.phase = phase;
  error.context = Object.freeze({ ...context });
  return error;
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

export function readOwnedProgramRoot(compatibility, packages, packageInfo) {
  const { manifests, root } = validateIrPackageSetMembers(packages, {
    members: packageInfo?.members ?? null,
  });
  for (const manifest of manifests) {
    if (manifest.metadata.leanGithash !== compatibility.leanRevision) {
      throw new Error(
        "program compiled identity does not match resource compatibility",
      );
    }
  }
  return root;
}

// prepare supplies private, verified bytes and an instantiator.
export function openOwnedProgram({ expected, prepare, ...options }) {
  return runProgramOperation(options, async (operation) => {
    const { perform, checkStopped, fail, detach, setPhase } = operation;
    let runtime = null;
    try {
      const { packages, packageInfo = null, root, instantiate } = await prepare(operation);
      checkStopped();
      setPhase("program-validation");
      const declarations = resolveProgramExports(root.manifest.exports, expected);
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
      return Object.freeze({
        get status() {
          return runtime === null
            ? "disposed"
            : runtime.failure === null
              ? "active"
              : "failed";
        },
        call(declaration, ...args) {
          if (runtime === null) throw new Error("program has been disposed");
          const entry = declarations.get(declaration);
          if (entry === undefined)
            throw new Error(`unknown program export ${declaration}`);
          return runtime.callEntry(entry, args);
        },
        callWith(options, declaration, ...args) {
          if (runtime === null) throw new Error("program has been disposed");
          if (!declarations.has(declaration))
            throw new Error(`unknown program export ${declaration}`);
          return runtime.callWith(options, declaration, ...args);
        },
        dispose() {
          const owned = runtime;
          if (owned === null) return;
          // Detach before cleanup so reentrant calls cannot reacquire ownership.
          runtime = null;
          declarations.clear();
          owned.dispose();
        },
      });
    } catch (error) {
      const failure = fail(error);
      const owned = runtime;
      runtime = null; // Detach before invoking arbitrary cleanup, even on throw.
      if (owned !== null) {
        try {
          owned.dispose();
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
