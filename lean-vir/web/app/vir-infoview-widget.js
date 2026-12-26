/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import * as React from "react";
import { DocumentPosition, EditorContext, InteractiveCode, TaggedText_stripTags, useClientNotificationEffect, useEvent, useRpcSession, useServerNotificationEffect } from "@leanprover/infoview";
import { createBrowserHostBindings } from "../src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../src/vir-react-host-bindings.js";
import { createVirRuntime as createBundledVirRuntime } from "../src/vir-runtime.js";
import { widgetErrorMessage as errorMessage } from "./vir-widget-errors.js";
import { isEffectfulInterfaceEffect } from "../src/runtime/interface-effects.js";
import { assertResourceCompatibility } from "../src/resources/compatibility.js";
import { sha256Hex, validateEnvelope, verifyResourceFile } from "../src/resources/descriptor.js";
import { collectCleanupError } from "../src/runtime/cleanup.js";

// A widget module that imports this one opens its own programs with these.
export {
  LeanArgumentError,
  LeanError,
  prepareRuntime,
  ProgramCreationError,
} from "../src/vir-runtime.js";

const e = React.createElement;
const wasmModuleCache = new Map();

const shellStyle = {
  display: "grid",
  gap: "0.5rem",
  minWidth: 0,
};

const statusStyle = {
  margin: 0,
  whiteSpace: "pre-wrap",
  fontFamily: "ui-monospace, SFMono-Regular, Menlo, Consolas, monospace",
  fontSize: "0.82rem",
};

export default function VirInfoviewWidget(props) {
  const rpcSession = useRpcSession();
  // Upstream can reconnect when this hook runs. Loading-state updates must not
  // themselves manufacture fresh contexts and repeatedly retry a broken server.
  return e(WidgetLoader, { widgetProps: props, rpcSession });
}

function shouldAcquire(previous, requestKey, rpcSession) {
  return previous?.requestKey !== requestKey ||
    previous.phase === "discarded" ||
    (previous.phase === "failed" && previous.rpcSession !== rpcSession);
}

// Only a fresh service enters this slot. Take it before running any cleanup
// since a host callback may reenter the shell or throw.
function takeCandidate(attempt) {
  const candidate = attempt.candidate;
  attempt.candidate = null;
  return candidate;
}

function discardCandidate(attempt, errors) {
  const candidate = takeCandidate(attempt);
  if (!candidate) return;
  const cleanup = () => candidate.service.runtime.dispose();
  if (errors) return collectCleanupError(errors, cleanup);
  try {
    cleanup();
  } catch (error) {
    console.error(error);
  }
}

function cancelPrepared(attempt) {
  // During a factory call the loader still owns cleanup. Let it unwind first.
  if (attempt?.phase !== "prepared") return;
  attempt.phase = "discarded";
  discardCandidate(attempt);
}

const loadingStatus = { kind: "loading", message: "Loading VIR widget..." };

function useWidget(props, rpcSession) {
  const [status, setStatus] = React.useState(loadingStatus);
  const [loaded, setLoaded] = React.useState(null);
  const [prepared, setPrepared] = React.useState(null);
  const acquisitionRef = React.useRef(null);
  const configurationKey = JSON.stringify([
    props.pos?.uri,
    props.wasmPath === undefined ? "" : props.wasmPath,
    props.irPackage?.entry,
  ]);
  const requestKey = JSON.stringify([configurationKey, props.irPackage?.fingerprint]);
  const displayed = loaded?.configurationKey === configurationKey ? loaded : null;
  // Keep observing the displayed generation until the replacement is accepted.
  const store = displayed?.failureStore ?? idleStore;
  const failure = React.useSyncExternalStore(store.subscribe, store.getSnapshot, idleStore.getSnapshot);

  // Suspense can disconnect layout alone. Hold the result until layout
  // reconnects or passive cleanup releases the wait with no committed key.
  const committedKey = React.useRef(null);
  const paused = React.useRef(null);
  function pauseHandoff() {
    committedKey.current = null;
    if (paused.current) return;
    let resolve;
    const promise = new Promise(done => { resolve = done; });
    paused.current = { promise, resolve };
  }
  function resumeHandoff() {
    const pending = paused.current;
    paused.current = null;
    pending?.resolve();
  }
  React.useLayoutEffect(() => {
    committedKey.current = requestKey;
    resumeHandoff();
    return pauseHandoff;
  }, [requestKey]);
  React.useEffect(() => () => {
    resumeHandoff();
    cancelPrepared(acquisitionRef.current);
  }, []);

  function isCurrent(attempt) {
    // A trap is synchronous even if its notification is still queued.
    const runtime = displayed?.service.runtime;
    return attempt === acquisitionRef.current && attempt.requestKey === committedKey.current &&
      (!runtime || (runtime.failure === null && !runtime.disposed));
  }

  function failAcquisition(attempt, error) {
    const errors = [error];
    discardCandidate(attempt, errors);
    const cause = errors.length === 1
      ? error
      : new AggregateError(errors, "VIR widget loading failed");
    if (isCurrent(attempt)) {
      attempt.phase = "failed";
      setStatus({ kind: "error", message: errorMessage(cause, attempt.setupHint) });
    } else {
      attempt.phase = "discarded";
      console.error(cause);
    }
  }

  async function acquire(attempt) {
    const installed = displayed?.service ?? null;
    try {
      const config = widgetRuntimeConfigFromProps(props);
      attempt.setupHint = config.setupHint;
      const service = await loadRuntimeService({ rpcSession: attempt.rpcSession, config, previous: installed });
      if (service !== installed) attempt.candidate = { service };
      while (paused.current && acquisitionRef.current === attempt) {
        await paused.current.promise;
      }
      if (!isCurrent(attempt)) return;
      const candidate = attempt.candidate;
      if (!candidate) {
        attempt.phase = "published";
        setStatus({ kind: "ready" });
        return;
      }
      const entry = validateWidgetComponentEntry(candidate.service.runtime, config.irPackage.entry);
      candidate.component = candidate.service.runtime.call(entry.entry);
      if (typeof candidate.component !== "function") {
        throw new Error(`VIR widget component entry ${entry.entry} did not return a JavaScript function`);
      }
      // A factory can reenter the host. Suspense can defer the layout
      // handoff, but full removal or a trap must invalidate this attempt.
      if (!paused.current && !isCurrent(attempt)) return;
      attempt.phase = "prepared";
      setPrepared(candidate);
    } catch (error) {
      while (paused.current && acquisitionRef.current === attempt) {
        await paused.current.promise;
      }
      failAcquisition(attempt, error);
    } finally {
      if (attempt.phase === "loading") {
        attempt.phase = "discarded";
        discardCandidate(attempt);
      }
    }
  }

  React.useLayoutEffect(() => {
    if (failure !== null) {
      // Invalidate even an in-flight refresh. A different request can recover.
      const attempt = acquisitionRef.current;
      acquisitionRef.current = { requestKey: attempt.requestKey, phase: "retired" };
      cancelPrepared(attempt);
      setLoaded(null);
      setStatus({
        kind: "error",
        failure,
        message: errorMessage(
          failure,
          "This widget runtime has failed. Reload the Infoview panel or change the widget code to start a fresh runtime.",
        ),
      });
    }
    if (!prepared) return;
    setPrepared(null);
    const attempt = acquisitionRef.current;
    if (attempt.candidate !== prepared) return;
    if (!isCurrent(attempt)) {
      cancelPrepared(attempt);
      return;
    }
    // A callback created by the factory can fail before its first render.
    const runtime = prepared.service.runtime;
    if (runtime.failure !== null) {
      failAcquisition(attempt, runtime.failure);
      return;
    }
    // This layout effect transfers ownership. The loader no longer has
    // a candidate to dispose, even if rendering the component throws.
    const candidate = takeCandidate(attempt);
    attempt.phase = "published";
    setLoaded({
      ...candidate,
      configurationKey,
      generation: (displayed?.generation ?? 0) + 1,
      failureStore: widgetFailureStore(runtime, new WeakRef(setLoaded)),
    });
    setStatus({ kind: "ready" });
  }, [prepared, requestKey, failure, displayed]);

  React.useEffect(() => {
    const previous = acquisitionRef.current;
    if (!shouldAcquire(previous, requestKey, rpcSession)) return;
    const attempt = { requestKey, rpcSession, phase: "loading", candidate: null };
    acquisitionRef.current = attempt;
    cancelPrepared(previous);
    if (!displayed) {
      setLoaded(null);
      setStatus(loadingStatus);
    }
    acquire(attempt);
  }, [requestKey, rpcSession, status]);

  return { status, displayed, failure, requestKey };
}

function WidgetLoader({ widgetProps, rpcSession }) {
  const { status, displayed, failure, requestKey } = useWidget(widgetProps, rpcSession);
  return e(
    "section",
    {
      className: "vir-infoview-widget-shell",
      "data-vir-infoview-state": status.kind,
      onClick: stopInfoviewEvent,
      onContextMenu: stopInfoviewEvent,
      onMouseDown: stopInfoviewEvent,
      onPointerDown: stopInfoviewEvent,
      style: shellStyle,
    },
    e(FatalRuntimeBoundary, { requestKey, failure: failure ?? status.failure ?? null },
      failure === null && displayed
        ? e(displayed.component, { ...widgetProps, key: displayed.generation })
        : null,
    ),
    status.kind === "ready"
      ? null
      : e(
          "pre",
          { className: "vir-infoview-widget-status", style: statusStyle },
          status.message,
        ),
  );
}

const idleStore = {
  subscribe: () => () => {},
  getSnapshot: () => null,
};

// A published generation has one shell. Its failure belongs to the runtime
// even while React has disconnected the shell's effects. Keep no strong
// React references after unsubscribe. Only failed runtimes need hard disposal.
function widgetFailureStore(runtime, owner) {
  let notify = null;
  const disposeIfFailed = () => {
    if (runtime.failure === null || runtime.disposed) return;
    const errors = [runtime.failure];
    collectCleanupError(errors, () => runtime.dispose());
    if (errors.length > 1) {
      console.error(new AggregateError(errors, "VIR widget runtime failed during disposal"));
    }
  };
  runtime.onFailure(() => {
    if (notify) {
      notify();
      return;
    }
    // Activity can reconnect an unchanged child without rendering it first.
    // Invalidate only this generation while its subscription is disconnected.
    // React retains the setter while hidden. Escaped callbacks must not keep
    // the shell alive after removal.
    try {
      const setLoaded = owner.deref();
      setLoaded?.(current => current?.service.runtime === runtime ? { ...current } : current);
    } finally {
      disposeIfFailed();
    }
  });
  return {
    getSnapshot: () => runtime.failure,
    subscribe(listener) {
      notify = listener;
      return () => {
        notify = null;
        // When the entire tree is removed, parent cleanup precedes the
        // children's. Let them finish before releasing their callback cells.
        if (runtime.failure !== null) queueMicrotask(disposeIfFailed);
      };
    },
  };
}

// Keep the shell mounted when removing a failed component invokes Lean-backed
// effect cleanup. Such callbacks must still reject on a failed runtime; ordinary
// rendering/cleanup errors continue to the upstream Infoview error boundary.
class FatalRuntimeBoundary extends React.Component {
  state = { error: null, requestKey: this.props.requestKey };

  static getDerivedStateFromProps(props, state) {
    return props.requestKey === state.requestKey
      ? null
      : { error: null, requestKey: props.requestKey };
  }

  static getDerivedStateFromError(error) {
    // `null` and `undefined` are valid JavaScript thrown values. Keep them
    // distinct from the null sentinel used for an empty boundary state.
    return { error: { value: error } };
  }

  componentDidCatch(error) {
    // React may batch several cleanup errors into one render. Check every
    // reported error, including ones replaced in the rendered error state.
    if (this.props.failure === null ||
        !isExpectedRetirementError(error, this.props.failure)) throw error;
  }

  render() {
    if (this.state.error !== null) {
      const error = this.state.error.value;
      if (this.props.failure === null ||
          !isExpectedRetirementError(error, this.props.failure)) {
        throw error;
      }
      return null;
    }
    return this.props.children;
  }
}

function stopInfoviewEvent(event) {
  event.stopPropagation();
}

// Suppression requires every failure to be attributable to this retirement.
// A mixed aggregate must reach the upstream boundary intact.
function isExpectedRetirementError(error, failure, ancestors = new Set()) {
  if (error === failure) return true;
  if (error === null || (typeof error !== "object" && typeof error !== "function") || ancestors.has(error)) {
    return false;
  }
  ancestors.add(error);
  try {
    const expected = value => isExpectedRetirementError(value, failure, ancestors);
    const cause = error.cause;
    if (error instanceof AggregateError) {
      const errors = error.errors;
      if (!Array.isArray(errors) || errors.length === 0) return false;
      for (let index = 0; index < errors.length; index++) {
        if (!expected(errors[index])) return false;
      }
      return cause === undefined || expected(cause);
    }
    return expected(cause);
  } catch {
    // Uninspectable errors cannot establish that suppression is appropriate.
    return false;
  } finally {
    ancestors.delete(error);
  }
}

export function validateWidgetComponentEntry(runtime, entryName) {
  const entry = runtime.findManifestEntry(entryName);
  if (entry === null || entry === undefined) {
    throw new Error(`VIR widget component entry not found: ${entryName}`);
  }
  if (
    !isEffectfulInterfaceEffect(entry.effect) ||
    entry.args?.length !== 0 ||
    entry.result?.native?.type?.tag !== "resource"
  ) {
    throw new Error(
      `VIR widget component entry ${entryName} must be an effectful () -> Component entry`,
    );
  }
  return entry;
}

function requiredString(value, label) {
  if (typeof value !== "string" || value.length === 0) {
    throw new Error(`VIR widget ${label} must be a non-empty string`);
  }
  return value;
}

function optionalString(value, label) {
  if (value === undefined || value === null) {
    return "";
  }
  if (typeof value !== "string") {
    throw new Error(`VIR widget ${label} must be a string`);
  }
  return value;
}

function widgetRuntimeConfigFromProps(props) {
  const irPackage = requiredIRPackage(props.irPackage, "irPackage");
  return {
    wasmPath: props.wasmPath,
    irPackage,
    position: requiredPosition(props.pos, "pos"),
    setupHint: optionalString(props.setupHint, "setupHint"),
  };
}

function requiredIRPackage(value, label) {
  if (value === null || typeof value !== "object" || Array.isArray(value)) {
    throw new Error(`VIR widget ${label} must be an object`);
  }
  return {
    entry: requiredString(value.entry, `${label}.entry`),
    fingerprint: requiredString(value.fingerprint, `${label}.fingerprint`),
  };
}

function requiredPosition(value, label) {
  if (value === null || typeof value !== "object") {
    throw new Error(`VIR widget ${label} must be an LSP position`);
  }
  if (
    !Number.isInteger(value.line) ||
    value.line < 0 ||
    !Number.isInteger(value.character) ||
    value.character < 0
  ) {
    throw new Error(
      `VIR widget ${label} must contain non-negative line and character`,
    );
  }
  return {
    line: value.line,
    character: value.character,
  };
}

export async function loadRuntimeService({ rpcSession, config, previous = null }) {
  const { wasmPath, irPackage, position } = config;
  if (irPackage === null || irPackage === undefined) {
    throw new Error("VIR widget irPackage must be set");
  }
  if (position === null || position === undefined) {
    throw new Error("VIR widget irPackage requires an infoview position");
  }
  const wasmModule = await loadWasmModule(rpcSession, wasmPath);
  const builtPackage = await buildIRPackage(rpcSession, irPackage, position);
  const packageBytes = decodeBase64Bytes(builtPackage.dataBase64);
  const packageDigest = await sha256Hex(packageBytes);
  // Compare the complete artifact, including interfaces and initializers.
  // Distinct descriptions can still emit identical bytes. Preserve the installed
  // component when the acquired artifacts match.
  if (
    previous?.runtime?.failure === null &&
    previous.runtime.disposed === false &&
    previous.runtime.module === wasmModule &&
    previous.packageDigest === packageDigest
  ) {
    return previous;
  }
  const runtime = await createBundledVirRuntime({
    wasmModule,
    irPackageSet: [packageBytes],
    defaultHostBindings: () => createBrowserHostBindings({
      infoviewEditorContext: EditorContext,
      infoviewPositionToTdpp: DocumentPosition.toTdpp,
      reactHostBindings: createBrowserReactHostBindings,
      infoviewUseClientNotificationEffect: useClientNotificationEffect,
      infoviewUseServerNotificationEffect: useServerNotificationEffect,
      infoviewUseEvent: useEvent,
      infoviewUseRpcSession: useRpcSession,
      infoviewInteractiveCode: InteractiveCode,
      infoviewStripTags: TaggedText_stripTags,
    }),
  });
  return { runtime, packageDigest };
}

async function loadWasmSource(rpcSession, path) {
  if (path !== undefined && path !== "") {
    if (typeof path !== "string") {
      throw new Error("VIR widget wasmPath must be a string. Omit it to use the embedded runtime.");
    }
    const bytes = await loadAssetBytes(rpcSession, path);
    return { bytes, digest: await sha256Hex(bytes) };
  }

  // The imported Lean module selects the pack. Check the reply before cache
  // lookup, even when this page has already compiled the advertised digest.
  let reply;
  try {
    reply = await rpcSession.call("Lean.Vir.Infoview.readRuntime", {});
  } catch (cause) {
    throw new Error(
      "VIR widget has no wasmPath and Lean.Vir.Infoview.readRuntime failed. " +
      "Import Vir.Infoview.Runtime and restart the Lean server, or set wasmPath.",
      { cause },
    );
  }
  const { contentId, descriptor, wasmBase64 } = reply;
  const { descriptor: manifest } = await validateEnvelope({ contentId, descriptor });
  if (manifest.kind !== "runtime") throw new Error("Expected VIR runtime bundle");
  assertResourceCompatibility(manifest.compatibility);
  const role = manifest.fileEntries.find(entry => entry.role === "wasm");
  const file = manifest.files.find(file => file.path === role.path);
  if (file.mediaType !== "application/wasm") throw new Error("Expected VIR Wasm payload");
  const bytes = decodeBase64Bytes(requiredString(wasmBase64, "wasmBase64"));
  await verifyResourceFile(bytes, file);
  return { bytes, digest: file.sha256 };
}

export async function loadWasmModule(rpcSession, path) {
  // Relative paths and file metadata cannot identify bytes across projects.
  // Read only on acquisition; ordinary proof/context updates never get here.
  const { bytes, digest } = await loadWasmSource(rpcSession, path);
  let module = wasmModuleCache.get(digest);
  if (module === undefined) {
    module = WebAssembly.compile(bytes);
    wasmModuleCache.set(digest, module);
    module.catch(() => {
      if (wasmModuleCache.get(digest) === module) {
        wasmModuleCache.delete(digest);
      }
    });
  }
  return module;
}

export async function loadAssetBytes(rpcSession, path) {
  const response = await rpcSession.call("Lean.Vir.Infoview.readAsset", {
    path,
  });
  return decodeBase64Bytes(assetDataBase64(response, path));
}

export async function buildIRPackage(rpcSession, irPackage, position) {
  const { entry, fingerprint } = requiredIRPackage(irPackage, "irPackage");
  const response = await rpcSession.call("Lean.Vir.Infoview.buildIRPackage", {
    package: { entry, fingerprint },
    pos: position,
  });
  if (response?.entry !== entry) {
    throw new Error(`VIR widget entry mismatch: expected ${entry}, got ${response?.entry}`);
  }
  if (response?.fingerprint !== fingerprint) {
    throw new Error(
      `VIR IR package fingerprint mismatch: expected ${fingerprint}, got ${response?.fingerprint}`,
    );
  }
  return { entry, fingerprint,
    dataBase64: requiredString(response?.dataBase64, "IR package dataBase64") };
}

function assetDataBase64(response, path) {
  const responsePath = requiredString(response?.path, `asset ${path} path`);
  if (responsePath !== path) {
    throw new Error(
      `VIR asset response path mismatch: expected ${path}, got ${responsePath}`,
    );
  }
  return requiredString(response?.dataBase64, `asset ${path} dataBase64`);
}

export function decodeBase64Bytes(base64) {
  const binary = globalThis.atob(base64);
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i += 1) {
    bytes[i] = binary.charCodeAt(i);
  }
  return bytes;
}
