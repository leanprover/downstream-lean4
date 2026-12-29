/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { callbackRetired, hostContext } from "../host-boundary.js";
import { retireSignal } from "../host/vir-active-host-bindings.js";
import { collectCleanupError, throwCollectedErrors } from "../runtime/cleanup.js";

// Share one React context across duplicate SDK copies in the same realm so both
// native JS React children and Lean components read the exact same boundary signal.
const SIGNAL_CONTEXT_KEY = Symbol.for("lean-vir.react.boundarySignalContext.v1");

export function getBoundarySignalContext(React) {
  if (!Object.hasOwn(globalThis, SIGNAL_CONTEXT_KEY)) {
    const context = React.createContext(null);
    context.displayName = "VirBoundarySignal";
    Object.defineProperty(globalThis, SIGNAL_CONTEXT_KEY, {
      value: context,
    });
  }
  return globalThis[SIGNAL_CONTEXT_KEY];
}

export function useBoundarySignalFor(React) {
  return React.useContext(getBoundarySignalContext(React));
}

const subscribeNoop = () => () => {};
const getClientSnapshot = () => typeof document !== "undefined";
const getServerSnapshot = () => false;

function isRuntimeRetired(lifecycle, callback) {
  return (
    lifecycle.phase !== "active" ||
    Boolean(lifecycle.signal?.aborted) ||
    (typeof callback === "function" && callbackRetired(callback))
  );
}

function abortSignalState(controller, signal) {
  const errors = [];
  collectCleanupError(errors, () => {
    if (!controller.signal.aborted) controller.abort();
  });
  collectCleanupError(errors, () => hostContext().signalResources.get(signal)?.dispose());
  throwCollectedErrors(errors, "error boundary signal abort failed");
}

// Render-phase pure allocation: never registers lifecycle disposables or
// attaches AbortSignal listeners here so SSR, StrictMode double-renders, and
// discarded concurrent renders leak nothing.
function createSignalState(lifecycle) {
  const controller = new AbortController();
  if (lifecycle.phase !== "active" || lifecycle.signal?.aborted) {
    controller.abort();
  }
  const signal = lifecycle.signal
    ? AbortSignal.any([lifecycle.signal, controller.signal])
    : controller.signal;
  // WeakMap entry only; GC'd automatically if a render is discarded.
  hostContext().signalResources.set(signal, null);
  return { controller, signal };
}

export function createErrorBoundaryHostBindings(lifecycle, React) {
  const BoundarySignalContext = getBoundarySignalContext(React);

  function Recovery({ fallback, value, retry }) {
    return fallback(value, retry);
  }

  function StaticFallback({ render }) {
    return render();
  }

  function HydrationGate({ staticFallback, children }) {
    const hydrated = React.useSyncExternalStore(
      subscribeNoop,
      getClientSnapshot,
      getServerSnapshot,
    );
    return hydrated ? children : React.createElement(StaticFallback, { render: staticFallback });
  }

  // Insertion identifies a committed generation. Layout disconnects on
  // Suspense and both layout and passive effects disconnect on Activity
  // hide or Strict Mode replay. Neither disconnect ends the generation.
  function BoundarySignalOwner({ controller, signal, release, children }) {
    const mounted = React.useRef(null);
    const connected = React.useRef(null);
    React.useInsertionEffect(() => {
      mounted.current = controller;
      return () => {
        mounted.current = null;
        // Close delivery before replacement layout effects. Abort listeners
        // can schedule updates, so let passive cleanup run them. A hidden
        // Activity has already disconnected its passive effects.
        if (signal.aborted) return;
        retireSignal(signal);
        if (connected.current !== controller) {
          queueMicrotask(() => release(controller, signal));
        }
      };
    }, [controller, signal, release]);
    React.useEffect(() => {
      connected.current = controller;
      return () => {
        connected.current = null;
        if (mounted.current !== controller) release(controller, signal);
      };
    }, [controller, signal, release]);
    return children;
  }

  class VirErrorBoundary extends React.Component {
    constructor(props) {
      super(props);
      this._unmounted = false;
      this._attached = new WeakSet();
      this._releaseSignal = (controller, signal) => {
        if (controller.signal.aborted) return;
        this._attached.delete(controller);
        lifecycle.removeDisposable(controller);
        abortSignalState(controller, signal);
      };
      this.state = {
        error: null,
        fromError: false,
        resetKey: props.resetKey,
        ...createSignalState(lifecycle),
      };
    }

    static getDerivedStateFromError(error) {
      // Box the thrown value so throwing `null` or `undefined` is still caught.
      // Mark `fromError: true` so the immediately following getDerivedStateFromProps
      // during React's CaptureUpdate unwind adopts props.resetKey instead of
      // clearing the caught error.
      return { error: { value: error }, fromError: true };
    }

    static getDerivedStateFromProps(props, state) {
      if (state.fromError) {
        return { fromError: false, resetKey: props.resetKey };
      }
      if (Object.is(props.resetKey, state.resetKey)) {
        return null;
      }
      return {
        error: null,
        fromError: false,
        resetKey: props.resetKey,
        ...createSignalState(lifecycle),
      };
    }

    _attachSignal(controller, signal) {
      if (this._attached.has(controller) || controller.signal.aborted) {
        return;
      }
      if (lifecycle.phase !== "active" || lifecycle.signal?.aborted) {
        this._releaseSignal(controller, signal);
        return;
      }
      this._attached.add(controller);
      lifecycle.addDisposable(controller, () => {
        this._releaseSignal(controller, signal);
      });
      if (lifecycle.signal) {
        // Dispose resourcesFor(signal) promptly if lifecycle.signal aborts directly.
        AbortSignal.any([lifecycle.signal]).addEventListener(
          "abort",
          () => this._releaseSignal(controller, signal),
          { once: true, signal: controller.signal },
        );
      }
    }

    componentDidMount() {
      this._unmounted = false;
      if (!this.state.error) {
        this._attachSignal(this.state.controller, this.state.signal);
      }
    }

    componentDidUpdate(_prevProps, prevState) {
      if (prevState.controller !== this.state.controller) {
        this._releaseSignal(prevState.controller, prevState.signal);
      }
      if (!this.state.error) {
        this._attachSignal(this.state.controller, this.state.signal);
      }
    }

    componentDidCatch(error, errorInfo) {
      try {
        this._releaseSignal(this.state.controller, this.state.signal);
      } catch (abortError) {
        if (isRuntimeRetired(lifecycle, this.props.fallback)) {
          throw abortError;
        }
        console.error(abortError);
      }
      const onError = this.props.onError;
      if (
        onError === undefined ||
        isRuntimeRetired(lifecycle, this.props.fallback) ||
        callbackRetired(onError)
      ) {
        return;
      }
      const componentStack = typeof errorInfo?.componentStack === "string"
        ? errorInfo.componentStack
        : "";
      try {
        onError(error, componentStack);
      } catch (reportError) {
        if (isRuntimeRetired(lifecycle, onError)) {
          throw reportError;
        }
        console.error(reportError);
      }
    }

    componentWillUnmount() {
      this._unmounted = true;
      // Do NOT abort this.state.controller here: componentWillUnmount runs on
      // <Suspense> hide and StrictMode double-invoke while the committed signal
      // must remain live. BoundarySignalOwner handles real unmount release.
    }

    render() {
      const failure = this.state.error;
      if (failure !== null) {
        // Fatal runtime retirement must propagate to an outer host boundary
        // instead of re-entering a retired Lean fallback.
        if (isRuntimeRetired(lifecycle, this.props.fallback)) {
          throw failure.value;
        }
        const retry = () => {
          if (
            this._unmounted ||
            lifecycle.phase !== "active" ||
            lifecycle.signal?.aborted
          ) {
            return;
          }
          this.setState((state) =>
            state.error === failure
              ? { error: null, fromError: false, ...createSignalState(lifecycle) }
              : null,
          );
        };
        return React.createElement(Recovery, {
          fallback: this.props.fallback,
          value: failure.value,
          retry,
        });
      }

      const content = this.props.staticFallback !== undefined
        ? React.createElement(HydrationGate, {
            staticFallback: this.props.staticFallback,
            children: this.props.children,
          })
        : this.props.children;

      return React.createElement(
        BoundarySignalContext.Provider,
        { value: this.state.signal },
        React.createElement(
          BoundarySignalOwner,
          {
            controller: this.state.controller,
            signal: this.state.signal,
            release: this._releaseSignal,
          },
          content,
        ),
      );
    }
  }

  return {
    "react.node.errorBoundary": (
      children,
      fallback,
      resetKey,
      onError,
      staticFallback,
    ) =>
      React.createElement(VirErrorBoundary, {
        children,
        fallback,
        resetKey,
        onError,
        staticFallback,
      }),
    "react.useBoundarySignal": () => React.useContext(BoundarySignalContext),
  };
}
