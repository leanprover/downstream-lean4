/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import * as React from "react";
import { resourcesFor } from "./host/vir-active-host-bindings.js";
import { createPortal } from "react-dom";
import { methodBindings, propertyGetters, propertySetters } from "./host/vir-js-value-bindings.js";
import * as ReactDOMClient from "./vir-react-dom-client.js";
import { createCommittedEffectHostBindings, useCommittedEffectFor } from "./react/vir-committed-effect.js";
import { createReactRootHostBindings } from "./react/vir-react-root.js";
import {
  createErrorBoundaryHostBindings,
  useBoundarySignalFor,
} from "./react/vir-error-boundary.js";

// A server has no layout phase. Select once so hook order stays fixed.
const useBrowserLayoutEffect = typeof document === "undefined"
  ? React.useEffect
  : React.useLayoutEffect;

const REACT_BINDINGS = Object.freeze({
  "react.node.createElement": (elementType, props, children) =>
    React.createElement(elementType, props, ...children),
  "react.portal.create": (children, container) => createPortal(children, container),
  "infoview.hover.portal": node => createPortal(node, document.body),
  "react.props.withData.make": (data) => ({ data }),
  ...propertyGetters("react.props.withData", { get: "data", children: "children" }),
  "react.node.fragment": (props, children) =>
    React.createElement(React.Fragment, props, ...children),
  ...propertyGetters("react.syntheticEvent", {
    nativeEvent: "nativeEvent", target: "target", currentTarget: "currentTarget",
    defaultPrevented: "defaultPrevented",
  }),
  ...methodBindings("react.syntheticEvent", { preventDefault: 0, stopPropagation: 0 }),
  "react.syntheticEvent.key": (event) => {
    const key = event.key;
    return typeof key === "string" ? key : undefined;
  },
  "react.elementType.fromComponent": (value) => {
    if (typeof value === "function") return value;
    if (value === null || typeof value !== "object") return null;
    const tag = value.$$typeof;
    return tag === Symbol.for("react.memo") ||
      tag === Symbol.for("react.forward_ref") ||
      tag === Symbol.for("react.lazy")
      ? value
      : null;
  },
  "react.useState": (initial) => React.useState(initial),
  "react.useReducer": (reducer, initial) =>
    React.useReducer(reducer, initial),
  "react.useReducerWithInit": (reducer, initial, initialize) =>
    React.useReducer(reducer, initial, initialize),
  "react.useRef": (initial) => React.useRef(initial),
  "react.useId": () => React.useId(),
  "react.useMemo": (calculate, deps) => React.useMemo(calculate, deps),
  "react.useCallback": (callback, deps) => React.useCallback(callback, deps),
  "react.useContext": (context) => React.useContext(context),
  "react.useBrowserLayoutEffect": (setup, deps) => useBrowserLayoutEffect(setup, deps),
  "react.useEffect": (setup, deps) => React.useEffect(setup, deps),
  ...propertyGetters("react.ref", { get: "current" }),
  ...propertySetters("react.ref", { set: "current" }),
  "react.ref.resetOnDispose": (ref, signal, value) => {
    resourcesFor(signal).defer(() => { ref.current = value; });
  },
});

export function useBoundarySignal() {
  return useBoundarySignalFor(React);
}

export function useCommittedEffect(setup, deps, parent = null) {
  useCommittedEffectFor(React, setup, deps, parent);
}

export function createBrowserReactHostBindings(lifecycle) {
  return {
    ...createReactRootHostBindings(lifecycle, ReactDOMClient.createRoot, ReactDOMClient.hydrateRoot),
    ...createCommittedEffectHostBindings(lifecycle, React),
    ...createErrorBoundaryHostBindings(lifecycle, React),
    ...REACT_BINDINGS,
  };
}
