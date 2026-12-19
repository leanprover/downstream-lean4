/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import test from "node:test";
import React from "react";
import { loadBindingConfig } from "../../scripts/bindings/binding-config.mjs";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";

const config = await loadBindingConfig(new URL("../../Vir/React.bindings.json", import.meta.url).pathname);
const bindings = createBrowserReactHostBindings({});
const target = "react.elementType.fromComponent";

test("component narrowing is generated as an optional exact ElementType view", () => {
  const operation = config.generation.protocolOperations.find(op => op.target === target);
  assert.equal(operation.lean, "Lean.Vir.React.ElementType.fromComponentNullable");
  assert.equal(operation.arguments.length, 1);
  assert.equal(operation.arguments[0].type.lean, "Lean.Vir.Js.Any");
  assert.equal(operation.result.type.lean,
    "Lean.Vir.Js.Nullable (Lean.Vir.React.ElementType)");
});

test("component narrowing preserves function and supported React wrapper identity", () => {
  function FunctionComponent() { return null; }
  const memo = React.memo(FunctionComponent);
  const forwardRef = React.forwardRef(() => null);
  const lazy = React.lazy(() => Promise.resolve({ default: FunctionComponent }));

  for (const component of [FunctionComponent, memo, forwardRef, lazy]) {
    assert.equal(bindings[target](component), component);
  }
});

test("component narrowing rejects tags, elements, local symbols and other values", () => {
  function FunctionComponent() { return null; }
  const element = React.createElement(FunctionComponent);
  const localMemoTag = { $$typeof: Symbol("react.memo") };

  for (const value of ["div", element, localMemoTag, {}, null, undefined, true, 1,
    Symbol.for("react.element")]) {
    assert.equal(bindings[target](value), null);
  }
});
