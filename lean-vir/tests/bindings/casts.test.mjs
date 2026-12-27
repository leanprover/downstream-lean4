/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import test from "node:test";
import { loadBindingConfig } from "../../scripts/bindings/binding-config.mjs";
import { castProtocols } from "../../scripts/bindings/casts.mjs";
import { renderForward } from "../../scripts/bindings/provider-forwards.mjs";
import { loadGeneratedOperations } from "../../scripts/bindings/typescript-to-lean.mjs";

const browserPath = new URL("../../Vir/Browser.bindings.json", import.meta.url).pathname;

function demo(brands, targets = ["demo.svgSvgElement.*", "demo.svgElement.*"]) {
  return {
    config: { roots: [{ id: "svg", targets, upstream: { roots: ["SVGSVGElement", "SVGElement"] } }] },
    generation: {
      namespace: "Demo",
      resources: {},
      abiProfile: { effect: { id: "dom", lean: "DomM" } },
      views: { brands },
    },
  };
}

test("each brand becomes a private VIR-owned cast named after its group's target pattern", () => {
  const { config, generation } = demo({ SVGSVGElement: { getter: "viewBox" } });
  const [cast] = castProtocols(config, generation);
  assert.equal(cast.target, "demo.svgSvgElement.hasBrand");
  assert.equal(cast.group, "svg");
  assert.equal(cast.lean, "Demo.SVGSVGElement.hasBrand");
  assert.equal(cast.visibility, "private");
  assert.deepEqual(cast.upstreamRelation, { kind: "vir-owned" });
  assert.deepEqual(cast.result.type, { lean: "Bool", representation: "immediate" });
  assert.deepEqual(cast.access.brands, [{ owner: "SVGSVGElement", getter: "viewBox" }]);
  assert.deepEqual(cast.cast, { view: "SVGSVGElement", expected: "SVGSVGElement" });
});

test("a cast needs exactly one group and one target pattern for its view", () => {
  const missing = demo({ Path2D: { getter: "width" } });
  assert.throws(() => castProtocols(missing.config, missing.generation),
    /brand Path2D must belong to exactly one API group, found 0/u);
  const unnamed = demo({ SVGElement: { getter: "ownerSVGElement" } }, ["demo.svg.*"]);
  assert.throws(() => castProtocols(unnamed.config, unnamed.generation),
    /brand SVGElement needs exactly one target pattern named after it in group svg/u);
});

test("the shipped casts generate brand providers and Js.Cast instances", async () => {
  const config = await loadBindingConfig(browserPath);
  const { operations } = await loadGeneratedOperations(browserPath);
  const casts = operations.filter((operation) => operation.cast !== undefined);
  assert.equal(casts.length, Object.keys(config.generation.views.brands).length);
  const style = casts.find((operation) => operation.cast.view === "ElementCSSInlineStyle");
  assert.equal(renderForward(style),
    'value => hasNativeGetterBrand(value, "HTMLElement", "style") || ' +
    'hasNativeGetterBrand(value, "SVGElement", "style") || ' +
    'hasNativeGetterBrand(value, "MathMLElement", "style")');
  for (const operation of casts) {
    assert.equal(operation.lean.visibility, "private", operation.id);
    assert.equal(operation.semantics.relation, "vir-owned", operation.id);
    assert.match(operation.host.target, /^browser\.[A-Za-z]+\.hasBrand$/u, operation.id);
    assert.equal(operation.result.lean, "Bool", operation.id);
  }
});
