/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { resolve } from "node:path";
import test from "node:test";
import { buildGeneratedOperations } from "../../scripts/bindings/binding-modalities.mjs";
import { hostCalls, optionalWrapper, planHostCalls } from "../../scripts/bindings/optional-parameters.mjs";
import { renderForward } from "../../scripts/bindings/provider-forwards.mjs";
import { loadGeneratedOperations } from "../../scripts/bindings/typescript-to-lean.mjs";
import { renderStringEnums } from "../../scripts/bindings/unions.mjs";
import { repositoryRoot } from "../../scripts/repository-paths.mjs";

const browser = loadGeneratedOperations(resolve(repositoryRoot, "Vir/Browser.bindings.json"));
const argument = (name, type, representation, optional) => ({
  name, type, modalities: { representation, passing: representation === "immediate" ? "value" : "borrowed" },
  ...(optional === undefined ? {} : { optional }),
});
const operation = (args, extra = {}) => ({
  id: "test.pen.draw", host: { target: "test.pen.draw" }, lean: { name: "draw" }, typescript: {},
  arguments: args, ...extra,
});
const plan = (input) => planHostCalls([input])[0];
function wrapperFor(args) {
  const planned = plan(operation(args));
  return optionalWrapper(planned, planned.arguments);
}
const shape = argument("shape", "Js.String", "js-resource");
const label = argument("label", "Js.String", "js-resource", {});
const width = argument("width", "Float", "immediate", {});

test("each argument count has its own host call", () => {
  const calls = plan(operation([shape, label, width])).calls;
  assert.deepEqual(calls.map((call) => call.target),
    ["test.pen.draw", "test.pen.drawWithLabel", "test.pen.drawWithWidth"]);
  assert.deepEqual(calls.map((call) => call.arguments.map(({ type }) => type)), [
    ["Js.String"], ["Js.String", "Js.String"],
    ["Js.String", "Lean.Vir.Js.UndefinedOr Js.String", "Float"],
  ]);
  const plain = operation([shape]);
  assert.deepEqual(hostCalls(plan(plain)), [{ target: "test.pen.draw", arguments: [shape] }]);
});

test("explicit host targets keep a published name for its exact call", () => {
  const hostTargets = ["test.pen.drawWithoutLabel", "test.pen.draw"];
  const calls = plan(operation([shape, label], { hostTargets })).calls;
  assert.deepEqual(calls.map((call) => [call.target, call.rawName, call.arguments.length]),
    [["test.pen.drawWithoutLabel", "drawWithoutLabelRaw", 1], ["test.pen.draw", "drawRaw", 2]]);
  for (const targets of [["test.pen.draw"], ["test.pen.draw", "test.pen.draw"], ["test.pen.a", "test.pen.b"]]) {
    assert.throws(() => plan(operation([shape, label], { hostTargets: targets })), /distinct host target/u);
  }
  assert.throws(() => plan(operation([shape, label], { hostTargets: ["test.pen.draw", "test.ink.draw"] })),
    /outside test\.pen/u);
});

test("a host target must give the raw declaration one identifier", () => {
  for (const leaf of ["", "sub.draw", "go-bad", "sub.go-bad", "1draw"]) {
    const hostTargets = ["test.pen.draw", `test.pen.${leaf}`];
    assert.throws(() => plan(operation([shape, label], { hostTargets })), /not a supported Lean identifier/u);
  }
});

test("arguments that cannot be left out are rejected", () => {
  assert.throws(() => plan(operation([width, shape])), /required argument after an optional one/u);
  assert.throws(() => plan(operation([width, label])), /cannot leave out width before a later argument/u);
});

test("an optional enum gets its choices, unless one reads as an Option", () => {
  const rule = argument("rule", "Js.String", "js-resource", { enum: "Rule" });
  const args = [shape, rule];
  assert.equal(wrapperFor(args).binders[1].type, "Rule.Arg := _root_.Option.none");
  const literals = (...names) => [{ name: "Rule", literals: names.map((name) => ({ value: name, lean: name })) }];
  const used = new Set(["Rule"]);
  assert.match(renderStringEnums(literals("odd", "even"), used).join("\n"),
    /abbrev «Rule»\.Arg\.«odd» : «Rule»\.Arg := _root_\.Option\.some \.«odd»/u);
  assert.doesNotMatch(renderStringEnums(literals("odd", "even")).join("\n"), /Arg/u);
  assert.throws(() => renderStringEnums(literals("odd", "none"), used), /\.none is ambiguous/u);
});

test("calls that share a host target are rejected, whoever provides them", () => {
  const timeout = operation([shape, label], { id: "test.timeout", hostTargets: ["test.pen.draw", "test.pen.repeat"] });
  const repeat = operation([shape], { id: "test.repeat", host: { target: "test.pen.repeat" } });
  assert.throws(() => planHostCalls([timeout, repeat]),
    /test\.pen\.repeat is used by both test\.timeout and test\.repeat/u);
});

test("parameters that share a name are rejected", () => {
  assert.throws(() => planHostCalls([operation([shape, shape])]), /two parameters named shape/u);
  const receiver = { kind: "argument", argument: { ...shape, name: "«shape»" } };
  assert.throws(() => planHostCalls([operation([shape], { receiver })]), /two parameters named shape/u);
});

test("a parameter called none cannot replace the default", () => {
  const args = [argument("none", "Js.String", "js-resource"), label];
  const wrapper = wrapperFor(args);
  assert.equal(wrapper.binders[1].type, "Option Js.String := _root_.Option.none");
  assert.match(wrapper.body, /if let \.some label := label/u);
});

test("planning leaves the source untouched and shares immutable raw calls", () => {
  const input = operation([shape, label, width], {
    hostTargets: ["test.pen.draw", "test.pen.label", "test.pen.width"],
    typescript: { signaturePolicy: { omittedOptionalParameters: ["color"] } },
  });
  const original = structuredClone(input);
  const planned = plan(input);
  assert.deepEqual(input, original);
  assert.equal(planned.hostTargets, undefined);
  assert.deepEqual(planned.arguments.map(({ publicType }) => publicType), [undefined, "Option Js.String", "Option Float"]);
  const calls = hostCalls(planned);
  assert.equal(calls, planned.calls);
  assert.deepEqual(calls.map((call) => call.omittedOptionalParameters),
    [["color", "label", "width"], ["color", "width"], ["color"]]);
  assert.throws(() => calls.reverse(), TypeError);
  assert.throws(() => { calls[0].target = "other"; }, TypeError);
  assert.throws(() => calls[0].omittedOptionalParameters.pop(), TypeError);
  assert.throws(() => calls[0].arguments.pop(), TypeError);
  assert.throws(() => { calls[0].arguments[0].type = "Float"; }, TypeError);
  assert.throws(() => { calls[0].arguments[0].modalities.passing = "value"; }, TypeError);
});

test("the primary provider can be the shortest or the longest call", async () => {
  const { operations } = await browser;
  const go = operations.find((operation) => operation.host.target === "browser.history.go");
  const encode = operations.find((operation) => operation.host.target === "browser.htmlCanvasElement.toDataURL");
  assert.equal(renderForward(go), "(receiver, delta) => receiver.go(delta)");
  assert.equal(renderForward(encode), "(receiver) => receiver.toDataURL()");
});

test("a method exception must preserve the raw string of an optional enum", async () => {
  const { config, generation, descriptorsByRoot } = await browser;
  const changed = structuredClone(generation);
  const policy = changed.methodPolicies["CanvasRenderingContext2D.fill"];
  const { semantics, reason, ...signature } = policy;
  changed.methodPolicies["CanvasRenderingContext2D.fill"] = signature;
  changed.exceptions["browser.canvas2d.fill"] = {
    semantics, reason,
    arguments: { fillRule: { type: { lean: "Lean.Vir.Js.Any", representation: "js-resource" } } },
  };
  assert.throws(() => buildGeneratedOperations(config, changed, descriptorsByRoot),
    /fillRule needs a string enum and the type Js\.String/u);
});

test("a browser configuration cannot make a call that JavaScript would misread", async () => {
  const { config, generation, descriptorsByRoot } = await browser;
  const build = (id, change) => {
    const changed = structuredClone(generation);
    change(changed.protocolOperations.find((protocol) => protocol.id === id));
    return () => buildGeneratedOperations(config, changed, descriptorsByRoot);
  };
  assert.throws(build("browser.canvas2d.fillPath", (protocol) => {
    protocol.arguments.at(-1).type.representation = "immediate";
  }), /fillRule needs a string enum and the type Js\.String/u);
  assert.throws(build("browser.messageEvent.getData", (protocol) => { protocol.arguments[0].optional = true; }),
    /cannot have an optional receiver/u);
  assert.throws(build("browser.timer.setTimeout", (protocol) => {
    protocol.hostTargets = ["browser.timer.setTimeout", "browser.timer.setInterval"];
  }), /names host targets without optional parameters/u);
  // `setTimeout` has a hand-written provider, so only the whole-library check sees it.
  assert.throws(build("browser.timer.setTimeout", (protocol) => {
    protocol.arguments.at(-1).optional = true;
    protocol.hostTargets = ["browser.timer.setTimeout", "browser.timer.setInterval"];
  }), /browser\.timer\.setInterval is used by both/u);
});

test("a renamed optional parameter reports its TypeScript name", async () => {
  const { operations } = await browser;
  const scroll = operations.find((operation) => operation.typescript?.member === "Element.scrollIntoView");
  assert.deepEqual(scroll.calls.map(({ target, omittedOptionalParameters }) => [target, omittedOptionalParameters]), [
    ["browser.element.scrollIntoViewWithoutOptions", ["arg"]], ["browser.element.scrollIntoView", []],
  ]);
});
