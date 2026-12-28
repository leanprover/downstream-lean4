/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import { buildGeneratedOperations, receiverBinderName } from "../../scripts/bindings/binding-modalities.mjs";
import { forwardIneligibility, renderForward } from "../../scripts/bindings/provider-forwards.mjs";
import { generateDescriptorFile } from "../../scripts/bindings/typescript-descriptors.mjs";
import {
  leanType,
  renderLeanBindings,
} from "../../scripts/bindings/typescript-to-lean.mjs";

const stringShape = { kind: "primitive", name: "string" };
const nullableStringShape = { kind: "option", absence: "null", element: stringShape };
const generation = {
  output: "Vir/Demo/Generated.lean",
  imports: ["Vir.Demo.Types"],
  namespace: "Lean.Vir.Demo",
  abiProfile: {
    id: "demo-faithful-v1",
    effect: { id: "dom", lean: "DomM" },
    types: {
      string: { lean: "Lean.Vir.Js.String", representation: "view" },
      void: { lean: "Unit", representation: "immediate" },
    },
    resource: {
      constructor: "Lean.Vir.Js",
      nullableConstructor: "Lean.Vir.Js.Nullable",
      argument: { passing: "borrowed", retention: "call" },
      result: { ownership: "owned" },
    },
    receiver: {
      default: { passing: "borrowed", retention: "call" },
      globalTypes: {},
    },
  },
  resources: { Widget: "Widget" },
  members: ["Widget.getAttribute", "Widget.label"],
  methodPolicies: {},
  exceptions: {},
};
const config = {
  id: "demo",
  generation,
  roots: [{
    id: "widget",
    upstream: { kind: "typescript" },
    mappings: [{
      typescript: "Widget.label",
      accessors: {
        get: {
          target: "demo.widget.getLabel",
          lean: "Lean.Vir.Demo.Widget.getLabel",
        },
        set: {
          target: "demo.widget.setLabel",
          lean: "Lean.Vir.Demo.Widget.setLabel",
        },
      },
    }, {
      typescript: "Widget.getAttribute",
      targets: ["demo.widget.getAttribute"],
      lean: ["Lean.Vir.Demo.Widget.getAttribute"],
    }],
  }],
};
const descriptor = {
  symbols: [{
    id: "Widget.label",
    kind: "property",
    source: { path: "demo.d.ts", startLine: 4 },
    accessors: { get: stringShape, set: nullableStringShape },
  }, {
    id: "Widget.getAttribute",
    kind: "method",
    source: { path: "demo.d.ts", startLine: 7 },
    display: "getAttribute(name: string): string | null;",
    hover: "Returns the named attribute.",
    shape: {
      kind: "function",
      effect: "pure",
      args: [{ name: "name", type: stringShape }],
      result: nullableStringShape,
    },
  }],
};
const descriptors = new Map([["widget", descriptor]]);

test("selected constants generate pure Float definitions from readonly numeric TypeScript literals", async () => {
  const directory = await mkdtemp(join(tmpdir(), "lean-vir-ts-constants-"));
  try {
    const declarations = join(directory, "constants.d.ts");
    await writeFile(declarations, `
export interface Base {
  readonly FLOAT_MAT2x3: 0x8B65;
  mutable: 2;
  get computed(): 3;
}
export interface Child extends Base {
  readonly TIMEOUT_IGNORED: -1;
  readonly fraction: 1.25;
  readonly do: 2;
  readonly text: "ignored";
  readonly dynamic: number;
  readonly optional?: 42;
}
`);
    const literalConfig = {
      id: "constants",
      roots: [{ id: "child", upstream: { kind: "typescript", roots: ["Child"] } }],
    };
    const literalGeneration = { ...generation, members: [], numericConstantInterfaces: ["Child"] };
    const literalDescriptor = await generateDescriptorFile({
      files: [declarations], anchors: null, anchorsData: { version: 1, anchors: [] },
      symbols: new Set(["Child"]), symbolFiles: [], sourceUrl: null,
      dependencyDepth: 0, dependencyPolicy: null, dependencyPolicyData: null,
    });
    const output = renderLeanBindings(literalConfig, literalGeneration,
      new Map([["child", literalDescriptor]]));
    assert.match(output, /namespace Child/u);
    assert.match(output, /TypeScript `Base\.FLOAT_MAT2x3`/u);
    assert.match(output, /def FLOAT_MAT2x3 : Float := 35685/u);
    assert.match(output, /def TIMEOUT_IGNORED : Float := -1/u);
    assert.match(output, /def fraction : Float := 1\.25/u);
    assert.match(output, /def «do» : Float := 2/u);
    assert.doesNotMatch(output, /vir_js|def (?:mutable|computed|text|dynamic|optional)/u);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("method visibility defaults public and privately renders only the selected declaration", () => {
  const initial = buildGeneratedOperations(config, generation, descriptors)
    .find((operation) => operation.id === "demo.widget.getAttribute");
  assert.equal(initial.lean.visibility, "public");
  const changed = structuredClone(generation);
  changed.methodPolicies["Widget.getAttribute"] = { visibility: "private" };
  const operation = buildGeneratedOperations(config, changed, descriptors)
    .find((operation) => operation.id === "demo.widget.getAttribute");
  assert.deepEqual({ ...operation, lean: initial.lean }, initial,
    "visibility must not change the boundary or its TypeScript provenance");
  assert.equal(operation.lean.visibility, "private");
  const output = renderLeanBindings(config, changed, descriptors);
  assert.match(output, /\nprivate opaque getAttribute\n/u);
  assert.match(output, /\nopaque getLabel\n/u);
  assert.equal((output.match(/private opaque/gu) ?? []).length, 1);
  changed.methodPolicies["Widget.getAttribute"].visibility = "protected";
  assert.throws(() => renderLeanBindings(config, changed, descriptors),
    /visibility must be public or private/u);

  changed.methodPolicies = { "Widget.label": { visibility: "private" } };
  assert.throws(() => renderLeanBindings(config, changed, descriptors),
    /property visibility is not supported by method policies/u);
});

test("protocol visibility defaults public, preserves its boundary, and rejects invalid values", () => {
  const changed = structuredClone(generation);
  changed.protocolOperations = [{
    id: "demo.render", group: "widget", target: "demo.render",
    lean: "Lean.Vir.Demo.Widget.render", marker: "vir_js",
    reason: "A minimal VIR-owned operation.", upstreamRelation: { kind: "vir-owned" },
    effect: { id: "dom", lean: "DomM" }, arguments: [],
    result: { type: { lean: "Unit", representation: "immediate" } },
  }];
  const initial = buildGeneratedOperations(config, changed, descriptors).at(-1);
  assert.equal(initial.lean.visibility, "public");
  changed.protocolOperations[0].visibility = "private";
  const operation = buildGeneratedOperations(config, changed, descriptors).at(-1);
  assert.deepEqual({ ...operation, lean: initial.lean }, initial);
  assert.equal(operation.lean.visibility, "private");
  assert.match(renderLeanBindings(config, changed, descriptors),
    /\nprivate opaque render : DomM Unit/u);
  changed.protocolOperations[0].visibility = false;
  assert.throws(() => renderLeanBindings(config, changed, descriptors),
    /visibility must be public or private/u);
});

test("protocol access declarations generate exact providers and fail closed", () => {
  const changed = structuredClone(generation);
  const protocol = {
    id: "demo.widget.attribute", group: "widget", target: "demo.widget.attribute",
    lean: "Lean.Vir.Demo.Widget.attribute", marker: "vir_js",
    reason: "Reads one attribute through the native method.",
    upstreamRelation: { kind: "upstream-adapter", member: "Widget.getAttribute", semantics: "preserving" },
    access: { kind: "method", member: "getAttribute", leadingArguments: ["data-x"] },
    effect: { id: "dom", lean: "DomM" },
    arguments: [{ name: "widget", type: { lean: "Lean.Vir.Js Widget", representation: "js-resource" } }],
    result: { type: { lean: "Lean.Vir.Js.Nullable Lean.Vir.Js.String", representation: "js-resource" } },
  };
  changed.protocolOperations = [protocol];
  const build = () => buildGeneratedOperations(config, changed, descriptors).at(-1);
  const operation = build();
  assert.deepEqual(operation.access, protocol.access);
  assert.equal(forwardIneligibility(operation), null);
  assert.equal(renderForward(operation), '(widget) => widget.getAttribute("data-x")');

  protocol.access = { kind: "method", member: "setAttribute" };
  assert.throws(build, /names setAttribute, not upstream member Widget.getAttribute/u);
  protocol.access = { kind: "method", member: "getAttribute" };
  protocol.activeEffect = "register";
  assert.throws(build, /access cannot have an active effect/u);
  delete protocol.activeEffect;
  Object.assign(protocol.arguments[0], { passing: "owned", retention: "until-release" });
  assert.throws(build, /cannot forward widget with retention until-release/u);
  delete protocol.arguments[0].passing;
  delete protocol.arguments[0].retention;
  protocol.upstreamRelation = { kind: "upstream-adapter", member: "Widget.getAttribute", semantics: "changing" };
  assert.throws(build, /requires a preserving upstream adapter/u);

  protocol.upstreamRelation = { kind: "vir-owned" };
  protocol.access = { kind: "get", member: "label" };
  assert.equal(renderForward(build()), "widget => widget.label");
  protocol.access = { kind: "global", name: "widget" };
  assert.throws(build, /global read takes no arguments/u);
  protocol.arguments = [];
  assert.equal(renderForward(build()), '() => requireGlobal("demo.widget.attribute", "widget")');
  delete protocol.access;
  assert.equal(forwardIneligibility(build()), "protocol without a declared access");
});

test("generation requires complete descriptors and rejects stale exceptions", () => {
  assert.throws(
    () => buildGeneratedOperations(config, generation, new Map()),
    /generated member Widget\.getAttribute has no TypeScript descriptor/u,
  );
  const stale = {
    ...generation,
    exceptions: { stale: { reason: "No corresponding operation.", result: { ownership: "owned" } } },
  };
  assert.throws(
    () => buildGeneratedOperations(config, stale, descriptors),
    /generation exception stale matches no generated operation/u,
  );
});

test("TypeScript property shapes and an ABI profile determine Lean declarations", () => {
  const output = renderLeanBindings(config, generation, descriptors);

  assert.match(output, /opaque getLabel\n    \(widget : @& Lean\.Vir\.Js Widget\) :\n    DomM \(Lean\.Vir\.Js\.String\)/u);
  assert.match(output, /opaque setLabel\n    \(widget : @& Lean\.Vir\.Js Widget\)\n    \(label : @& Lean\.Vir\.Js\.Nullable Lean\.Vir\.Js\.String\) :\n    DomM Unit/u);
  assert.match(output, /@\[vir_js "demo\.widget\.getLabel"\]/u);
  assert.match(output, /ABI profile `demo-faithful-v1` \(bridge-handle retention\): widget js-resource\/borrowed\/call/u);
  assert.doesNotMatch(output, /\(label : @& String\)/u);
});

test("the immediate profile emits Bool and Float values alongside borrowed strings and handles", () => {
  const changed = structuredClone(generation);
  changed.abiProfile.types.boolean = { lean: "Bool", representation: "immediate" };
  changed.abiProfile.types.number = { lean: "Float", representation: "immediate" };
  const number = { kind: "primitive", name: "number" };
  const boolean = { kind: "primitive", name: "boolean" };
  const scalarDescriptor = structuredClone(descriptor);
  scalarDescriptor.symbols[0].accessors = { get: boolean, set: boolean };
  const method = scalarDescriptor.symbols[1].shape;
  method.args.push({ name: "scale", type: number }, { name: "enabled", type: boolean });
  method.result = number;
  const scalarDescriptors = new Map([["widget", scalarDescriptor]]);
  const output = renderLeanBindings(config, changed, scalarDescriptors);
  assert.match(output, /opaque getLabel\n    \(widget : @& Lean\.Vir\.Js Widget\) :\n    DomM \(Bool\)/u);
  assert.match(output, /\(label : Bool\) :\n    DomM Unit/u);
  assert.match(output, /\(name : @& Lean\.Vir\.Js\.String\)\n    \(scale : Float\)\n    \(enabled : Bool\) :\n    DomM \(Float\)/u);
  assert.doesNotMatch(output, /Lean\.Vir\.Js (?:Float|Bool)|@& (?:Float|Bool)/u);
  changed.abiProfile.types.string.representation = "immediate";
  assert.throws(() => renderLeanBindings(config, changed, scalarDescriptors),
    /type string cannot use immediate Lean\.Vir\.Js\.String/u);
});

test("immediate scalar mappings require TypeScript aliases to the matching primitives", async () => {
  const directory = await mkdtemp(join(tmpdir(), "lean-vir-ts-scalar-aliases-"));
  try {
    const declarations = join(directory, "scalar-aliases.d.ts");
    await writeFile(declarations, `
type GLboolean = boolean;
type GLfloat = number;
type WrongKind = string;
interface DOMRect { width: number; }
interface Widget { getAttribute(enabled: GLboolean, value: GLfloat): GLfloat; }
`);
    const upstream = await generateDescriptorFile({
      files: [declarations],
      symbols: new Set(["Widget", "WrongKind", "DOMRect"]), symbolFiles: [],
      anchors: null, anchorsData: { version: 1, anchors: [] }, sourceUrl: null,
      dependencyDepth: 1, dependencyPolicy: null, dependencyPolicyData: null,
    });
    const policy = {
      ...generation,
      members: ["Widget.getAttribute"],
      resources: {
        Widget: "Widget",
        GLboolean: { lean: "Bool", representation: "immediate", semantics: "preserving", reason: "Native boolean." },
        GLfloat: { lean: "Float", representation: "immediate", semantics: "preserving", reason: "Native number." },
        DOMRect: { lean: "Float", representation: "immediate", semantics: "preserving", reason: "Deliberately incorrect mapping." },
      },
    };
    const render = (descriptor) => renderLeanBindings(config, policy, new Map([["widget", descriptor]]));
    assert.match(render(upstream), /\(enabled : Bool\)\s+\(value : Float\) :\s+DomM \(Float\)/u);

    const wrongAlias = structuredClone(upstream);
    wrongAlias.symbols.find((symbol) => symbol.id === "GLboolean").shape =
      wrongAlias.symbols.find((symbol) => symbol.id === "WrongKind").shape;
    assert.throws(() => render(wrongAlias), /immediate Bool mapping for GLboolean requires an upstream TypeScript type alias for boolean/u);

    const objectResult = structuredClone(upstream);
    objectResult.symbols.find((symbol) => symbol.id === "Widget.getAttribute").shape.result =
      { kind: "ref", id: "DOMRect" };
    assert.throws(() => render(objectResult), /immediate Float mapping for DOMRect requires an upstream TypeScript type alias for number/u);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("type-only scalar specializations use value modalities", () => {
  const changed = structuredClone(generation);
  const float = { lean: "Float", representation: "immediate" };
  changed.exceptions["demo.widget.getAttribute"] = {
    reason: "Replaces the fixture's types to test scalar policy.",
    arguments: { name: { type: float } },
    result: { type: float },
  };
  const operation = buildGeneratedOperations(config, changed, descriptors)
    .find((entry) => entry.id === "demo.widget.getAttribute");
  assert.deepEqual(operation.arguments[0].modalities, {
    representation: "immediate", passing: "value", retention: "call",
  });
  assert.deepEqual(operation.result.modalities, {
    representation: "immediate", ownership: "value",
  });
  changed.exceptions["demo.widget.getAttribute"].arguments.name.passing = "borrowed";
  assert.throws(() => buildGeneratedOperations(config, changed, descriptors),
    /is immediate and cannot override resource passing/u);
});

test("undefined and nullish options fail closed instead of using Js.Nullable", () => {
  assert.equal(
    leanType(nullableStringShape, generation).lean,
    "Lean.Vir.Js.Nullable Lean.Vir.Js.String",
  );
  for (const absence of ["undefined", "nullish"]) {
    assert.throws(
      () => leanType({ kind: "option", absence, element: stringShape }, generation),
      new RegExp(`uses TypeScript ${absence} absence without a matching native resource constructor`, "u"),
    );
  }
  assert.throws(
    () => leanType({ kind: "option", element: stringShape }, generation),
    /option is missing TypeScript absence provenance/u,
  );
});

test("nullable numbers and booleans keep the JavaScript value", () => {
  const profile = structuredClone(generation);
  profile.abiProfile.resource.undefinedOrConstructor = "Lean.Vir.Js.UndefinedOr";
  Object.assign(profile.abiProfile.types, {
    number: { lean: "Float", representation: "immediate" },
    boolean: { lean: "Bool", representation: "immediate" },
  });
  const option = (absence, name) => ({ kind: "option", absence, element: { kind: "primitive", name } });
  const number = leanType(option("null", "number"), profile);
  assert.equal(number.lean, "Lean.Vir.Js.Nullable (Lean.Vir.Js Float)");
  assert.equal(number.representation, "js-resource");
  assert.equal(leanType(option("null", "boolean"), profile).lean, "Lean.Vir.Js.Nullable (Lean.Vir.Js Bool)");
  assert.equal(leanType(option("undefined", "number"), profile).lean, "Lean.Vir.Js.UndefinedOr (Lean.Vir.Js Float)");
  assert.equal(leanType(option("undefined", "boolean"), profile).lean, "Lean.Vir.Js.UndefinedOr (Lean.Vir.Js Bool)");
  assert.equal(leanType({ kind: "primitive", name: "number" }, profile).lean, "Float");
  assert.equal(leanType({ kind: "primitive", name: "boolean" }, profile).lean, "Bool");
  assert.throws(() => leanType(option("null", "void"), profile),
    /nullable values require a JavaScript resource, number or boolean/u);
});

test("optional properties fail closed before accessor generation", () => {
  const optionalDescriptors = structuredClone(descriptors);
  optionalDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.label").optional = true;

  assert.throws(
    () => buildGeneratedOperations(config, generation, optionalDescriptors),
    /Widget\.label is optional; optional property generation is not supported yet/u,
  );
});

test("optional methods fail closed before ordinary method generation", () => {
  const optionalDescriptors = structuredClone(descriptors);
  optionalDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute").optional = true;
  assert.throws(
    () => buildGeneratedOperations(config, generation, optionalDescriptors),
    /Widget\.getAttribute is optional; optional method generation is not supported yet/u,
  );
});

test("generated binding operations record derived modalities and their provenance", () => {
  const operations = buildGeneratedOperations(config, generation, descriptors);
  const getter = operations.find((operation) => operation.id === "demo.widget.getLabel");
  const setter = operations.find((operation) => operation.id === "demo.widget.setLabel");

  assert.deepEqual(getter.receiver.argument.modalities, {
    representation: "js-resource",
    passing: "borrowed",
    retention: "call",
  });
  assert.deepEqual(getter.result.modalities, {
    representation: "js-resource",
    ownership: "owned",
  });
  assert.deepEqual(setter.arguments[0].modalities, {
    representation: "js-resource",
    passing: "borrowed",
    retention: "call",
  });
  assert.equal(
    setter.arguments[0].provenance.retention.source,
    "generation.abiProfile.resource.argument.retention",
  );
  assert.deepEqual(setter.result.modalities, {
    representation: "immediate",
    ownership: "value",
  });
  assert.deepEqual(getter.semantics, {
    relation: "preserving",
    evidence: "typescript-derived",
    detail: "The generated operation is derived from the TypeScript declaration and ABI profile without an operation exception.",
  });
  const widened = structuredClone(generation);
  widened.resources.Widget = {
    lean: "Event",
    semantics: "changing",
    reason: "The demo deliberately accepts a wider event marker.",
  };
  const widenedGetter = buildGeneratedOperations(config, widened, descriptors).find(
    (operation) => operation.id === "demo.widget.getLabel",
  );
  assert.deepEqual(widenedGetter.semantics, {
    relation: "changing",
    evidence: "abi-policy",
    detail: widened.resources.Widget.reason,
  });
});

test("reviewed protocols generate polymorphic declarations with explicit callback retention", () => {
  const protocolGeneration = structuredClone(generation);
  protocolGeneration.members = [];
  protocolGeneration.methodPolicies = {};
  protocolGeneration.protocolOperations = [{
    id: "demo.widget.subscribe",
    group: "widget",
    target: "demo.widget.subscribe",
    lean: "Lean.Vir.Demo.Widget.subscribe",
    marker: "vir_js",
    reason: "The host retains the callback until the subscription is released.",
    upstreamRelation: { kind: "upstream-adapter", member: "Widget.getAttribute" },
    typeParameters: ["α"],
    proofParameters: ["Lean.Vir.Demo.Widget.Shape α"],
    effect: { id: "dom", lean: "DomM" },
    arguments: [{
      name: "widget",
      role: "receiver",
      type: {
        lean: "Lean.Vir.Js Widget",
        representation: "js-resource",
      },
    }, {
      name: "callback",
      role: "callback",
      passing: "owned",
      retention: "until-release",
      type: { lean: "Lean.Vir.Js α → DomM Unit", representation: "callback" },
    }],
    result: {
      type: {
        lean: "Lean.Vir.Js Subscription",
        representation: "js-resource",
      },
    },
  }];
  const output = renderLeanBindings(config, protocolGeneration, descriptors);
  const [operation] = buildGeneratedOperations(config, protocolGeneration, descriptors);

  assert.match(output, /opaque subscribe\n    \{α : Type\}\n    \[Lean\.Vir\.Demo\.Widget\.Shape α\]\n    \(widget : @& Lean\.Vir\.Js Widget\)\n    \(callback : Lean\.Vir\.Js α → DomM Unit\)/u);
  assert.deepEqual(operation.arguments[1].modalities, {
    representation: "callback",
    passing: "owned",
    retention: "until-release",
  });
  assert.equal(
    operation.arguments[1].provenance.retention.source,
    "generation.protocolOperations",
  );
  assert.equal(
    operation.result.provenance.type[0].source,
    "generation.protocolOperations",
  );
  assert.equal(operation.exception, undefined);
  assert.deepEqual(operation.typeParameters, ["α"]);
  assert.deepEqual(operation.proofParameters, ["Lean.Vir.Demo.Widget.Shape α"]);

  assert.deepEqual(operation.protocol.upstreamRelation, {
    kind: "upstream-adapter",
    member: "Widget.getAttribute",
  });
  assert.deepEqual(operation.semantics, {
    relation: "unreviewed",
    evidence: "upstream-adapter",
    detail: protocolGeneration.protocolOperations[0].reason,
  });

  const reviewedProtocol = structuredClone(protocolGeneration);
  reviewedProtocol.protocolOperations[0].upstreamRelation.semantics = "preserving";
  const [reviewedOperation] = buildGeneratedOperations(
    config,
    reviewedProtocol,
    descriptors,
  );
  assert.deepEqual(reviewedOperation.semantics, {
    relation: "preserving",
    evidence: "reviewed-protocol",
    detail: reviewedProtocol.protocolOperations[0].reason,
  });
  const unclassifiedProtocol = structuredClone(protocolGeneration);
  unclassifiedProtocol.protocolOperations[0].upstreamRelation = { kind: "unclassified" };
  const unclassifiedOutput = renderLeanBindings(config, unclassifiedProtocol, descriptors);
  assert.match(
    unclassifiedOutput,
    /boundary for unclassified VIR protocol `demo\.widget\.subscribe`, awaiting semantic review/u,
  );
  assert.doesNotMatch(unclassifiedOutput, /TypeScript `undefined`/u);

  const missingMember = structuredClone(protocolGeneration);
  missingMember.protocolOperations[0].upstreamRelation.member = "Widget.missing";
  assert.throws(
    () => buildGeneratedOperations(config, missingMember, descriptors),
    /adapts missing TypeScript member Widget\.missing/u,
  );
  assert.throws(
    () => buildGeneratedOperations(config, protocolGeneration, new Map()),
    /adapts missing TypeScript member Widget\.getAttribute/u,
  );
  const localConfig = structuredClone(config);
  localConfig.roots[0].upstream.kind = "local";
  const localProtocol = structuredClone(protocolGeneration);
  localProtocol.protocolOperations[0].upstreamRelation.kind = "local-contract";
  assert.throws(
    () => buildGeneratedOperations(localConfig, localProtocol, new Map()),
    /references missing local contract member Widget\.getAttribute/u,
  );
});

test("method policies specialize type and proof parameters without generated Lean escape hatches", () => {
  const specialized = structuredClone(generation);
  specialized.methodPolicies["Widget.getAttribute"] = {
    typeParameters: ["α"],
    proofParameters: ["Lean.Vir.Demo.Widget.Shape α"],
  };
  const operation = buildGeneratedOperations(config, specialized, descriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  const output = renderLeanBindings(config, specialized, descriptors);

  assert.deepEqual(operation.typeParameters, ["α"]);
  assert.deepEqual(operation.proofParameters, ["Lean.Vir.Demo.Widget.Shape α"]);
  assert.deepEqual(operation.typescript.signaturePolicy.typeParameters, ["α"]);
  assert.deepEqual(operation.typescript.signaturePolicy.proofParameters, ["Lean.Vir.Demo.Widget.Shape α"]);
  assert.deepEqual(operation.semantics, {
    relation: "unreviewed",
    evidence: "method-policy",
    detail: "The method policy changes overload selection or the exposed call surface without a semantic classification.",
  });
  assert.match(output, /opaque getAttribute\n    \{α : Type\}\n    \[Lean\.Vir\.Demo\.Widget\.Shape α\]\n    \(widget/u);

  const reviewed = structuredClone(specialized);
  reviewed.methodPolicies["Widget.getAttribute"].semantics = "preserving";
  reviewed.methodPolicies["Widget.getAttribute"].reason =
    "The constrained generic host import preserves the reviewed native call boundary.";
  assert.deepEqual(
    buildGeneratedOperations(config, reviewed, descriptors)
      .find((candidate) => candidate.id === "demo.widget.getAttribute").semantics,
    {
      relation: "preserving",
      evidence: "reviewed-method-policy",
      detail: reviewed.methodPolicies["Widget.getAttribute"].reason,
    },
  );

  const undeclared = structuredClone(specialized);
  undeclared.methodPolicies["Widget.getAttribute"].proofParameters = ["Lean.Vir.Demo.Widget.Shape β"];
  assert.throws(() => renderLeanBindings(config, undeclared, descriptors),
    /proof type argument "β" is not a declared type parameter/u);
  const injected = structuredClone(specialized);
  injected.methodPolicies["Widget.getAttribute"].proofParameters = ["Lean.Vir.Demo.Widget.Shape α := by trivial"];
  assert.throws(() => renderLeanBindings(config, injected, descriptors),
    /proof type argument ":=" is not a declared type parameter/u);
});

test("a unique TypeScript signature generates faithful methods and documentation", () => {
  const output = renderLeanBindings(config, generation, descriptors);
  const operations = buildGeneratedOperations(config, generation, descriptors);
  const method = operations.find((operation) => operation.id === "demo.widget.getAttribute");

  assert.match(output, /opaque getAttribute\n    \(widget : @& Lean\.Vir\.Js Widget\)\n    \(name : @& Lean\.Vir\.Js\.String\) :\n    DomM \(Lean\.Vir\.Js\.Nullable Lean\.Vir\.Js\.String\)/u);
  assert.match(output, /Returns the named attribute\./u);
  assert.equal(method.typescript.signaturePolicy.selection, "unique");
  assert.equal(method.typescript.documentation, "Returns the named attribute.");
  assert.deepEqual(method.arguments[0].modalities, {
    representation: "js-resource",
    passing: "borrowed",
    retention: "call",
  });

  const namedReceiverConfig = structuredClone(config);
  namedReceiverConfig.roots[0].mappings.find((mapping) =>
    mapping.typescript === "Widget.getAttribute").receiverName = "self";
  const namedReceiver = renderLeanBindings(
    namedReceiverConfig,
    namedReceiverConfig.generation,
    descriptors,
  );
  assert.match(namedReceiver, /opaque getAttribute\n    \(self : @& Lean\.Vir\.Js Widget\)/u);

  const renamedGeneration = structuredClone(generation);
  renamedGeneration.methodPolicies["Widget.getAttribute"] = {};
  renamedGeneration.methodPolicies["Widget.getAttribute"].parameterRenames = {
    name: "attribute",
  };
  const renamedOperation = buildGeneratedOperations(
    config,
    renamedGeneration,
    descriptors,
  ).find((operation) => operation.id === "demo.widget.getAttribute");
  assert.equal(renamedOperation.arguments[0].name, "attribute");
  assert.equal(renamedOperation.semantics.relation, "preserving");
});

test("generated exceptions distinguish unreviewed boundaries and semantic adapters", () => {
  const specialized = structuredClone(generation);
  specialized.exceptions["demo.widget.getAttribute"] = {
    reason: "The demo specializes the result representation.",
    result: {
      type: {
        lean: "Lean.Vir.Js.String",
        representation: "js-resource",
      },
    },
  };
  const output = renderLeanBindings(config, specialized, descriptors);
  const operation = buildGeneratedOperations(config, specialized, descriptors).find(
    (candidate) => candidate.id === "demo.widget.getAttribute",
  );

  assert.match(
    output,
    /Generated method boundary for TypeScript `Widget\.getAttribute`, awaiting semantic review\./u,
  );
  assert.doesNotMatch(
    output,
    /Faithful generated method binding for TypeScript `Widget\.getAttribute`\./u,
  );
  assert.deepEqual(operation.semantics, {
    relation: "unreviewed",
    evidence: "operation-exception",
    detail: specialized.exceptions["demo.widget.getAttribute"].reason,
  });

  specialized.exceptions["demo.widget.getAttribute"].semantics = "changing";
  const changedOutput = renderLeanBindings(config, specialized, descriptors);
  const reviewed = buildGeneratedOperations(config, specialized, descriptors).find(
    (candidate) => candidate.id === "demo.widget.getAttribute",
  );
  assert.match(
    changedOutput,
    /Generated explicit method semantic adapter for TypeScript `Widget\.getAttribute`\./u,
  );
  assert.match(
    changedOutput,
    /Adapter policy: The demo specializes the result representation\./u,
  );
  assert.doesNotMatch(
    changedOutput,
    /Generated reviewed method specialization of TypeScript `Widget\.getAttribute`/u,
  );
  assert.deepEqual(reviewed.semantics, {
    relation: "changing",
    evidence: "reviewed-exception",
    detail: specialized.exceptions["demo.widget.getAttribute"].reason,
  });
});

test("method semantics have exactly one policy authority", () => {
  const conflicting = structuredClone(generation);
  conflicting.methodPolicies["Widget.getAttribute"] = {};
  conflicting.methodPolicies["Widget.getAttribute"].semantics = "preserving";
  conflicting.methodPolicies["Widget.getAttribute"].reason =
    "The selected TypeScript signature is preserved.";
  conflicting.exceptions["demo.widget.getAttribute"] = {
    reason: "The result has a specialized host representation.",
    semantics: "changing",
    result: {
      type: {
        lean: "Lean.Vir.Js.String",
        representation: "js-resource",
      },
    },
  };

  assert.throws(
    () => buildGeneratedOperations(config, conflicting, descriptors),
    /cannot classify semantics in both its method policy and operation exception/u,
  );
});

test("receiver binders lower-case a leading acronym as one word", () => {
  assert.deepEqual(
    ["URL", "HTMLElement", "UIEvent", "DOMRectReadOnly", "Element", "WebGL2RenderingContext", "Path2D"]
      .map(receiverBinderName),
    ["url", "htmlElement", "uiEvent", "domRectReadOnly", "element", "webGL2RenderingContext", "path2D"],
  );
});

test("TypeScript parameter names that are Lean keywords are escaped", () => {
  const keywordDescriptors = structuredClone(descriptors);
  const method = keywordDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute");
  for (const name of ["namespace", "include", "omit"]) {
    method.shape.args[0].name = name;
    const output = renderLeanBindings(config, generation, keywordDescriptors);
    assert.match(output, new RegExp(`\\(«${name}» : @& Lean\\.Vir\\.Js\\.String\\)`, "u"));
    assert.match(output, /opaque getAttribute/u);
  }
});

test("method generation defaults only unique signatures and fails closed on overloads", () => {
  const unreviewed = structuredClone(generation);
  assert.doesNotThrow(() => renderLeanBindings(config, unreviewed, descriptors));

  const overloadedDescriptors = structuredClone(descriptors);
  const method = overloadedDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute");
  method.shape = { kind: "union", options: [method.shape, method.shape] };
  assert.throws(
    () => renderLeanBindings(config, generation, overloadedDescriptors),
    /is overloaded and requires explicit overload selection/u,
  );
});

test("optional parameters can explicitly forward the native undefined union", () => {
  const native = structuredClone(generation);
  native.abiProfile.resource.undefinedOrConstructor = "Lean.Vir.Js.UndefinedOr";
  native.methodPolicies["Widget.getAttribute"] = { forwardedOptionalParameters: ["mode"] };
  const inputs = structuredClone(descriptors);
  const shape = inputs.get("widget").symbols.find((symbol) => symbol.id === "Widget.getAttribute").shape;
  shape.args.push({ name: "mode", optional: true, type: stringShape });
  const operation = () => buildGeneratedOperations(config, native, inputs)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  for (const type of [stringShape, { kind: "option", absence: "undefined", element: stringShape }]) {
    shape.args[1].type = type;
    assert.equal(operation().arguments[1].type, "Lean.Vir.Js.UndefinedOr Lean.Vir.Js.String");
    assert.deepEqual(operation().typescript.signaturePolicy.forwardedOptionalParameters, ["mode"]);
    assert.deepEqual(operation().semantics, {
      relation: "unreviewed",
      evidence: "method-policy",
      detail: "The method policy changes overload selection or the exposed call surface without a semantic classification.",
    });
  }
  const policy = native.methodPolicies["Widget.getAttribute"];
  for (const semantics of ["preserving", "changing"]) {
    policy.semantics = semantics;
    policy.reason = "Reviewed explicit-argument call surface; no automatic omission equivalence claim.";
    assert.deepEqual(operation().semantics, {
      relation: semantics,
      evidence: "reviewed-method-policy",
      detail: policy.reason,
    });
  }
  for (const absence of ["null", "nullish"]) {
    shape.args[1].type = { kind: "option", absence, element: stringShape };
    assert.throws(operation, /nullish absence/u);
  }
  shape.args[1].type = { kind: "literal", value: "fixed" };
  native.methodPolicies["Widget.getAttribute"].fixedArguments = { mode: "fixed" };
  assert.throws(operation, /cannot both omit\/forward and fix/u);
  delete native.methodPolicies["Widget.getAttribute"].fixedArguments;
  shape.args[1].type = stringShape;
  shape.args[1].optional = false;
  assert.throws(operation, /must forward an optional/u);
  shape.args[1].optional = true;
  // An unforwarded optional is omitted, so a later forwarded one cannot follow it.
  shape.args.splice(1, 0, { name: "earlier", optional: true, type: stringShape });
  assert.throws(operation, /cannot omit an optional parameter before mode; forward the earlier/u);
  shape.args.splice(1, 1);
  delete native.abiProfile.resource.undefinedOrConstructor;
  assert.throws(operation, /undefined absence without/u);
});

test("trailing optional method parameters are omitted by default", () => {
  const optionalGeneration = structuredClone(generation);
  const optionalDescriptors = structuredClone(descriptors);
  const method = optionalDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute");
  method.shape.args.push({ name: "mode", optional: true, type: stringShape });

  const operation = buildGeneratedOperations(config, optionalGeneration, optionalDescriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  assert.deepEqual(operation.typescript.signaturePolicy.omittedOptionalParameters, ["mode"]);
  assert.deepEqual(operation.arguments.map((argument) => argument.name), ["name"]);
  assert.deepEqual(operation.semantics, {
    relation: "preserving",
    evidence: "typescript-derived",
    detail: "The generated operation is derived from the TypeScript declaration and ABI profile without an operation exception.",
  });
  assert.equal(renderForward(operation), "(receiver, name) => receiver.getAttribute(name)");
  // The documentation names what the call leaves out.
  assert.match(renderLeanBindings(config, optionalGeneration, optionalDescriptors),
    /Leaves out the optional `mode\?: string`, so JavaScript applies its default\./u);
  method.shape.args.push({ name: "flags", optional: true, type: { kind: "array", element: stringShape } });
  assert.match(renderLeanBindings(config, optionalGeneration, optionalDescriptors),
    /Leaves out the optional `mode\?: string` and `flags\?: string\[\]`, so JavaScript applies their defaults\./u);
  method.shape.args.pop();

  optionalGeneration.methodPolicies["Widget.getAttribute"] = {
    omittedOptionalParameters: ["mode"],
  };
  assert.throws(
    () => buildGeneratedOperations(config, optionalGeneration, optionalDescriptors),
    /omittedOptionalParameters/u,
  );
  optionalGeneration.methodPolicies["Widget.getAttribute"] = {};
  optionalGeneration.methodPolicies["Widget.getAttribute"].semantics = "preserving";
  optionalGeneration.methodPolicies["Widget.getAttribute"].reason =
    "Omitting mode preserves the declaration's default behavior.";
  const reviewed = buildGeneratedOperations(config, optionalGeneration, optionalDescriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  const reviewedOutput = renderLeanBindings(config, optionalGeneration, optionalDescriptors);
  assert.deepEqual(reviewed.semantics, {
    relation: "preserving",
    evidence: "reviewed-method-policy",
    detail: "Omitting mode preserves the declaration's default behavior.",
  });
  assert.match(reviewedOutput, /Generated reviewed method call policy/u);
  assert.match(reviewedOutput, /Call policy: Omitting mode preserves/u);

  method.shape.args.push({ name: "requiredAfter", type: stringShape });
  assert.throws(
    () => buildGeneratedOperations(config, optionalGeneration, optionalDescriptors),
    /cannot omit an optional parameter before requiredAfter/u,
  );
});

test("nothing is passed after an omitted optional parameter", () => {
  const inputs = structuredClone(descriptors);
  const method = inputs.get("widget").symbols.find((symbol) => symbol.id === "Widget.getAttribute");
  const build = (policy, exception) => {
    const positional = structuredClone(generation);
    positional.abiProfile.resource.undefinedOrConstructor = "Lean.Vir.Js.UndefinedOr";
    positional.methodPolicies["Widget.getAttribute"] = policy;
    if (exception !== undefined) positional.exceptions["demo.widget.getAttribute"] = exception;
    return buildGeneratedOperations(config, positional, inputs)
      .find((candidate) => candidate.id === "demo.widget.getAttribute");
  };
  const fixedException = {
    reason: "The demo host always supplies the v1 tag.",
    receiver: { name: "self" },
  };
  const omittedNames = (operation) => operation.typescript.signaturePolicy.omittedOptionalParameters;
  const argumentNames = (operation) => operation.arguments.map((argument) => argument.name);

  // Console.timeLog(label?, ...data) shape: a fixed-arity rest cannot follow
  // the omitted label, but omitting the rest too is a shorter call.
  method.shape.args.push(
    { name: "label", optional: true, type: stringShape },
    { name: "data", rest: true, type: { kind: "array", element: stringShape } },
  );
  assert.throws(
    () => build({ fixedRestParameters: { data: ["message"] } }),
    /cannot omit an optional parameter before data; forward the earlier/u,
  );
  const omittedRest = build({ omittedRestParameters: ["data"] });
  assert.deepEqual(argumentNames(omittedRest), ["name"]);
  assert.deepEqual(omittedNames(omittedRest), ["label"]);
  const forwardedRest = build({
    forwardedOptionalParameters: ["label"],
    fixedRestParameters: { data: ["message"] },
  });
  assert.deepEqual(argumentNames(forwardedRest), ["name", "label", "message"]);

  // A fixed literal cannot follow an omitted optional parameter either.
  method.shape.args.splice(1, 2,
    { name: "label", optional: true, type: stringShape },
    { name: "tag", optional: true, type: { kind: "literal", value: "v1" } },
  );
  assert.throws(
    () => build({ fixedArguments: { tag: "v1" } }, fixedException),
    /cannot omit an optional parameter before tag; forward the earlier/u,
  );
  // Even a hand-written provider must support the shorter call without label.
  assert.throws(
    () => build({ optionalParameters: ["label"], fixedArguments: { tag: "v1" } },
      { ...fixedException, semantics: "changing" }),
    /cannot omit an optional parameter before tag/u,
  );
  // Fixed before omitted is valid, and a fixed optional is not reported as omitted.
  method.shape.args.splice(1, 2,
    { name: "tag", optional: true, type: { kind: "literal", value: "v1" } },
    { name: "label", optional: true, type: stringShape },
  );
  const fixedFirst = build({ fixedArguments: { tag: "v1" } }, fixedException);
  assert.deepEqual(argumentNames(fixedFirst), ["name"]);
  assert.deepEqual(omittedNames(fixedFirst), ["label"]);
  assert.deepEqual(fixedFirst.typescript.signaturePolicy.fixedArguments, { tag: "v1" });

  const offeredLast = build({ optionalParameters: ["label"], fixedArguments: { tag: "v1" } }, fixedException);
  assert.deepEqual(offeredLast.calls.map((call) => call.omittedOptionalParameters), [["label"], []]);

  // Forwarding a prefix of the optional parameters omits the rest.
  method.shape.args.splice(1, 2,
    { name: "first", optional: true, type: stringShape },
    { name: "second", optional: true, type: stringShape },
  );
  const prefix = build({ forwardedOptionalParameters: ["first"] });
  assert.deepEqual(argumentNames(prefix), ["name", "first"]);
  assert.deepEqual(omittedNames(prefix), ["second"]);
});

test("rest parameters require an explicit fixed-arity specialization", () => {
  const restGeneration = structuredClone(generation);
  restGeneration.methodPolicies["Widget.getAttribute"] = {
    fixedRestParameters: { tokens: ["className"] },
  };
  const restDescriptors = structuredClone(descriptors);
  const method = restDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute");
  method.shape.args = [{
    name: "tokens",
    rest: true,
    type: { kind: "array", element: stringShape },
  }];

  const operation = buildGeneratedOperations(config, restGeneration, restDescriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  const output = renderLeanBindings(config, restGeneration, restDescriptors);
  assert.deepEqual(operation.typescript.signaturePolicy.fixedRestParameters, {
    tokens: ["className"],
  });
  assert.deepEqual(operation.arguments.map((argument) => argument.name), ["className"]);
  assert.match(output, /\(className : @& Lean\.Vir\.Js\.String\)/u);

  const conflicting = structuredClone(restGeneration);
  conflicting.methodPolicies["Widget.getAttribute"].omittedRestParameters = ["tokens"];
  assert.throws(
    () => buildGeneratedOperations(config, conflicting, restDescriptors),
    /cannot both omit and fix rest parameter tokens/u,
  );

  method.shape.args[0].rest = false;
  assert.throws(
    () => buildGeneratedOperations(config, restGeneration, restDescriptors),
    /cannot fix non-rest parameter tokens/u,
  );
});

test("reviewed method specializations can project a disposer signature", () => {
  const disposerGeneration = structuredClone(generation);
  disposerGeneration.methodPolicies["Widget.getAttribute"] = {
    omittedRequiredParameters: ["type"],
    parameterRenames: { listener: "subscription" },
  };
  disposerGeneration.exceptions["demo.widget.getAttribute"] = {
    reason: "The demo consumes the registration handle returned by its paired operation.",
    receiver: { kind: "none" },
    arguments: {
      subscription: {
        passing: "consumed",
        type: {
          lean: "Lean.Vir.Js Widget",
          representation: "js-resource",
        },
      },
    },
  };
  const disposerDescriptors = structuredClone(descriptors);
  const method = disposerDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute");
  method.shape.args = [
    { name: "type", type: stringShape },
    { name: "listener", type: { kind: "ref", id: "Listener" } },
    { name: "options", optional: true, type: stringShape },
  ];
  method.shape.result = { kind: "primitive", name: "void" };

  const operation = buildGeneratedOperations(config, disposerGeneration, disposerDescriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  const output = renderLeanBindings(config, disposerGeneration, disposerDescriptors);
  assert.equal(operation.receiver.kind, "none");
  assert.deepEqual(operation.typescript.signaturePolicy.omittedRequiredParameters, ["type"]);
  assert.deepEqual(operation.typescript.signaturePolicy.parameterRenames, {
    listener: "subscription",
  });
  assert.deepEqual(operation.arguments.map((argument) => argument.name), ["subscription"]);
  assert.equal(operation.arguments[0].modalities.passing, "consumed");
  assert.match(output, /opaque getAttribute\n    \(subscription : Lean\.Vir\.Js Widget\) :\n    DomM Unit/u);

  const unjustified = structuredClone(disposerGeneration);
  delete unjustified.exceptions["demo.widget.getAttribute"];
  assert.throws(
    () => buildGeneratedOperations(config, unjustified, disposerDescriptors),
    /required parameter omission requires a justified generation exception/u,
  );
});

test("reviewed argument overrides can identify retained callbacks", () => {
  const callbackGeneration = structuredClone(generation);
  callbackGeneration.methodPolicies["Widget.getAttribute"] = {};
  callbackGeneration.methodPolicies["Widget.getAttribute"].parameterRenames = {
    name: "callback",
  };
  callbackGeneration.exceptions["demo.widget.getAttribute"] = {
    reason: "The demo retains this callback until its paired disposer runs.",
    arguments: {
      callback: {
        role: "callback",
        passing: "owned",
        retention: "until-release",
        type: {
          lean: "Lean.Vir.Js Widget → DomM Unit",
          representation: "callback",
        },
      },
    },
  };

  const operation = buildGeneratedOperations(config, callbackGeneration, descriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  assert.equal(operation.arguments[0].name, "callback");
  assert.equal(operation.arguments[0].role, "callback");
  assert.deepEqual(operation.arguments[0].modalities, {
    representation: "callback",
    passing: "owned",
    retention: "until-release",
  });
});

test("literal parameters can be fixed by a reviewed host specialization", () => {
  const fixedGeneration = structuredClone(generation);
  fixedGeneration.methodPolicies["Widget.getAttribute"] = {};
  fixedGeneration.methodPolicies["Widget.getAttribute"].fixedArguments = {
    name: "data-id",
  };
  fixedGeneration.exceptions["demo.widget.getAttribute"] = {
    reason: "The demo host always supplies the data-id attribute name.",
    receiver: { name: "self" },
  };
  const fixedDescriptors = structuredClone(descriptors);
  const method = fixedDescriptors.get("widget").symbols.find((symbol) =>
    symbol.id === "Widget.getAttribute");
  method.shape.args[0].type = { kind: "literal", value: "data-id" };

  const operation = buildGeneratedOperations(config, fixedGeneration, fixedDescriptors)
    .find((candidate) => candidate.id === "demo.widget.getAttribute");
  assert.deepEqual(operation.typescript.signaturePolicy.fixedArguments, {
    name: "data-id",
  });
  assert.deepEqual(operation.arguments, []);
  assert.equal(operation.receiver.argument.name, "self");

  const stale = structuredClone(fixedGeneration);
  stale.methodPolicies["Widget.getAttribute"].fixedArguments.name = "title";
  assert.throws(
    () => buildGeneratedOperations(config, stale, fixedDescriptors),
    /fixed argument name does not match its TypeScript literal/u,
  );

  const unjustified = structuredClone(fixedGeneration);
  delete unjustified.exceptions["demo.widget.getAttribute"];
  assert.throws(
    () => buildGeneratedOperations(config, unjustified, fixedDescriptors),
    /fixed arguments require a justified generation exception/u,
  );
});

test("unsupported TypeScript shapes fail closed", () => {
  assert.throws(
    () => leanType({ kind: "primitive", name: "boolean" }, generation, "Widget.enabled"),
    /unsupported faithful translation/u,
  );
});

test("exceptions cannot retain a borrowed resource beyond the call", () => {
  const unsafeGeneration = structuredClone(generation);
  unsafeGeneration.exceptions["demo.widget.setLabel"] = {
    reason: "The host stores this value.",
    arguments: { label: { retention: "runtime" } },
  };

  assert.throws(
    () => renderLeanBindings(config, unsafeGeneration, descriptors),
    /cannot retain a borrowed resource beyond the call/u,
  );
});

test("exceptions must contain a concrete, justified override", () => {
  const emptyException = structuredClone(generation);
  emptyException.exceptions["demo.widget.getLabel"] = { reason: "No policy change." };

  assert.throws(
    () => renderLeanBindings(config, emptyException, descriptors),
    /must define an override/u,
  );
});

test("selected TypeScript accessors cannot be silently omitted", () => {
  const missingSetter = structuredClone(config);
  delete missingSetter.roots[0].mappings[0].accessors.set;

  assert.throws(
    () => renderLeanBindings(missingSetter, generation, descriptors),
    /set is part of the TypeScript surface but has no generated binding/u,
  );
});

test("selected properties can explicitly leave one accessor unshipped", () => {
  const partial = structuredClone(config);
  const property = partial.roots[0].mappings[0];
  property.accessors.get = {
    missing: true,
    note: "The demo does not yet ship this getter.",
  };
  property.accessors.set.receiverName = "self";
  property.accessors.set.parameterName = "value";

  const operations = buildGeneratedOperations(partial, generation, descriptors);
  const setter = operations.find((operation) => operation.id === "demo.widget.setLabel");
  const output = renderLeanBindings(partial, generation, descriptors);
  assert.equal(operations.some((operation) => operation.id === "demo.widget.getLabel"), false);
  assert.equal(setter.receiver.argument.name, "self");
  assert.equal(setter.arguments[0].name, "value");
  assert.doesNotMatch(output, /opaque getLabel/u);
  assert.match(
    output,
    /opaque setLabel\n    \(self : @& Lean\.Vir\.Js Widget\)\n    \(value : @& Lean\.Vir\.Js\.Nullable Lean\.Vir\.Js\.String\)/u,
  );
});
