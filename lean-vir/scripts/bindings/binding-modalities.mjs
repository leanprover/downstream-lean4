/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { isEffectfulInterfaceEffect } from "../../web/src/runtime/interface-effects.js";
import {
  leanBinderIdentifier,
  validateLeanIdentifier,
} from "./lean-syntax.mjs";
import { castProtocols } from "./casts.mjs";
import { planHostCalls } from "./optional-parameters.mjs";
import { unionForShape } from "./unions.mjs";
import { validateJsValueTypeRelationships } from "./js-value-type-relationships.mjs";

const immediateTypeScriptScalars = new Map([
  ["boolean", "Bool"], ["number", "Float"], ["void", "Unit"],
]);

function nonemptyString(value) {
  return typeof value === "string" && value.length !== 0;
}

function object(value) {
  return value !== null && typeof value === "object" && !Array.isArray(value);
}

function validatePassing(value, context) {
  if (!["borrowed", "owned", "consumed"].includes(value)) {
    throw new Error(`${context} passing must be borrowed, owned, or consumed`);
  }
}

function validateRetention(value, context) {
  if (!["call", "until-release", "runtime"].includes(value)) {
    throw new Error(`${context} retention must be call, until-release, or runtime`);
  }
}

function validateUpstreamSemantics(value, context) {
  if (!["preserving", "changing"].includes(value)) {
    throw new Error(`${context} semantics must be preserving or changing`);
  }
}

function validateActiveEffect(value, context) {
  if (!["register", "use", "release"].includes(value)) {
    throw new Error(`${context} activeEffect must be register, use, or release`);
  }
}

function validateVisibility(value, context) {
  if (value !== undefined && !["public", "private"].includes(value)) {
    throw new Error(`${context} visibility must be public or private`);
  }
}

function validateTypeParameters(value, context) {
  const parameters = value ?? [];
  if (!Array.isArray(parameters) || new Set(parameters).size !== parameters.length) {
    throw new Error(`${context} must be an array of distinct Lean identifiers`);
  }
  for (const parameter of parameters) validateLeanIdentifier(parameter, context);
  return parameters;
}

// Configured proof binders are deliberately bounded to a class constant applied
// to declared type parameters. This supports erased membership constraints
// without turning configuration into a general Lean-code injection channel.
function validateProofParameters(value, typeParameters, context) {
  const proofs = value ?? [];
  if (!Array.isArray(proofs) || new Set(proofs).size !== proofs.length) {
    throw new Error(`${context} must be an array of distinct proof types`);
  }
  const parameters = new Set(typeParameters);
  for (const proof of proofs) {
    if (!nonemptyString(proof) || proof !== proof.trim() || proof.includes("\t") || proof.includes("\n")) {
      throw new Error(`${context} proof type must be a space-separated Lean class application`);
    }
    const [head, ...arguments_] = proof.split(" ");
    if (head === "" || head.split(".").some((part) => part === "")) {
      throw new Error(`${context} proof type must begin with a qualified Lean identifier`);
    }
    for (const part of head.split(".")) validateLeanIdentifier(part, `${context} proof type`);
    if (parameters.has(head)) {
      throw new Error(`${context} proof type must begin with a Lean class identifier`);
    }
    for (const argument of arguments_) {
      if (!parameters.has(argument)) {
        throw new Error(`${context} proof type argument ${JSON.stringify(argument)} is not a declared type parameter`);
      }
    }
  }
  return proofs;
}

function validateSemanticPolicy(value, context, additionalFields = []) {
  if (!object(value) || !nonemptyString(value.reason)) {
    throw new Error(`${context} must define semantics and reason`);
  }
  validateKeys(value, ["semantics", "reason", ...additionalFields], context);
  validateUpstreamSemantics(value.semantics, context);
}

function resourceMapping(generation, id, context = `generation resource ${id}`) {
  const mapping = generation.resources?.[id];
  if (typeof mapping === "string") {
    if (!nonemptyString(mapping) || mapping !== id) {
      throw new Error(
        `${context} changes the TypeScript marker and requires lean, semantics, and reason`,
      );
    }
    return {
      lean: mapping,
      semantics: "preserving",
      reason: `${mapping} preserves the TypeScript ${id} phantom marker.`,
      explicit: false,
    };
  }
  if (mapping === undefined) return null;
  if (!object(mapping) || !nonemptyString(mapping.lean)) {
    throw new Error(`${context} must define a Lean marker`);
  }
  validateSemanticPolicy(mapping, context, ["lean", "representation"]);
  if (mapping.representation !== undefined && mapping.representation !== "view" &&
      (mapping.representation !== "immediate" || !["Bool", "Float"].includes(mapping.lean))) {
    throw new Error(`${context} only supports immediate Bool or Float aliases`);
  }
  return { ...mapping, explicit: true };
}

function validateKeys(value, allowed, context) {
  for (const key of Object.keys(value)) {
    if (!allowed.includes(key)) throw new Error(`${context} has unsupported field ${key}`);
  }
}

function validateTypeOverride(value, context) {
  if (!object(value) || !nonemptyString(value.lean) ||
      !["immediate", "lean-owned", "js-resource", "callback"].includes(value.representation)) {
    throw new Error(`${context} must define a Lean type and representation`);
  }
  validateKeys(value, ["lean", "representation"], context);
}

function validateViewParameters(value, typeParameters, context) {
  const views = validateTypeParameters(value, context);
  for (const view of views) {
    if (!typeParameters.includes(view)) throw new Error(`${context} must select a declared type parameter: ${view}`);
  }
  return views;
}

function validateModalityOverride(value, context, { receiver = false } = {}) {
  if (!object(value)) throw new Error(`${context} must be an object`);
  if (Object.keys(value).length === 0) throw new Error(`${context} must select a modality`);
  validateKeys(
    value,
    receiver
      ? ["kind", "passing", "retention", "name", "type"]
      : ["role", "passing", "retention", "type"],
    context,
  );
  if (!receiver && value.role !== undefined && !["argument", "callback"].includes(value.role)) {
    throw new Error(`${context} role must be argument or callback`);
  }
  if (value.passing !== undefined) validatePassing(value.passing, context);
  if (value.retention !== undefined) validateRetention(value.retention, context);
  if (value.type !== undefined) validateTypeOverride(value.type, `${context} type`);
  if (receiver && value.kind !== undefined && !["global", "argument", "none"].includes(value.kind)) {
    throw new Error(`${context} kind must be global, argument, or none`);
  }
  if (receiver && value.name !== undefined && !nonemptyString(value.name)) {
    throw new Error(`${context} name must be non-empty`);
  }
}

function validateException(exception, context) {
  if (!object(exception) || !nonemptyString(exception.reason)) {
    throw new Error(`${context} requires a reason`);
  }
  validateKeys(
    exception,
    ["reason", "semantics", "activeEffect", "receiver", "arguments", "result", "effect"],
    context,
  );
  if (exception.semantics !== undefined) {
    validateUpstreamSemantics(exception.semantics, context);
  }
  if (exception.activeEffect !== undefined) {
    validateActiveEffect(exception.activeEffect, context);
  }
  if (!["receiver", "arguments", "result", "effect"].some((key) => exception[key] !== undefined)) {
    throw new Error(`${context} must define an override`);
  }
  if (exception.receiver !== undefined) {
    validateModalityOverride(exception.receiver, `${context} receiver`, { receiver: true });
  }
  if (exception.arguments !== undefined) {
    if (!object(exception.arguments)) throw new Error(`${context} arguments must be an object`);
    if (Object.keys(exception.arguments).length === 0) {
      throw new Error(`${context} arguments must name an override`);
    }
    for (const [name, override] of Object.entries(exception.arguments)) {
      if (!nonemptyString(name)) throw new Error(`${context} argument name must be non-empty`);
      validateModalityOverride(override, `${context} argument ${name}`);
    }
  }
  if (exception.result !== undefined) {
    if (!object(exception.result)) throw new Error(`${context} result must be an object`);
    validateKeys(exception.result, ["ownership", "type"], `${context} result`);
    if (exception.result.ownership !== undefined &&
        !["owned", "borrowed"].includes(exception.result.ownership)) {
      throw new Error(`${context} result ownership must be owned or borrowed`);
    }
    if (exception.result.type !== undefined) {
      validateTypeOverride(exception.result.type, `${context} result type`);
    }
  }
  if (exception.effect !== undefined) {
    if (!object(exception.effect) || !nonemptyString(exception.effect.id) ||
        !nonemptyString(exception.effect.lean)) {
      throw new Error(`${context} effect must provide id and Lean name`);
    }
    validateKeys(exception.effect, ["id", "lean"], `${context} effect`);
  }
}

export function validateGenerationProfile(generation, context = "generation") {
  const profile = generation?.abiProfile;
  if (!object(profile) || !nonemptyString(profile.id) || !object(profile.effect) ||
      !nonemptyString(profile.effect.id) || !nonemptyString(profile.effect.lean) ||
      !object(profile.types) || !object(profile.resource) ||
      !nonemptyString(profile.resource.constructor) ||
      !nonemptyString(profile.resource.nullableConstructor) ||
      !object(profile.resource.argument) || !object(profile.resource.result) ||
      !object(profile.receiver) || !object(profile.receiver.default) ||
      !object(profile.receiver.globalTypes) || !object(generation.resources)) {
    throw new Error(`${context} does not define a valid ABI profile`);
  }
  if (profile.resource.undefinedOrConstructor !== undefined &&
      !nonemptyString(profile.resource.undefinedOrConstructor)) {
    throw new Error(`${context} has an invalid undefined-or resource constructor`);
  }
  for (const [name, policy] of Object.entries(profile.receiver.globalTypes)) {
    if (!nonemptyString(name)) throw new Error(`${context} global receiver type is empty`);
    validateSemanticPolicy(policy, `${context} global receiver ${name}`);
  }
  for (const id of Object.keys(generation.resources)) {
    if (!nonemptyString(id)) throw new Error(`${context} resource type is empty`);
    resourceMapping(generation, id, `${context} resource ${id}`);
  }
  for (const [name, type] of Object.entries(profile.types)) {
    if (!object(type) || !nonemptyString(type.lean) ||
        !["immediate", "js-resource", "view"].includes(type.representation)) {
      throw new Error(`${context} ABI profile type ${name} is invalid`);
    }
    if (type.representation === "immediate" && immediateTypeScriptScalars.get(name) !== type.lean) {
      throw new Error(`${context} ABI profile type ${name} cannot use immediate ${type.lean}`);
    }
  }
  validatePassing(profile.resource.argument.passing, `${context} resource argument`);
  validateRetention(profile.resource.argument.retention, `${context} resource argument`);
  if (!["owned", "borrowed"].includes(profile.resource.result.ownership)) {
    throw new Error(`${context} resource result ownership must be owned or borrowed`);
  }
  validatePassing(profile.receiver.default.passing, `${context} receiver`);
  validateRetention(profile.receiver.default.retention, `${context} receiver`);
  if (generation.exceptions !== undefined && !object(generation.exceptions)) {
    throw new Error(`${context} exceptions must be an object`);
  }
  if (generation.methodPolicies !== undefined && !object(generation.methodPolicies)) {
    throw new Error(`${context} methodPolicies must be an object`);
  }
  for (const [member, policy] of Object.entries(generation.methodPolicies ?? {})) {
    if (!object(policy)) throw new Error(`${context} method policy ${member} must be an object`);
    validateKeys(
      policy,
      [
        "signature",
        "forwardedOptionalParameters",
        "optionalParameters",
        "hostTargets",
        "discardResult",
        "omittedRequiredParameters",
        "omittedRestParameters",
        "fixedRestParameters",
        "fixedArguments",
        "parameterRenames",
        "typeParameters",
        "viewParameters",
        "proofParameters",
        "visibility",
        "semantics",
        "reason",
      ],
      `${context} method policy ${member}`,
    );
    validateVisibility(policy.visibility, `${context} method policy ${member}`);
    const typeParameters = validateTypeParameters(
      policy.typeParameters,
      `${context} method policy ${member} type parameters`,
    );
    validateProofParameters(
      policy.proofParameters,
      typeParameters,
      `${context} method policy ${member} proof parameters`,
    );
    validateViewParameters(policy.viewParameters, typeParameters, `${context} method policy ${member} view parameters`);
    if (policy.signature !== undefined &&
        (!Number.isInteger(policy.signature) || policy.signature < 0)) {
      throw new Error(`${context} method policy ${member} requires an overload index`);
    }
    const omittedRequired = policy.omittedRequiredParameters ?? [];
    const forwarded = policy.forwardedOptionalParameters ?? [];
    const optional = policy.optionalParameters ?? [];
    if (!Array.isArray(optional) || !optional.every(nonemptyString) || new Set(optional).size !== optional.length) {
      throw new Error(`${context} method policy ${member} has invalid optional parameters`);
    }
    if (!Array.isArray(forwarded) || !forwarded.every(nonemptyString) ||
        new Set(forwarded).size !== forwarded.length) {
      throw new Error(`${context} method policy ${member} has invalid forwarded optional parameters`);
    }
    if (!Array.isArray(omittedRequired) || !omittedRequired.every(nonemptyString) ||
        new Set(omittedRequired).size !== omittedRequired.length) {
      throw new Error(`${context} method policy ${member} has invalid omitted required parameters`);
    }
    const omittedRest = policy.omittedRestParameters ?? [];
    if (!Array.isArray(omittedRest) || !omittedRest.every(nonemptyString) ||
        new Set(omittedRest).size !== omittedRest.length) {
      throw new Error(`${context} method policy ${member} has invalid omitted rest parameters`);
    }
    const fixedRest = policy.fixedRestParameters ?? {};
    if (!object(fixedRest) || !Object.keys(fixedRest).every(nonemptyString) ||
        !Object.values(fixedRest).every((names) =>
      Array.isArray(names) && names.length !== 0 && names.every(nonemptyString) &&
      new Set(names).size === names.length)) {
      throw new Error(`${context} method policy ${member} has invalid fixed rest parameters`);
    }
    const fixedArguments = policy.fixedArguments ?? {};
    if (!object(fixedArguments) || !Object.keys(fixedArguments).every(nonemptyString) ||
        !Object.values(fixedArguments).every((value) =>
          ["string", "number", "boolean"].includes(typeof value))) {
      throw new Error(`${context} method policy ${member} has invalid fixed arguments`);
    }
    const parameterRenames = policy.parameterRenames ?? {};
    if (!object(parameterRenames) || !Object.keys(parameterRenames).every(nonemptyString) ||
        !Object.values(parameterRenames).every(nonemptyString) ||
        new Set(Object.values(parameterRenames)).size !== Object.keys(parameterRenames).length) {
      throw new Error(`${context} method policy ${member} has invalid parameter renames`);
    }
    if ((policy.semantics === undefined) !== (policy.reason === undefined)) {
      throw new Error(`${context} method policy ${member} must define semantics and reason together`);
    }
    if (policy.semantics !== undefined &&
        !["preserving", "changing"].includes(policy.semantics)) {
      throw new Error(`${context} method policy ${member} has invalid semantics`);
    }
    if (policy.reason !== undefined && !nonemptyString(policy.reason)) {
      throw new Error(`${context} method policy ${member} has invalid reason`);
    }
  }
  for (const [id, exception] of Object.entries(generation.exceptions ?? {})) {
    if (!nonemptyString(id)) throw new Error(`${context} exception id must be non-empty`);
    validateException(exception, `${context} exception ${id}`);
  }
  return profile;
}

function typeProvenance(path, detail) {
  return { source: path, detail };
}

function translatedType(lean, representation, provenance) {
  return { lean, representation, provenance };
}

function overriddenType(override, context, source = "generation.exceptions") {
  validateTypeOverride(override, context);
  return translatedType(
    override.lean,
    override.representation,
    [typeProvenance(source, `explicit Lean type ${override.lean}`)],
  );
}

function operationType(shape, override, translate, context) {
  return override?.type === undefined
    ? translate(shape, context)
    : overriddenType(override.type, `${context} override`);
}

function nullableResource(shape, generation, profile, context, symbols) {
  const absence = shape.absence;
  if (absence === undefined) {
    throw new Error(`${context} option is missing TypeScript absence provenance`);
  }
  const constructorKey = absence === "undefined" ? "undefinedOrConstructor" : "nullableConstructor";
  const constructor = profile.resource[constructorKey];
  if ((absence !== "null" && absence !== "undefined") || !nonemptyString(constructor)) {
    throw new Error(
      `${context} uses TypeScript ${absence} absence without a matching native resource constructor`,
    );
  }
  const element = translateType(shape.element, generation, profile, context, symbols);
  // An immediate number or boolean has no room for null, so the binding keeps
  // the JavaScript value: `number | null` is `Js.Nullable (Js Float)`.
  const boxed = element.representation === "immediate" && ["Bool", "Float"].includes(element.lean);
  if (element.representation !== "js-resource" && !boxed) {
    throw new Error(`${context} nullable values require a JavaScript resource, number or boolean element`);
  }
  const lean = boxed ? `${profile.resource.constructor} ${element.lean}` : element.lean;
  return translatedType(
    `${constructor} ${lean.includes(" ") ? `(${lean})` : lean}`,
    "js-resource",
    [
      ...element.provenance,
      ...(boxed
        ? [typeProvenance(
          "generation.abiProfile.resource.constructor",
          `resource constructor ${profile.resource.constructor}`,
        )]
        : []),
      typeProvenance(
        `generation.abiProfile.resource.${constructorKey}`,
        `${absence} resource constructor ${constructor}`,
      ),
    ],
  );
}

function translateType(shape, generation, profile, context, symbols) {
  if (shape?.kind === "primitive") {
    const type = profile.types[shape.name];
    if (type !== undefined) {
      const path = `generation.abiProfile.types.${shape.name}`;
      if (type.representation === "immediate") {
        return translatedType(
          type.lean,
          "immediate",
          [typeProvenance(path, `TypeScript ${shape.name} uses immediate Lean type ${type.lean}`)],
        );
      }
      if (type.representation === "view") {
        return translatedType(
          type.lean,
          "js-resource",
          [typeProvenance(path, `TypeScript ${shape.name} uses JavaScript view ${type.lean}`)],
        );
      }
      return translatedType(
        `${profile.resource.constructor} ${type.lean}`,
        "js-resource",
        [
          typeProvenance(path, `TypeScript ${shape.name} uses JavaScript resource marker ${type.lean}`),
          typeProvenance(
            "generation.abiProfile.resource.constructor",
            `resource constructor ${profile.resource.constructor}`,
          ),
        ],
      );
    }
  }
  if (shape?.kind === "option") return nullableResource(shape, generation, profile, context, symbols);
  if (shape?.kind === "ref") {
    const mapping = resourceMapping(generation, shape.id, `${context} resource ${shape.id}`);
    if (mapping === null) {
      throw new Error(`${context} has unsupported faithful translation ${JSON.stringify(shape)}`);
    }
    const marker = mapping.lean;
    if (mapping.representation === "immediate") {
      const expected = marker === "Float" ? "number" : "boolean";
      const declaration = symbols?.get(shape.id);
      if (declaration?.kind !== "type" || declaration.shape?.kind !== "primitive" ||
          declaration.shape.name !== expected || (shape.args?.length ?? 0) !== 0) {
        throw new Error(
          `${context} immediate ${marker} mapping for ${shape.id} requires an upstream TypeScript type alias for ${expected}`,
        );
      }
      return translatedType(marker, "immediate", [
        typeProvenance(`generation.resources.${shape.id}`, mapping.reason),
      ]);
    }
    if (mapping.representation === "view") {
      return translatedType(marker, "js-resource", [
        typeProvenance(`generation.resources.${shape.id}`, `TypeScript ${shape.id} uses Lean view ${marker}`),
      ]);
    }
    return translatedType(`${profile.resource.constructor} ${marker}`, "js-resource", [
      typeProvenance(`generation.resources.${shape.id}`, `TypeScript ${shape.id} uses Lean marker ${marker}`),
      typeProvenance("generation.abiProfile.resource.constructor", `resource constructor ${profile.resource.constructor}`),
    ]);
  }
  if (shape?.kind === "union") {
    const union = unionForShape(generation.views?.unions, shape);
    if (union !== undefined) {
      return translatedType(union, "js-resource", [
        typeProvenance(`generation.views.unions.${union}`, `TypeScript union uses Lean view ${union}`),
      ]);
    }
  }
  throw new Error(`${context} has unsupported faithful translation ${JSON.stringify(shape)}`);
}

export function leanType(shape, generation, context = "TypeScript shape") {
  return translateType(shape, generation, validateGenerationProfile(generation), context);
}

function exceptionFor(generation, operationId) {
  return generation.exceptions?.[operationId] ?? null;
}

function methodPolicyChangesCall(policy) {
  return policy.signature !== undefined ||
    (policy.forwardedOptionalParameters?.length ?? 0) !== 0 ||
    (policy.optionalParameters?.length ?? 0) !== 0 ||
    (policy.omittedRequiredParameters?.length ?? 0) !== 0 ||
    (policy.omittedRestParameters?.length ?? 0) !== 0 ||
    Object.keys(policy.fixedRestParameters ?? {}).length !== 0 ||
    Object.keys(policy.fixedArguments ?? {}).length !== 0 ||
    (policy.typeParameters?.length ?? 0) !== 0 ||
    (policy.proofParameters?.length ?? 0) !== 0;
}

function combineSemantics(primary, policyFacts) {
  if (primary.relation === "unreviewed") return primary;
  const changing = policyFacts.filter((fact) => fact.relation === "changing");
  if (changing.length === 0) return primary;
  const details = [...new Set([
    ...(primary.relation === "changing" ? [primary.detail] : []),
    ...changing.map((fact) => fact.detail),
  ])];
  return {
    relation: "changing",
    evidence: primary.relation === "changing" ? primary.evidence : "abi-policy",
    detail: details.join(" "),
  };
}

function typePolicyFacts(shape, generation, context) {
  if (shape?.kind === "option") {
    return typePolicyFacts(shape.element, generation, context);
  }
  if (shape?.kind === "ref") {
    const mapping = resourceMapping(generation, shape.id, `${context} resource ${shape.id}`);
    return mapping?.explicit === true
      ? [{
        relation: mapping.semantics,
        evidence: "resource-mapping",
        detail: mapping.reason,
      }]
      : [];
  }
  return [];
}

function receiverPolicyFacts(member, generation, profile, { free = false } = {}) {
  if (free) return [];
  const owner = member.slice(0, member.lastIndexOf("."));
  const globalPolicy = profile.receiver.globalTypes[owner];
  if (globalPolicy !== undefined) {
    return [{
      relation: globalPolicy.semantics,
      evidence: "global-receiver-policy",
      detail: globalPolicy.reason,
    }];
  }
  const mapping = resourceMapping(generation, owner, `${member} receiver resource ${owner}`);
  return mapping?.explicit === true
    ? [{
      relation: mapping.semantics,
      evidence: "resource-mapping",
      detail: mapping.reason,
    }]
    : [];
}

function derivedSemantics(exception, methodPolicy = null, policyFacts = []) {
  let primary;
  if (exception === null && methodPolicy?.semantics !== undefined) {
    primary = {
      relation: methodPolicy.semantics,
      evidence: "reviewed-method-policy",
      detail: methodPolicy.reason,
    };
  } else if (exception === null && methodPolicy !== null && methodPolicyChangesCall(methodPolicy)) {
    primary = {
      relation: "unreviewed",
      evidence: "method-policy",
      detail: "The method policy changes overload selection or the exposed call surface without a semantic classification.",
    };
  } else if (exception === null) {
    primary = {
      relation: "preserving",
      evidence: "typescript-derived",
      detail: "The generated operation is derived from the TypeScript declaration and ABI profile without an operation exception.",
    };
  } else if (exception.semantics === undefined) {
    primary = {
      relation: "unreviewed",
      evidence: "operation-exception",
      detail: exception.reason,
    };
  } else {
    primary = {
      relation: exception.semantics,
      evidence: "reviewed-exception",
      detail: exception.reason,
    };
  }
  return combineSemantics(primary, policyFacts);
}

function protocolSemantics(protocol) {
  const relation = protocol.upstreamRelation;
  if (relation.kind === "vir-owned") {
    return { relation: "vir-owned", evidence: "protocol-relation", detail: protocol.reason };
  }
  if (relation.kind === "local-contract") {
    return { relation: "local-contract", evidence: "protocol-relation", detail: protocol.reason };
  }
  if (relation.kind === "upstream-adapter" && relation.semantics !== undefined) {
    return {
      relation: relation.semantics,
      evidence: "reviewed-protocol",
      detail: protocol.reason,
    };
  }
  return {
    relation: "unreviewed",
    evidence: relation.kind === "upstream-adapter" ? "upstream-adapter" : "unclassified",
    detail: protocol.reason,
  };
}

function modalityArgument(
  name,
  role,
  type,
  defaults,
  provenanceBase,
  override = null,
  overrideSource = "generation.exceptions",
) {
  const resource = type.representation === "js-resource" ||
    type.representation === "callback" || type.representation === "lean-owned";
  const passing = override?.passing ?? (resource ? defaults.passing : "value");
  const retention = override?.retention ?? (resource ? defaults.retention : "call");
  if (resource) {
    validatePassing(passing, `${name} argument`);
    validateRetention(retention, `${name} argument`);
  } else if (override?.passing !== undefined || override?.retention !== undefined) {
    throw new Error(`${name} is immediate and cannot override resource passing or retention`);
  }
  if (passing === "borrowed" && retention !== "call") {
    throw new Error(`${name} cannot retain a borrowed resource beyond the call`);
  }
  return {
    name,
    role,
    type: type.lean,
    modalities: {
      representation: type.representation,
      passing,
      retention,
    },
    provenance: {
      type: type.provenance,
      passing: override?.passing === undefined
        ? typeProvenance(`${provenanceBase}.passing`, `default ${passing} passing`)
        : typeProvenance(overrideSource, `explicit policy selects ${passing} passing`),
      retention: override?.retention === undefined
        ? typeProvenance(`${provenanceBase}.retention`, `default ${retention} retention`)
        : typeProvenance(overrideSource, `explicit policy selects ${retention} retention`),
    },
  };
}

// The wrapper converts enum values to JS strings. Check the actual raw type
// after any generation exception, for both methods and protocols.
function optionalArgument(id, argument, choice, generation) {
  if (choice !== undefined && (!generation.views?.stringEnums?.includes(choice) ||
      argument.type !== "Lean.Vir.Js.String" || argument.modalities.representation !== "js-resource")) {
    throw new Error(`${id} argument ${argument.name} needs a string enum and the type Js.String`);
  }
  return { ...argument, optional: choice === undefined ? {} : { enum: choice } };
}

function receiverFor(member, identity, generation, profile, exception, defaultName = undefined) {
  const owner = member.slice(0, member.lastIndexOf("."));
  const configuredGlobal = profile.receiver.globalTypes[owner] !== undefined;
  const kind = exception?.receiver?.kind ?? (configuredGlobal ? "global" : "argument");
  if (!["global", "argument", "none"].includes(kind)) {
    throw new Error(`${identity.id} receiver exception kind must be global, argument, or none`);
  }
  if (kind === "none") {
    if (["passing", "retention", "name", "type"].some((field) =>
      exception?.receiver?.[field] !== undefined)) {
      throw new Error(`${identity.id} absent receiver cannot define a name, type, or modalities`);
    }
    return {
      kind,
      typescriptType: owner,
      provenance: {
        kind: typeProvenance("generation.exceptions", exception.reason),
      },
    };
  }
  if (kind === "global") {
    if (exception?.receiver?.passing !== undefined || exception?.receiver?.retention !== undefined) {
      throw new Error(`${identity.id} global receiver cannot define passing or retention`);
    }
    return {
      kind,
      typescriptType: owner,
      provenance: {
        kind: exception?.receiver?.kind === undefined
          ? typeProvenance(
            "generation.abiProfile.receiver.globalTypes",
            `${owner} is configured as a host-global receiver`,
          )
          : typeProvenance("generation.exceptions", exception.reason),
      },
    };
  }
  const ownerName = owner.slice(owner.lastIndexOf(".") + 1);
  const name = leanBinderIdentifier(
    exception?.receiver?.name ?? defaultName ?? receiverBinderName(ownerName),
    `${identity.id} receiver name`,
  );
  const mapping = resourceMapping(generation, owner, `${identity.id} receiver resource ${owner}`);
  const marker = mapping?.lean;
  const type = exception?.receiver?.type === undefined
    ? (() => {
      if (mapping?.representation === "immediate") {
        throw new Error(`${member} requires a resource mapping for receiver ${owner}`);
      }
      if (!nonemptyString(marker)) {
        throw new Error(`${identity.id} has no Lean resource mapping for receiver ${owner}`);
      }
      return translatedType(
        mapping.representation === "view" ? marker : `${profile.resource.constructor} ${marker}`,
        "js-resource",
        [typeProvenance(`generation.resources.${owner}`, `receiver uses Lean type ${marker}`)],
        marker,
      );
    })()
    : overriddenType(exception.receiver.type, `${identity.id} receiver type`);
  return {
    kind,
    typescriptType: owner,
    argument: modalityArgument(
      name,
      "receiver",
      type,
      profile.receiver.default,
      "generation.abiProfile.receiver.default",
      exception?.receiver ?? null,
    ),
  };
}

function resultFor(type, profile, exception, overrideSource = "generation.exceptions") {
  const resource = type.representation === "js-resource" || type.representation === "callback";
  const ownership = exception?.result?.ownership ??
    (resource ? profile.resource.result.ownership : "value");
  if (resource && !["owned", "borrowed"].includes(ownership)) {
    throw new Error(`resource result ownership must be owned or borrowed`);
  }
  if (!resource && exception?.result?.ownership !== undefined) {
    throw new Error(`immediate result cannot override resource ownership`);
  }
  return {
    lean: type.lean,
    modalities: { representation: type.representation, ownership },
    provenance: {
      type: type.provenance,
      ownership: exception?.result?.ownership === undefined
        ? typeProvenance(
          resource ? "generation.abiProfile.resource.result.ownership" : "typescript.result",
          resource ? `default ${ownership} resource result` : "immediate value result",
        )
        : typeProvenance(
          overrideSource,
          exception.reason ?? `explicit policy selects ${ownership} ownership`,
        ),
    },
  };
}

function operationName(operation, namespace) {
  const prefix = `${namespace}.`;
  if (!operation.lean.startsWith(prefix)) {
    throw new Error(`${operation.lean} is outside generated namespace ${namespace}`);
  }
  const relativeName = operation.lean.slice(prefix.length);
  const separator = relativeName.lastIndexOf(".");
  if (separator <= 0 || separator === relativeName.length - 1) {
    throw new Error(`${operation.lean} must name a declaration in a nested namespace`);
  }
  const nestedNamespace = relativeName.slice(0, separator);
  for (const part of nestedNamespace.split(".")) {
    validateLeanIdentifier(part, `${operation.lean} namespace`);
  }
  return {
    namespace: nestedNamespace,
    name: validateLeanIdentifier(
      relativeName.slice(separator + 1),
      `${operation.lean} declaration`,
    ),
  };
}

function propertyOperation(
  config,
  root,
  mapping,
  symbol,
  accessor,
  operation,
  generation,
  profile,
  translate,
) {
  const member = mapping.typescript;
  const identity = { id: operation.target };
  const exception = exceptionFor(generation, identity.id);
  const shape = symbol.accessors?.[accessor];
  const leanName = operationName(operation, generation.namespace);
  if (accessor === "get" && operation.parameterName !== undefined) {
    throw new Error(`${member} getter cannot define a setter parameter name`);
  }
  const receiver = receiverFor(
    member,
    identity,
    generation,
    profile,
    exception,
    operation.receiverName,
  );
  if (operation.receiverName !== undefined && receiver.kind !== "argument") {
    throw new Error(`${member} ${accessor} cannot name an absent receiver`);
  }
  const propertyName = member.slice(member.lastIndexOf(".") + 1);
  const propertyParameterName = operation.parameterName ?? propertyName;
  const propertyBinder = leanBinderIdentifier(
    propertyParameterName,
    `${member} setter argument`,
  );
  const arguments_ = [];
  let result;
  if (accessor === "get") {
    result = resultFor(
      operationType(shape, exception?.result, translate, `${member} getter`),
      profile,
      exception,
    );
  } else {
    const value = operationType(
      shape,
      exception?.arguments?.[propertyParameterName],
      translate,
      `${member} setter`,
    );
    arguments_.push(modalityArgument(
      propertyBinder,
      "argument",
      value,
      profile.resource.argument,
      "generation.abiProfile.resource.argument",
      exception?.arguments?.[propertyParameterName] ?? null,
    ));
    result = resultFor(
      translate(
        { kind: "primitive", name: "void" },
        `${member} setter result`,
      ),
      profile,
      exception,
    );
  }
  const knownArgumentNames = new Set(accessor === "set" ? [propertyParameterName] : []);
  for (const name of Object.keys(exception?.arguments ?? {})) {
    if (!knownArgumentNames.has(name)) {
      throw new Error(`${identity.id} exception references missing argument ${name}`);
    }
  }
  const semanticFacts = [
    ...receiverPolicyFacts(member, generation, profile),
    ...typePolicyFacts(shape, generation, `${member} ${accessor}`),
  ];
  return {
    id: identity.id,
    library: config.id,
    group: root.id,
    typescript: {
      member,
      kind: "property",
      accessor,
      shape,
      source: symbol.source,
      display: symbol.display,
      documentation: symbol.hover,
    },
    host: { target: operation.target },
    lean: {
      declaration: operation.lean,
      namespace: leanName.namespace,
      name: leanName.name,
    },
    effect: {
      id: exception?.effect?.id ?? profile.effect.id,
      lean: exception?.effect?.lean ?? profile.effect.lean,
      provenance: exception?.effect === undefined
        ? typeProvenance("generation.abiProfile.effect", `default ${profile.effect.id} effect`)
        : typeProvenance("generation.exceptions", exception.reason),
    },
    receiver,
    arguments: arguments_,
    result,
    semantics: derivedSemantics(exception, null, semanticFacts),
    ...(exception?.activeEffect === undefined ? {} : { activeEffect: exception.activeEffect }),
    ...(exception === null ? {} : { exception: { reason: exception.reason } }),
  };
}

function selectedMethodShape(member, symbol, signature, source) {
  if (signature === undefined) {
    if (symbol.shape?.kind !== "function") {
      throw new Error(`${member} is overloaded and requires explicit overload selection`);
    }
    return {
      shape: symbol.shape,
      provenance: "unique TypeScript signature",
    };
  }
  if (!Number.isInteger(signature) || signature < 0 || symbol.shape?.kind !== "union") {
    throw new Error(`${member} policy selects overload ${signature}, but the descriptor is not overloaded`);
  }
  const shape = symbol.shape.options?.[signature];
  if (shape?.kind !== "function") {
    throw new Error(`${member} policy selects missing or non-function overload ${signature}`);
  }
  return { shape, provenance: `${source}=${signature}` };
}

function methodOperation(config, root, mapping, symbol, generation, profile, translate, { free = false, signature } = {}) {
  const member = mapping.typescript;
  if (mapping.targets?.length !== 1 || mapping.lean?.length !== 1) {
    throw new Error(`${member} generation requires exactly one host target and one Lean declaration`);
  }
  const target = mapping.targets[0];
  const operationId = target;
  const memberPolicy = generation.methodPolicies?.[member] ?? {};
  if (signature !== undefined && memberPolicy.signature !== undefined) {
    throw new Error(`${member} selects overloads in both its mapping and method policy`);
  }
  const policy = memberPolicy;
  const selectedSignature = signature ?? policy.signature;
  const signatureSource = signature === undefined ? "generation.methodPolicies.signature" : "roots.mappings.signatures";
  const { shape, provenance: signatureProvenance } = selectedMethodShape(member, symbol, selectedSignature, signatureSource);
  const forwarded = new Set(policy.forwardedOptionalParameters ?? []);
  const offered = new Set(policy.optionalParameters ?? []);
  const omittedRequired = new Set(policy.omittedRequiredParameters ?? []);
  const omittedRest = new Set(policy.omittedRestParameters ?? []);
  const fixedRest = policy.fixedRestParameters ?? {};
  const fixedArguments = policy.fixedArguments ?? {};
  const parameterRenames = policy.parameterRenames ?? {};
  const typeParameters = validateTypeParameters(
    policy.typeParameters,
    `${member} policy type parameters`,
  );
  const proofParameters = validateProofParameters(
    policy.proofParameters,
    typeParameters,
    `${member} policy proof parameters`,
  );
  const viewParameters = validateViewParameters(policy.viewParameters, typeParameters, `${member} policy view parameters`);
  const exception = exceptionFor(generation, operationId);
  if (policy.semantics !== undefined && exception !== null) {
    throw new Error(
      `${member} cannot classify semantics in both its method policy and operation exception`,
    );
  }
  // Optional parameters that are neither forwarded nor fixed are omitted from
  // the call, so the host applies its own default exactly as a shorter call
  // in JavaScript would.
  const omitted = new Set(shape.args
    .filter((argument) => argument.optional === true && argument.rest !== true &&
      !forwarded.has(argument.name) && !offered.has(argument.name) && !Object.hasOwn(fixedArguments, argument.name))
    .map((argument) => argument.name));
  for (const name of forwarded) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy forwards missing parameter ${name}`);
    if (argument.optional !== true || argument.rest === true) {
      throw new Error(`${member} policy must forward an optional non-rest parameter ${name}`);
    }
  }
  for (const name of offered) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy offers missing parameter ${name}`);
    if (argument.optional !== true || argument.rest === true || forwarded.has(name) ||
        Object.hasOwn(fixedArguments, name) || Object.hasOwn(parameterRenames, name)) {
      throw new Error(`${member} policy must offer a plain optional parameter ${name}`);
    }
  }
  for (const name of omittedRest) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy omits missing rest parameter ${name}`);
    if (argument.rest !== true) throw new Error(`${member} policy cannot rest-omit non-rest parameter ${name}`);
    if (fixedRest[name] !== undefined) {
      throw new Error(`${member} policy cannot both omit and fix rest parameter ${name}`);
    }
  }
  for (const name of omittedRequired) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy omits missing required parameter ${name}`);
    if (argument.optional === true || argument.rest === true) {
      throw new Error(`${member} policy cannot required-omit optional or rest parameter ${name}`);
    }
  }
  if (omittedRequired.size !== 0 && exception === null) {
    throw new Error(`${member} required parameter omission requires a justified generation exception`);
  }
  for (const [name, value] of Object.entries(fixedArguments)) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy fixes missing parameter ${name}`);
    if (argument.rest === true || argument.type?.kind !== "literal" ||
        !Object.is(argument.type.value, value)) {
      throw new Error(`${member} fixed argument ${name} does not match its TypeScript literal`);
    }
    if (omittedRequired.has(name) || forwarded.has(name)) {
      throw new Error(`${member} policy cannot both omit/forward and fix parameter ${name}`);
    }
  }
  if (Object.keys(fixedArguments).length !== 0 && exception === null) {
    throw new Error(`${member} fixed arguments require a justified generation exception`);
  }
  for (const name of Object.keys(fixedRest)) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy fixes missing rest parameter ${name}`);
    if (argument.rest !== true) throw new Error(`${member} policy cannot fix non-rest parameter ${name}`);
    if (argument.type?.kind !== "array") {
      throw new Error(`${member} fixed rest parameter ${name} must have an array element type`);
    }
  }
  for (const [name, renamed] of Object.entries(parameterRenames)) {
    const argument = shape.args.find((candidate) => candidate.name === name);
    if (argument === undefined) throw new Error(`${member} policy renames missing parameter ${name}`);
    if (argument.rest === true) {
      throw new Error(`${member} policy must name fixed rest binders in fixedRestParameters`);
    }
    if (omitted.has(name) || omittedRequired.has(name)) {
      throw new Error(`${member} policy cannot rename omitted parameter ${name}`);
    }
    if (Object.hasOwn(fixedArguments, name)) {
      throw new Error(`${member} policy cannot rename fixed parameter ${name}`);
    }
    leanBinderIdentifier(renamed, `${member} renamed parameter`);
  }
  const arguments_ = [];
  const knownParameters = new Set();
  const enumNames = new Set(generation.views?.stringEnums ?? []);
  function addArgument(name, typeShape, optional) {
    // A fixed set of strings is a Lean enum in the public function only.
    const choice = optional && typeShape.kind === "ref" && enumNames.has(typeShape.id) ? typeShape.id : undefined;
    if (choice !== undefined) typeShape = { kind: "primitive", name: "string" };
    if (knownParameters.has(name)) {
      throw new Error(`${member} generates duplicate parameter ${name}`);
    }
    knownParameters.add(name);
    const argument = modalityArgument(
      leanBinderIdentifier(name, `${member} parameter`),
      exception?.arguments?.[name]?.role ?? "argument",
      operationType(
        typeShape,
        exception?.arguments?.[name],
        translate,
        `${member} parameter ${name}`,
      ),
      profile.resource.argument,
      "generation.abiProfile.resource.argument",
      exception?.arguments?.[name] ?? null,
    );
    arguments_.push(optional ? optionalArgument(member, argument, choice, generation) : argument);
  }
  // An offered parameter can end the call, so only another offered parameter
  // can follow it. A fixed literal has no Lean binder for the planner to check.
  let omittedTrailingParameter = false;
  const requireNoOmissionBefore = (name) => {
    if (omittedTrailingParameter || (arguments_.at(-1)?.optional !== undefined && !offered.has(name))) {
      throw new Error(`${member} cannot omit an optional parameter before ${name}; forward the earlier optional parameters too`);
    }
  };
  for (const argument of shape.args) {
    if (argument.rest === true) {
      if (omittedRest.has(argument.name)) continue;
      const fixedNames = fixedRest[argument.name];
      if (fixedNames === undefined) {
        throw new Error(`${member} rest parameter ${argument.name} requires an explicit omission or fixed-arity policy`);
      }
      if (fixedNames.length !== 0) requireNoOmissionBefore(argument.name);
      for (const name of fixedNames) addArgument(name, argument.type.element);
      continue;
    }
    if (omittedRequired.has(argument.name)) continue;
    if (Object.hasOwn(fixedArguments, argument.name)) {
      requireNoOmissionBefore(argument.name);
      continue;
    }
    if (omitted.has(argument.name)) {
      omittedTrailingParameter = true;
      continue;
    }
    requireNoOmissionBefore(argument.name);
    let argumentType = argument.type;
    if (forwarded.has(argument.name)) {
      argumentType = argumentType.kind === "option"
        ? { ...argumentType, absence: argumentType.absence === "undefined" ? "undefined" : "nullish" }
        : { kind: "option", absence: "undefined", element: argumentType };
    }
    addArgument(parameterRenames[argument.name] ?? argument.name, argumentType, offered.has(argument.name));
  }
  for (const name of Object.keys(exception?.arguments ?? {})) {
    if (!knownParameters.has(name)) {
      throw new Error(`${operationId} exception references missing generated argument ${name}`);
    }
  }
  if (free && exception?.receiver !== undefined && exception.receiver.kind !== "none") {
    throw new Error(`${operationId} free-function receiver exception must select none`);
  }
  const receiver = free
    ? {
      kind: "none",
      provenance: {
        kind: typeProvenance("typescript.kind", "TypeScript free function has no receiver"),
      },
    }
    : receiverFor(
      member,
      { id: operationId },
      generation,
      profile,
      exception,
      mapping.receiverName,
    );
  const leanName = operationName({ lean: mapping.lean[0] }, generation.namespace);
  const result = resultFor(
    operationType(shape.result, exception?.result, translate, `${member} result`),
    profile,
    exception,
  );
  if (policy.discardResult !== undefined &&
      (policy.discardResult !== true || shape.result.kind !== "primitive" || shape.result.name !== "void")) {
    throw new Error(`${member} can only discard a result that TypeScript declares void`);
  }
  if (policy.discardResult && (result.lean !== "Unit" || result.modalities.representation !== "immediate")) {
    throw new Error(`${member} discards its result, so its Lean result must be an immediate Unit, not ${result.lean} (${result.modalities.representation})`);
  }
  const semanticFacts = [
    ...receiverPolicyFacts(member, generation, profile, { free }),
    ...shape.args.flatMap((argument) =>
      typePolicyFacts(argument.type, generation, `${member} argument ${argument.name}`)),
    ...typePolicyFacts(shape.result, generation, `${member} result`),
  ];
  if (policy.hostTargets !== undefined && offered.size === 0) {
    throw new Error(`${member} policy names host targets without optional parameters`);
  }
  return {
    id: operationId,
    ...(policy.hostTargets === undefined ? {} : { hostTargets: policy.hostTargets }),
    library: config.id,
    group: root.id,
    typescript: {
      member,
      kind: "method",
      shape,
      source: symbol.source,
      display: symbol.display,
      documentation: symbol.hover,
      signaturePolicy: {
        selection: selectedSignature ?? "unique",
        omittedOptionalParameters: [...omitted],
        forwardedOptionalParameters: [...forwarded],
        omittedRequiredParameters: [...omittedRequired],
        omittedRestParameters: [...omittedRest],
        fixedRestParameters: structuredClone(fixedRest),
        fixedArguments: structuredClone(fixedArguments),
        ...(policy.discardResult === undefined ? {} : { discardResult: true }),
        parameterRenames: structuredClone(parameterRenames),
        typeParameters: [...typeParameters],
        proofParameters: [...proofParameters],
        provenance: signatureProvenance,
      },
    },
    host: { target },
    typeParameters,
    viewParameters,
    proofParameters,
    lean: {
      declaration: mapping.lean[0],
      namespace: leanName.namespace,
      name: leanName.name,
      visibility: policy.visibility ?? "public",
    },
    effect: {
      id: exception?.effect?.id ?? profile.effect.id,
      lean: exception?.effect?.lean ?? profile.effect.lean,
      provenance: exception?.effect === undefined
        ? typeProvenance("generation.abiProfile.effect", `default ${profile.effect.id} effect`)
        : typeProvenance("generation.exceptions", exception.reason),
    },
    receiver,
    arguments: arguments_,
    result,
    semantics: derivedSemantics(exception, policy, semanticFacts),
    ...(exception?.activeEffect === undefined ? {} : { activeEffect: exception.activeEffect }),
    ...(exception === null ? {} : { exception: { reason: exception.reason } }),
  };
}

function functionOperation(config, root, mapping, symbol, generation, profile, translate) {
  const operation = methodOperation(
    config,
    root,
    mapping,
    symbol,
    generation,
    profile,
    translate,
    { free: true },
  );
  return {
    ...operation,
    typescript: { ...operation.typescript, kind: "function" },
  };
}

export function buildGeneratedOperations(config, generation, descriptorsByRoot) {
  const profile = validateGenerationProfile(generation, `${config.id} generation`);
  const generatedMembers = new Set(generation.members);
  const mappings = new Map();
  for (const root of config.roots) {
    for (const mapping of root.mappings ?? []) {
      if (!generatedMembers.has(mapping.typescript)) continue;
      if (mappings.has(mapping.typescript)) {
        throw new Error(`generated member ${mapping.typescript} is mapped by more than one API group`);
      }
      mappings.set(mapping.typescript, { root, mapping });
    }
  }
  const symbolsByRoot = new Map([...descriptorsByRoot].map(([id, descriptor]) => [
    id,
    new Map(descriptor.symbols.map((symbol) => [symbol.id, symbol])),
  ]));
  const operations = [];
  for (const member of [...generation.members].sort()) {
    const entry = mappings.get(member);
    if (entry === undefined) throw new Error(`generated member ${member} has no reviewed mapping`);
    const descriptor = descriptorsByRoot.get(entry.root.id);
    if (descriptor === undefined) {
      throw new Error(`generated member ${member} has no TypeScript descriptor`);
    }
    const symbols = symbolsByRoot.get(entry.root.id);
    const symbol = symbols.get(member);
    const translate = (shape, context) => translateType(shape, generation, profile, context, symbols);
    if (entry.mapping.accessors === undefined) {
      const { mapping } = entry;
      if (mapping.signatures !== undefined) {
        if (symbol?.kind !== "method" || symbol.optional === true ||
            mapping.signatures.length !== mapping.targets.length ||
            mapping.signatures.length !== mapping.lean?.length) {
          throw new Error(`${member} needs one method target and Lean declaration per mapped signature`);
        }
        for (const [index, signature] of mapping.signatures.entries()) {
          operations.push(methodOperation(config, entry.root, {
            ...mapping, targets: [mapping.targets[index]], lean: [mapping.lean[index]],
          }, symbol, generation, profile, translate, { signature }));
        }
        continue;
      }
      if (symbol?.kind === "method") {
        if (symbol.optional === true) {
          throw new Error(`${member} is optional; optional method generation is not supported yet`);
        }
        operations.push(methodOperation(
          config,
          entry.root,
          entry.mapping,
          symbol,
          generation,
          profile,
          translate,
        ));
      } else if (symbol?.kind === "function") {
        operations.push(functionOperation(
          config,
          entry.root,
          entry.mapping,
          symbol,
          generation,
          profile,
          translate,
        ));
      } else {
        throw new Error(`${member} is not a TypeScript method or function`);
      }
      continue;
    }
    if (symbol?.kind !== "property") throw new Error(`${member} is not a TypeScript property`);
    if (generation.methodPolicies?.[member]?.visibility !== undefined) {
      throw new Error(`${member} property visibility is not supported by method policies`);
    }
    if (symbol.optional === true) {
      throw new Error(`${member} is optional; optional property generation is not supported yet`);
    }
    for (const accessor of ["get", "set"]) {
      const operation = entry.mapping.accessors[accessor];
      const accessorType = symbol.accessors?.[accessor];
      if (accessorType !== undefined && operation === undefined) {
        throw new Error(`${member} ${accessor} is part of the TypeScript surface but has no generated binding`);
      }
      if (accessorType === undefined && operation !== undefined && operation.missing !== true) {
        throw new Error(`${member} maps a ${accessor} operation absent from the TypeScript surface`);
      }
      if (operation === undefined || operation.missing === true) continue;
      operations.push(propertyOperation(
        config,
        entry.root,
        entry.mapping,
        symbol,
        accessor,
        operation,
        generation,
        profile,
        translate,
      ));
    }
  }
  const operationIds = new Set(operations.map((operation) => operation.id));
  for (const id of Object.keys(generation.exceptions ?? {})) {
    if (!operationIds.has(id)) throw new Error(`generation exception ${id} matches no generated operation`);
  }
  const groups = new Set(config.roots.map((root) => root.id));
  const rootsById = new Map(config.roots.map((root) => [root.id, root]));
  const targets = new Set(operations.map((operation) => operation.host.target));
  for (const protocol of [...(generation.protocolOperations ?? []), ...castProtocols(config, generation)]) {
    validateVisibility(protocol.visibility, `generated protocol ${protocol.id}`);
    if (!groups.has(protocol.group)) {
      throw new Error(`generated protocol ${protocol.id} references unknown API group ${protocol.group}`);
    }
    if (operationIds.has(protocol.id)) throw new Error(`generated operation id ${protocol.id} is repeated`);
    if (targets.has(protocol.target)) throw new Error(`generated host target ${protocol.target} is repeated`);
    if (protocol.activeEffect !== undefined) {
      validateActiveEffect(protocol.activeEffect, `generated protocol ${protocol.id}`);
    }
    const root = rootsById.get(protocol.group);
    const relation = protocol.upstreamRelation;
    if (root.upstream.kind === "internal" && relation.kind !== "vir-owned") {
      throw new Error(`generated protocol ${protocol.id} in an internal group must be classified vir-owned`);
    }
    if (root.upstream.kind === "local" && relation.kind !== "local-contract") {
      throw new Error(`generated protocol ${protocol.id} in a local group must be classified local-contract`);
    }
    if (root.upstream.kind === "typescript" && relation.kind === "local-contract") {
      throw new Error(`generated protocol ${protocol.id} in a TypeScript group cannot be classified local-contract`);
    }
    if (relation.kind === "local-contract") {
      const symbols = symbolsByRoot.get(protocol.group);
      if (!symbols?.has(relation.member)) {
        throw new Error(`generated protocol ${protocol.id} references missing local contract member ${relation.member}`);
      }
    }
    if (relation.kind === "upstream-adapter") {
      if (relation.semantics !== undefined) {
        validateUpstreamSemantics(
          relation.semantics,
          `generated protocol ${protocol.id}`,
        );
      }
      if (root.upstream.kind !== "typescript") {
        throw new Error(`generated protocol ${protocol.id} can only adapt a TypeScript upstream member`);
      }
      const symbols = symbolsByRoot.get(protocol.group);
      if (!symbols?.has(relation.member)) {
        throw new Error(`generated protocol ${protocol.id} adapts missing TypeScript member ${relation.member}`);
      }
      const symbol = symbols.get(relation.member);
      if (relation.accessor !== undefined && symbol.kind !== "property") {
        throw new Error(`generated protocol ${protocol.id} classifies an accessor for non-property ${relation.member}`);
      }
      if (relation.accessor !== undefined && symbol.accessors?.[relation.accessor] === undefined) {
        throw new Error(`generated protocol ${protocol.id} classifies missing ${relation.accessor} accessor ${relation.member}`);
      }
    }
    const typeParameters = validateTypeParameters(
      protocol.typeParameters,
      `generated protocol ${protocol.id} type parameters`,
    );
    const proofParameters = validateProofParameters(
      protocol.proofParameters,
      typeParameters,
      `generated protocol ${protocol.id} proof parameters`,
    );
    const viewParameters = validateViewParameters(protocol.viewParameters, typeParameters, `generated protocol ${protocol.id} view parameters`);
    validateJsValueTypeRelationships(protocol, symbolsByRoot.get(protocol.group));
    const args = protocol.arguments.map((argument) => {
      const type = overriddenType(
        argument.type,
        `${protocol.id} argument ${argument.name}`,
        "generation.protocolOperations",
      );
      const modal = modalityArgument(
        leanBinderIdentifier(argument.name, `${protocol.id} argument`),
        argument.role ?? "argument",
        type,
        profile.resource.argument,
        "generation.abiProfile.resource.argument",
        argument.passing === undefined && argument.retention === undefined
          ? null
          : {
            ...(argument.passing === undefined ? {} : { passing: argument.passing }),
            ...(argument.retention === undefined ? {} : { retention: argument.retention }),
          },
        "generation.protocolOperations",
      );
      if (argument.optional === undefined) return modal;
      return optionalArgument(protocol.id, modal, argument.optional.enum, generation);
    });
    if (args.some((argument) => argument.optional !== undefined)) {
      if (protocol.access?.spreadLast === true) throw new Error(`${protocol.id} cannot spread an optional argument`);
      if (["method", "get", "brand"].includes(protocol.access?.kind) && args[0].optional !== undefined) {
        throw new Error(`${protocol.id} cannot have an optional receiver`);
      }
    } else if (protocol.hostTargets !== undefined) {
      throw new Error(`${protocol.id} names host targets without optional parameters`);
    }
    if (protocol.access !== undefined) validateProtocolAccess(protocol, args);
    const resultType = overriddenType(
      protocol.result.type,
      `${protocol.id} result`,
      "generation.protocolOperations",
    );
    const result = resultFor(
      resultType,
      profile,
      protocol.result.ownership === undefined
        ? null
        : { result: { ownership: protocol.result.ownership } },
      "generation.protocolOperations",
    );
    const leanName = operationName({ lean: protocol.lean }, generation.namespace);
    operations.push({
      id: protocol.id,
      ...(protocol.hostTargets === undefined ? {} : { hostTargets: protocol.hostTargets }),
      library: config.id,
      group: protocol.group,
      typescript: {
        member: protocol.id,
        kind: "protocol",
        display: protocol.id,
        documentation: protocol.documentation ?? protocol.reason,
        source: null,
      },
      protocol: {
        reason: protocol.reason,
        upstreamRelation: structuredClone(protocol.upstreamRelation),
      },
      host: { target: protocol.target, marker: protocol.marker },
      lean: {
        declaration: protocol.lean,
        namespace: leanName.namespace,
        name: leanName.name,
        visibility: protocol.visibility ?? "public",
      },
      effect: {
        ...protocol.effect,
        provenance: typeProvenance("generation.protocolOperations.effect", "explicit protocol effect"),
      },
      typeParameters,
      viewParameters,
      proofParameters,
      receiver: {
        kind: "none",
        provenance: {
          kind: typeProvenance("generation.protocolOperations", "protocol arguments are explicit"),
        },
      },
      arguments: args,
      result,
      semantics: protocolSemantics(protocol),
      ...(protocol.activeEffect === undefined ? {} : { activeEffect: protocol.activeEffect }),
      ...(protocol.access === undefined ? {} : { access: structuredClone(protocol.access) }),
      ...(protocol.cast === undefined ? {} : { cast: structuredClone(protocol.cast) }),
    });
    operationIds.add(protocol.id);
    targets.add(protocol.target);
  }
  attachThrows(operations, generation);
  return planHostCalls(operations);
}

// Attaches the known failures that `generation.throws` documents to their
// operation records.
export function attachThrows(operations, generation) {
  if (generation.throws === undefined) return;
  if (!object(generation.throws)) throw new Error("generation.throws must be an object");
  const byTarget = new Map(operations.map((operation) => [operation.host.target, operation]));
  for (const [target, entry] of Object.entries(generation.throws)) {
    const context = `generation.throws ${target}`;
    const operation = byTarget.get(target);
    if (operation === undefined) throw new Error(`${context} names no generated operation`);
    if (operation.access?.kind === "brand") throw new Error(`${context} documents a cast, which never throws`);
    if (!isEffectfulInterfaceEffect(operation.effect?.id)) {
      throw new Error(`${context} has effect ${operation.effect?.id}, whose throw Lean cannot catch`);
    }
    if (!object(entry)) throw new Error(`${context} must be an object`);
    validateKeys(entry, ["failure", "names"], context);
    if (!nonemptyString(entry.failure?.trim?.())) throw new Error(`${context} must describe its failure`);
    if (!Array.isArray(entry.names) || entry.names.length === 0 ||
        !entry.names.every((name) => /^[A-Z][A-Za-z]*$/u.test(name)) ||
        new Set(entry.names).size !== entry.names.length) {
      throw new Error(`${context} names must list distinct error names`);
    }
    operation.throws = { failure: entry.failure, names: [...entry.names] };
  }
}

// A declared access becomes a generated provider that passes its arguments
// through unchanged, so it can neither retain nor own them, and it must name
// the same upstream member the protocol claims to adapt.
function validateProtocolAccess(protocol, args) {
  const access = protocol.access;
  const label = `generated protocol ${protocol.id} access`;
  if (protocol.marker !== "vir_js") throw new Error(`${label} requires the vir_js marker`);
  if (protocol.activeEffect !== undefined) throw new Error(`${label} cannot have an active effect`);
  const relation = protocol.upstreamRelation;
  if (relation.kind === "local-contract" ||
      (relation.kind === "upstream-adapter" && relation.semantics !== undefined &&
        relation.semantics !== "preserving")) {
    throw new Error(`${label} requires a preserving upstream adapter or a VIR-owned protocol`);
  }
  for (const argument of args) {
    if (argument.modalities.retention !== "call") {
      throw new Error(`${label} cannot forward ${argument.name} with retention ${argument.modalities.retention}`);
    }
  }
  if (access.kind === "brand" && (args.length !== 1 || relation.kind !== "vir-owned")) {
    throw new Error(`${label} brand check takes one value and must be VIR-owned`);
  }
  const needsReceiver = access.kind === "method" || access.kind === "get";
  if (needsReceiver && args.length === 0) throw new Error(`${label} needs a receiver argument`);
  if (access.kind === "get" && args.length !== 1) throw new Error(`${label} getter takes only a receiver`);
  if (access.kind === "global" && args.length !== 0) throw new Error(`${label} global read takes no arguments`);
  if (access.spreadLast && args.length < 2) throw new Error(`${label} has no argument to spread`);
  if (relation.kind !== "upstream-adapter") return;
  const upstream = relation.member;
  const named = {
    method: access.member,
    get: access.member,
    new: access.constructor,
    static: `${access.owner}.${access.member}`,
    global: access.name,
    "call-global": access.name,
  }[access.kind];
  const dot = upstream.lastIndexOf(".");
  const matches = access.kind === "static"
    ? upstream === named || upstream === access.owner
    : (access.kind === "method" || access.kind === "get") && dot < 0
      ? true
      : upstream.slice(dot + 1) === named;
  if (!matches) throw new Error(`${label} names ${named}, not upstream member ${upstream}`);
}

// Lower-cases a type name's leading acronym as a whole, so `URL`, `HTMLElement`
// and `UIEvent` name their receivers `url`, `htmlElement` and `uiEvent`. The
// last capital of an acronym stays when it starts the next word.
export function receiverBinderName(typeName) {
  const capitals = /^[A-Z]*/u.exec(typeName)[0].length;
  const nextWord = capitals > 1 && /[a-z]/u.test(typeName[capitals] ?? "");
  const cut = nextWord ? capitals - 1 : capitals;
  return typeName.slice(0, cut).toLowerCase() + typeName.slice(cut);
}
