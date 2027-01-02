/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { basename, relative, resolve } from "node:path";

import { repositoryRoot } from "../repository-paths.mjs";
import { discoverBindingConfigPaths, generatedFamilyPath, loadBindingConfig } from "./binding-config.mjs";
import {
  buildGeneratedOperations,
  validateGenerationProfile,
} from "./binding-modalities.mjs";
import { leanBinderIdentifier, validateLeanIdentifier } from "./lean-syntax.mjs";
import { checkAncestorMethods, planNominalViews, readHierarchy, renderNominalViews } from "./nominal-views.mjs";
import { planObjectTypes, renderObjectTypes } from "./object-types.mjs";
import { optionalWrapper } from "./optional-parameters.mjs";
import { renderProviderForwards } from "./provider-forwards.mjs";
import { generateDescriptorFile } from "./typescript-descriptors.mjs";
import { emitGeneratedFile, requiredValue } from "./tool-utils.mjs";

export { leanType } from "./binding-modalities.mjs";

function usage() {
  console.log(`usage: node scripts/bindings/generate-lean-bindings.mjs (--config FILE ... | --config-dir DIR) [--check]

Generate Lean host declarations from TypeScript declarations and binding policy.

Options:
  --config FILE  Binding-library configuration containing a generation block; repeatable.
  --config-dir DIR  Recursively generate every *.bindings.json manifest under DIR.
  --check        Reject a missing or stale generated Lean file.
  -h, --help     Show this help.
`);
}

function parseArgs(argv) {
  const configs = [];
  const configDirs = [];
  let check = false;
  for (let index = 0; index < argv.length; index += 1) {
    const option = argv[index];
    if (option === "-h" || option === "--help") {
      usage();
      return null;
    } else if (option === "--config") {
      configs.push(resolve(repositoryRoot, requiredValue(argv, ++index, option)));
    } else if (option === "--config-dir") {
      configDirs.push(resolve(repositoryRoot, requiredValue(argv, ++index, option)));
    } else if (option === "--check") {
      check = true;
    } else {
      throw new Error(`unknown option ${option}`);
    }
  }
  if (configs.length === 0 && configDirs.length === 0) {
    throw new Error("--config or --config-dir is required");
  }
  if (new Set(configs).size !== configs.length) throw new Error("--config repeats a file");
  return { configs, configDirs, check };
}

function validateGenerationConfig(config, configPath) {
  const label = relative(repositoryRoot, configPath);
  const generation = config?.generation;
  if (generation === undefined) {
    throw new Error(`${label} does not define a valid Lean generation block`);
  }
  validateGenerationProfile(generation, `${label} generation`);
  if (new Set(generation.members).size !== generation.members.length) {
    throw new Error(`${label} repeats a generated TypeScript member`);
  }
  for (const name of generation.namespace.split(".")) {
    validateLeanIdentifier(name, `${label} generation namespace`);
  }
  for (const imported of generation.imports) {
    for (const name of imported.split(".")) {
      validateLeanIdentifier(name, `${label} generated import`);
    }
  }
  return generation;
}

function renderSignature(name, typeParameters, proofParameters, args, effect, result, prefix) {
  const effectResult = (effect === "pure" ? "" : `${effect} `) + (result === "Unit" ? result : `(${result})`);
  const binders = [
    ...typeParameters.map((parameter) => `    {${parameter} : Type}`),
    ...proofParameters.map((parameter) => `    [${parameter}]`),
    ...args.map((arg) =>
      `    (${arg.name} : ${arg.modalities.passing === "borrowed" ? "@& " : ""}${arg.type})`),
  ];
  if (binders.length === 0) return `${prefix}${name} : ${effectResult}`;
  return `${prefix}${name}\n${binders.join("\n")} :\n    ${effectResult}`;
}

const viewCast = "Lean.Vir.JsHandleView.unsafeCast";

// Only the checked Lean wrapper sees computational view dictionaries. The
// raw import binds the same operation on monomorphic JavaScript resources.
function viewBridge(operation, args, marker) {
  const views = new Set(operation.viewParameters);
  const needed = new Set();
  const need = (type) => { if (views.has(type)) needed.add(type); };
  const erase = (type) => type.replace(/[\p{L}_][\p{L}\p{N}_'.]*/gu,
    (name) => views.has(name) ? "Lean.Vir.Js.Any" : name);
  const rawArgs = args.map((arg) => ({ ...arg, type: erase(arg.type) }));
  const rawResult = erase(operation.result.lean);
  const bodyArgs = args.map((arg, index) => {
    if (arg.type === rawArgs[index].type) return arg.name;
    switch (arg.modalities.representation) {
      case "js-resource":
        need(arg.type);
        return `(${viewCast} ${arg.name})`;
      case "lean-owned": {
        const element = arg.type.match(/^_root_\.Array (\S+)$/u)?.[1];
        if (views.has(element)) {
          need(element);
          return `(${arg.name}.map ${viewCast})`;
        }
        break;
      }
      case "callback": {
        // Configured callback bridges have flat argument views and a RuntimeM
        // result. There is no conversion of native function objects here.
        const parts = arg.type.split(" → ");
        const output = parts.pop();
        if (!output.startsWith("RuntimeM ")) break;
        parts.forEach(need);
        need(output.slice("RuntimeM ".length));
        const names = parts.map((_, i) => `input${i}`);
        const inputs = names.map((name, i) => erase(parts[i]) === parts[i] ? name : `(${viewCast} ${name})`);
        const invocation = [arg.name, ...inputs].join(" ");
        const body = erase(output) === output ? invocation : `do\n      return ${viewCast} (← ${invocation})`;
        return names.length ? `(fun ${names.join(" ")} => ${body})` : `(${body})`;
      }
    }
    throw new Error(`${operation.id} cannot bridge view argument ${arg.type}`);
  });
  if (rawResult !== operation.result.lean && operation.result.modalities.representation !== "js-resource")
    throw new Error(`${operation.id} cannot bridge view result ${operation.result.lean}`);
  const effect = operation.effect.lean;
  const typeParameters = operation.typeParameters;
  const rawName = `${operation.lean.name}Raw`;
  need(operation.result.lean);
  const raw = renderSignature(rawName, typeParameters.filter((type) => !views.has(type)), [],
    rawArgs, effect, rawResult, "private opaque ");
  const wrapper = renderSignature(operation.lean.name, typeParameters,
    [...typeParameters.filter((view) => needed.has(view)).map((view) => `Lean.Vir.JsHandleView ${view}`),
      ...operation.proofParameters],
    args, effect, operation.result.lean,
    operation.lean.visibility === "private" ? "private def " : "def ");
  const call = [rawName, ...bodyArgs].join(" ");
  const body = rawResult === operation.result.lean ? call : `do\n  return ${viewCast} (← ${call})`;
  return {
    raw: `@[${marker} "${operation.host.target}"]\n${raw}\n\n`,
    declaration: `@[inline]\n${wrapper} :=\n  ${body}`,
  };
}

// One public function over a raw import for each number of arguments.
function optionalBridge(operation, args, marker) {
  if (operation.viewParameters?.length) throw new Error(`${operation.id} cannot have both view and optional parameters`);
  const { binders, body } = optionalWrapper(operation, args);
  const signature = (name, callArgs, prefix) => renderSignature(name, operation.typeParameters ?? [],
    operation.proofParameters ?? [], callArgs, operation.effect.lean, operation.result.lean, prefix);
  const receiver = args.slice(0, args.length - operation.arguments.length);
  return {
    raw: operation.calls.map((call) => `@[${marker} "${call.target}"]\n` +
      `${signature(call.rawName, [...receiver, ...call.arguments], "private opaque ")}\n\n`).join(""),
    declaration: `@[inline]\n${signature(operation.lean.name, binders,
      operation.lean.visibility === "private" ? "private def " : "def ")} := ${body}`,
  };
}

function sourceReference(source) {
  if (!source?.url) return source?.path ?? "the configured TypeScript declarations";
  return `${source.url}#L${source.startLine}`;
}

function modalityLabel(argument) {
  const modalities = argument.modalities;
  return `${argument.name} ${modalities.representation}/${modalities.passing}/${modalities.retention}`;
}

function operationModalities(operation, profile) {
  const receiver = operation.receiver.kind === "none"
    ? "receiver none"
    : operation.receiver.kind === "global"
      ? `receiver global (${operation.receiver.typescriptType})`
      : modalityLabel(operation.receiver.argument);
  const arguments_ = operation.arguments.map(modalityLabel);
  const result = `result ${operation.result.modalities.representation}/${operation.result.modalities.ownership}`;
  return `ABI profile \`${profile.id}\` (bridge-handle retention): ${[receiver, ...arguments_, result].join("; ")}.`;
}

function leanDocText(value) {
  return String(value ?? "").replaceAll("-/", "- /").trim();
}

function semanticSubject(operation) {
  const upstream = operation.protocol?.upstreamRelation.member;
  if (upstream !== undefined) return `TypeScript \`${upstream}\``;
  if (operation.typescript.kind !== "protocol") {
    return `TypeScript \`${operation.typescript.member}\``;
  }
  return `unclassified VIR protocol \`${operation.typescript.member}\``;
}

function semanticDocumentation(operation, operationLabel) {
  const relation = operation.semantics.relation;
  const subject = semanticSubject(operation);
  if (relation === "changing") {
    return {
      headline: `Generated explicit ${operationLabel} semantic adapter for ${subject}.`,
      note: `Adapter policy: ${leanDocText(operation.semantics.detail)}`,
    };
  }
  if (relation === "unreviewed") {
    return {
      headline: `Generated ${operationLabel} boundary for ${subject}, awaiting semantic review.`,
      note: `Semantic review required: ${leanDocText(operation.semantics.detail)}`,
    };
  }
  if (operation.semantics.evidence === "reviewed-method-policy") {
    return { note: `Call policy: ${leanDocText(operation.semantics.detail)}` };
  }
  if (operation.exception !== undefined) {
    return { note: `Specialization policy: ${leanDocText(operation.semantics.detail)}` };
  }
  return null;
}

// TypeScript text for a declaration shape, or null for a kind not printed here.
function typeScriptText(shape) {
  switch (shape?.kind) {
    case "primitive":
    case "opaque":
      return shape.name;
    case "literal":
      return JSON.stringify(shape.value);
    case "ref": {
      const args = (shape.args ?? []).map(typeScriptText);
      if (args.includes(null)) return null;
      return args.length === 0 ? shape.id : `${shape.id}<${args.join(", ")}>`;
    }
    case "array": {
      const element = typeScriptText(shape.element);
      if (element === null) return null;
      return shape.element.kind === "union" ? `(${element})[]` : `${element}[]`;
    }
    case "option": {
      const element = typeScriptText(shape.element);
      const absence = { null: "null", undefined: "undefined", nullish: "null | undefined" }[shape.absence ?? "null"];
      return element === null || absence === undefined ? null : `${element} | ${absence}`;
    }
    case "union": {
      const options = shape.options.map(typeScriptText);
      return options.includes(null) ? null : options.join(" | ");
    }
  }
  return null;
}

// Names the optional parameters the call leaves out, so a reader of the Lean
// declaration sees what the JavaScript member also accepts.
function omissionNote(operation) {
  const omitted = operation.typescript.signaturePolicy?.omittedOptionalParameters ?? [];
  if (omitted.length === 0) return "";
  const parameters = omitted.map((name) => {
    const type = typeScriptText(operation.typescript.shape?.args?.find((argument) => argument.name === name)?.type);
    return type === null ? `\`${name}?\`` : `\`${name}?: ${leanDocText(type)}\``;
  });
  const list = parameters.length === 1
    ? parameters[0]
    : `${parameters.slice(0, -1).join(", ")} and ${parameters.at(-1)}`;
  return parameters.length === 1
    ? `Leaves out the optional ${list}, so JavaScript applies its default.`
    : `Leaves out the optional ${list}, so JavaScript applies their defaults.`;
}

// Names the failures that `generation.throws` documents.
function throwsNote(operation) {
  return operation.throws === undefined ? "" : `Throws ${leanDocText(operation.throws.failure)}.`;
}

function renderOperation(operation, profile, compact) {
  const args = [
    ...(operation.receiver.kind === "argument" ? [operation.receiver.argument] : []),
    ...operation.arguments,
  ];
  const source = sourceReference(operation.typescript.source);
  const specialized = operation.exception !== undefined;
  const operationLabel = operation.typescript.kind === "method"
    ? "method"
    : operation.typescript.kind === "function"
      ? "function"
      : operation.typescript.kind === "protocol"
        ? "protocol operation"
      : operation.typescript.accessor === "get" ? "getter" : "setter";
  const semanticDoc = semanticDocumentation(operation, operationLabel);
  const upstreamDocumentation = leanDocText(operation.typescript.documentation);
  const distinctUpstreamDocumentation = upstreamDocumentation ===
      leanDocText(operation.semantics.detail) && semanticDoc?.note !== undefined
    ? ""
    : upstreamDocumentation;
  const publicDocumentation = leanDocText([
    semanticDoc?.headline ?? (operation.typescript.kind === "protocol"
      ? `Generated binding for reviewed VIR protocol \`${operation.typescript.member}\`.`
      : operation.semantics.evidence === "reviewed-method-policy"
        ? `Generated reviewed ${operationLabel} call policy for TypeScript \`${operation.typescript.member}\`.`
      : specialized
        ? `Generated reviewed ${operationLabel} specialization of TypeScript \`${operation.typescript.member}\`.`
        : `Faithful generated ${operationLabel} binding for TypeScript \`${operation.typescript.member}\`.`),
    distinctUpstreamDocumentation,
    semanticDoc?.note,
    omissionNote(operation),
    throwsNote(operation),
    operation.typescript.kind === "protocol"
      ? "Binding contract: `generation.protocolOperations`."
      : `Upstream declaration: ${source}`,
  ].filter(Boolean).join("\n\n"));
  const marker = operation.host.marker ?? "vir_js";
  const typeParameters = operation.typeParameters ?? [];
  const proofParameters = operation.proofParameters ?? [];
  const declarationPrefix = operation.lean.visibility === "private" ? "private opaque " : "opaque ";
  const declaration = operation.calls !== undefined
    ? optionalBridge(operation, args, marker)
    : operation.viewParameters?.length
    ? viewBridge(operation, args, marker)
    : {
      // Lean needs a pure result type to have a value, which is not an instance for JavaScript views.
      raw: operation.effect.lean === "pure" ? `attribute [local instance] ${operation.result.lean}.nonempty in\n` : "",
      declaration: `@[${marker} "${operation.host.target}"]\n${renderSignature(operation.lean.name, typeParameters, proofParameters, args, operation.effect.lean, operation.result.lean, declarationPrefix)}`,
    };
  const summary = [
    semanticDoc?.note ?? (operation.protocol !== undefined && operation.calls !== undefined ? leanDocText(operation.protocol.reason) : undefined) ?? `Native ${operationLabel} \`${operation.typescript.member}\`.`,
    omissionNote(operation),
    throwsNote(operation),
  ].filter(Boolean).join(" ");
  const link = operation.typescript.kind === "protocol" ? "" : ` [TypeScript](${source}).`;
  const documentation = compact
    ? `/-- ${summary}${link} -/`
    : `/--\n${publicDocumentation}\n\n${operationModalities(operation, profile)}\n\nThis declaration is generated; edit ${operation.typescript.kind === "protocol" ? "the binding configuration" : "the TypeScript source or binding configuration"}.\n-/`;
  return {
    namespace: operation.lean.namespace,
    text: `${declaration.raw}${documentation}\n${declaration.declaration}${castInstance(operation)}`,
  };
}

// A branded view's checked downcast, reached by `x.as? View` or `Js.cast? v`.
function castInstance(operation) {
  if (operation.cast === undefined) return "";
  const { view, expected } = operation.cast;
  return `

/-- Checks the native \`${expected}\` brand; the result keeps the exact JavaScript value. -/
@[no_expose] instance : Lean.Vir.Js.Cast ${operation.effect.lean} ${view} :=
  Lean.Vir.Js.Cast.ofPredicate "${expected}" ${operation.lean.name}`;
}

function renderNumericConstants(config, generation, descriptorsByRoot) {
  const declarations = [];
  for (const interfaceName of generation.numericConstantInterfaces ?? []) {
    const namespace = validateLeanIdentifier(interfaceName, "numeric constant interface");
    const roots = config.roots.filter((root) => root.upstream?.roots?.includes(interfaceName));
    if (roots.length !== 1) {
      throw new Error(`${interfaceName} numeric constants require one configured interface root`);
    }
    const symbols = descriptorsByRoot.get(roots[0].id)?.symbols ?? [];
    if (!symbols.some((symbol) => symbol.id === interfaceName && symbol.kind === "interface")) {
      throw new Error(`${interfaceName} numeric constants require a TypeScript interface descriptor`);
    }
    const constants = symbols.filter((symbol) => symbol.surfaceRoot === interfaceName &&
      symbol.readonlyNumericLiteral === true);
    if (constants.length === 0) {
      throw new Error(`${interfaceName} has no readonly numeric constants`);
    }
    const definitions = constants.map(({ id, shape, originalId }) => {
      const name = leanBinderIdentifier(id.slice(interfaceName.length + 1), id);
      if (!Number.isFinite(shape.value)) throw new Error(`${id} is not a finite Float literal`);
      const literal = Object.is(shape.value, -0) ? "-0.0" : String(shape.value);
      return `/-- TypeScript \`${originalId ?? id}\`. -/\n@[inline] def ${name} : Float := ${literal}`;
    });
    declarations.push({ namespace, group: roots[0].id, text: definitions.join("\n") });
  }
  return declarations;
}

export function renderLeanOperations(generation, operations, constants = [], compact = false) {
  const declarations = [
    ...constants,
    ...operations.map((operation) => renderOperation(operation, generation.abiProfile, compact)),
  ];
  const byNamespace = new Map();
  for (const declaration of declarations) {
    const entries = byNamespace.get(declaration.namespace) ?? [];
    entries.push(declaration.text);
    byNamespace.set(declaration.namespace, entries);
  }
  const bodies = [...byNamespace.entries()].sort(([left], [right]) => left.localeCompare(right))
    .map(([namespace, entries]) =>
      `namespace ${namespace}\n\n${entries.join("\n\n")}\n\nend ${namespace}`)
    .join("\n\n");
  return renderLeanModule(generation.imports, generation.namespace, bodies);
}

// `js_object` runs code while Lean compiles the module, which needs `meta` imports.
function renderLeanModule(imports, namespace, body, metaImports = []) {
  const declarations = [...[...imports].sort().map(name => `public import ${name}`), ...metaImports].join("\n");
  return `/-\nCopyright (c) 2026 Lean FRO LLC. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthor: Emilio J. Gallego Arias\n-/\n\n-- Generated by scripts/bindings/generate-lean-bindings.mjs. Do not edit.\n\nmodule\n\n${declarations}\n${namespace === undefined ? "" : `\npublic section\n\nnamespace ${namespace}\n\n${body}\n\nend ${namespace}\n`}`;
}

function renderFamilies(generation, operations, constants) {
  const byGroup = new Map();
  for (const [family, groups] of Object.entries(generation.families)) {
    validateLeanIdentifier(family, "binding module family");
    for (const group of groups) {
      if (byGroup.has(group)) throw new Error(`binding group ${group} belongs to multiple families`);
      byGroup.set(group, family);
    }
  }
  const familyFor = ({ group }) => {
    const family = byGroup.get(group);
    if (family === undefined) throw new Error(`binding group ${group} has no generated family`);
    return family;
  };
  const parts = [];
  for (const family of Object.keys(generation.families)) {
    const file = generatedFamilyPath(generation, family);
    parts.push({
      file,
      output: generatedPath(file, ".lean", "generated family"),
      text: renderLeanOperations(generation,
        operations.filter(operation => familyFor(operation) === family),
        constants.filter(constant => familyFor(constant) === family), true),
    });
  }
  const modules = parts.map(({ file }) => file.slice(0, -5).replaceAll("/", "."));
  return { parts, text: renderLeanModule(modules) };
}

export function renderLeanBindings(config, generation, descriptorsByRoot) {
  return renderLeanOperations(
    generation,
    buildGeneratedOperations(config, generation, descriptorsByRoot),
    renderNumericConstants(config, generation, descriptorsByRoot),
  );
}

function generatedPath(path, extension, label) {
  const output = resolve(repositoryRoot, path);
  const relativeOutput = relative(repositoryRoot, output);
  if (relativeOutput.startsWith("../") || relativeOutput === ".." ||
      !relativeOutput.endsWith(extension)) {
    throw new Error(`${label} must be a ${extension} file inside the repository: ${path}`);
  }
  return output;
}

// Loads a configuration and builds its generated operation records.
export async function loadGeneratedOperations(configPath) {
  const config = await loadBindingConfig(configPath);
  const generation = validateGenerationConfig(config, configPath);
  const descriptorsByRoot = await loadDescriptors(config, generation);
  return {
    config,
    generation,
    descriptorsByRoot,
    operations: buildGeneratedOperations(config, generation, descriptorsByRoot),
  };
}

async function loadDescriptors(config, generation) {
  const requested = new Set(generation.members);
  const descriptorsByRoot = new Map();
  for (const root of config.roots) {
    const hasSelectedMember = (root.mappings ?? []).some((mapping) =>
      requested.has(mapping.typescript));
    const hasUpstreamAdapter = (generation.protocolOperations ?? []).some((operation) =>
      operation.group === root.id && operation.upstreamRelation.kind === "upstream-adapter");
    const hasLocalContract = (generation.protocolOperations ?? []).some((operation) =>
      operation.group === root.id && operation.upstreamRelation.kind === "local-contract");
    const hasConstants = (generation.numericConstantInterfaces ?? []).some((name) =>
      root.upstream?.roots?.includes(name));
    if (!hasSelectedMember && !hasUpstreamAdapter && !hasLocalContract && !hasConstants) continue;
    const upstream = root.upstream;
    if (!["typescript", "local"].includes(upstream?.kind)) {
      throw new Error(`${config.id}/${root.id} does not define a declaration surface`);
    }
    descriptorsByRoot.set(root.id, await generateDescriptorFile({
      files: upstream.declarations.map((file) => resolve(repositoryRoot, file)),
      anchors: null,
      anchorsData: { version: 1, anchors: [] },
      symbols: new Set(upstream.roots),
      symbolFiles: [],
      sourceUrl: upstream.sourceUrl ?? null,
      dependencyDepth: upstream.dependencyDepth ?? 0,
      dependencyPolicy: null,
      dependencyPolicyData: upstream.dependencyPolicy ?? null,
    }));
  }
  return descriptorsByRoot;
}

export async function generateLeanBindings(configPath) {
  const { config, generation, descriptorsByRoot, operations } =
    await loadGeneratedOperations(configPath);
  const constants = renderNumericConstants(config, generation, descriptorsByRoot);
  const { text, parts } = generation.families
    ? renderFamilies(generation, operations, constants)
    : { text: renderLeanOperations(generation, operations, constants), parts: [] };
  if (generation.views) {
    const plan = await planNominalViews(config);
    checkAncestorMethods(plan.views, operations);
    parts.push({
      output: generatedPath(generation.views.output, ".lean", "nominal views"),
      text: renderLeanModule(generation.views.imports, generation.views.namespace ?? generation.namespace,
        renderNominalViews(plan, new Set(operations.flatMap((operation) =>
          operation.arguments.flatMap((argument) => argument.optional?.enum ?? []))))),
    });
  }
  if (generation.objects) {
    const objects = planObjectTypes(generation, readHierarchy(config).sources);
    parts.push({
      output: generatedPath(generation.objects.output, ".lean", "object types"),
      text: renderLeanModule(generation.objects.imports, generation.namespace, renderObjectTypes(objects),
        ["public meta import Vir.Js.Literal", "meta import Vir.Host"]),
    });
  }
  if (generation.providers) {
    parts.push({
      output: generatedPath(generation.providers.output, ".js", "generated providers"),
      text: renderProviderForwards(generation.providers, operations),
    });
  }
  return {
    output: generatedPath(generation.output, ".lean", "generated output"),
    text,
    parts,
    members: generation.members.length,
  };
}

export async function runTypeScriptToLeanCli(argv) {
  const options = parseArgs(argv);
  if (options === null) return 0;
  const discovered = (await Promise.all(
    options.configDirs.map(discoverBindingConfigPaths),
  )).flat();
  const configs = [...new Set([...options.configs, ...discovered])].sort();
  for (const config of configs) {
    const generated = await generateLeanBindings(config);
    for (const { output, text } of [generated, ...generated.parts]) {
      const sourceAction = await emitGeneratedFile(output, text, {
        check: options.check,
        root: repositoryRoot,
        staleHint: `run npm run generate:lean-bindings`,
      });
      console.log(`${sourceAction} ${relative(repositoryRoot, output)} (${basename(config)})`);
    }
  }
  return 0;
}
