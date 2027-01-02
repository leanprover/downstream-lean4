/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { resolve } from "node:path";
import ts from "typescript";
import { repositoryRoot } from "../repository-paths.mjs";
import { planEventNames, renderEventNames } from "./event-names.mjs";
import { validateLeanIdentifier } from "./lean-syntax.mjs";
import { planTagNames, renderTagNames } from "./tag-names.mjs";
import { planStringEnums, planUnions, renderStringEnums, renderUnions } from "./unions.mjs";

export function readHierarchy(config) {
  const files = [...new Set(config.roots.flatMap(root => root.upstream?.declarations ?? [])
    .map(file => resolve(repositoryRoot, file)))];
  const program = ts.createProgram(files, { noLib: true, noResolve: true });
  const checker = program.getTypeChecker();
  const interfaces = new Map();
  const attributes = new Map();
  const constructors = new Set();
  const sources = [];
  for (const file of files) {
    const source = program.getSourceFile(file);
    if (!source) throw new Error(`missing TypeScript declarations: ${file}`);
    sources.push(source);
    for (const statement of source.statements) {
      if (ts.isInterfaceDeclaration(statement)) {
        const name = statement.name.text;
        const bases = interfaces.get(name) ?? new Set();
        for (const clause of statement.heritageClauses ?? []) {
          for (const base of clause.types) bases.add(base.expression.getText(source));
        }
        interfaces.set(name, bases);
        const own = attributes.get(name) ?? new Set();
        for (const member of statement.members) {
          const attribute = (ts.isPropertySignature(member) && !isConstant(member)) ||
            ts.isGetAccessorDeclaration(member);
          const memberName = member.name && ts.isIdentifier(member.name) ? member.name.text : undefined;
          if (attribute && memberName !== undefined && !memberName.startsWith("on")) own.add(memberName);
        }
        attributes.set(name, own);
      }
      if (ts.isVariableStatement(statement)) {
        for (const declaration of statement.declarationList.declarations) {
          if (!declaration.type) continue;
          const type = checker.getTypeAtLocation(declaration.type);
          const prototype = checker.getPropertyOfType(type, "prototype");
          if (!prototype) continue;
          const instance = checker.getTypeOfSymbolAtLocation(prototype, declaration).getSymbol();
          if (instance) constructors.add(instance.getName());
        }
      }
    }
  }
  return { interfaces, attributes, constructors, sources };
}

// `readonly NAME: 1` declares a constant, which is a data property, not a getter.
function isConstant(member) {
  return member.type !== undefined && ts.isLiteralTypeNode(member.type);
}

// Attributes on the view's own prototype: its own, and those of the mixins it
// includes, which WebIDL places on the including class. A base class keeps
// its attributes on its own prototype.
function prototypeAttributes(view, hierarchy, seen = new Set()) {
  const { interfaces, attributes, constructors } = hierarchy;
  const result = new Set(attributes.get(view) ?? []);
  for (const base of interfaces.get(view) ?? []) {
    if (constructors.has(base) || seen.has(base)) continue;
    seen.add(base);
    for (const name of prototypeAttributes(base, hierarchy, seen)) result.add(name);
  }
  return result;
}

// Whether a class places a mixin's members on its own prototype: it includes
// the mixin directly or through other mixins. A subclass inherits the
// members from its base class instead.
function includesMixin(name, mixin, hierarchy, seen = new Set()) {
  const { interfaces, constructors } = hierarchy;
  for (const base of interfaces.get(name) ?? []) {
    if (base === mixin) return true;
    if (constructors.has(base) || seen.has(base)) continue;
    seen.add(base);
    if (includesMixin(base, mixin, hierarchy, seen)) return true;
  }
  return false;
}

// A brand names an attribute on the view's prototype. A mixin has no
// constructor, so it names exactly the classes that include it.
function checkBrands(brands, hierarchy) {
  const { interfaces, constructors } = hierarchy;
  for (const [view, { getter, anyOf }] of Object.entries(brands)) {
    if (!interfaces.has(view)) throw new Error(`brand ${view} has no TypeScript interface`);
    if (!prototypeAttributes(view, hierarchy).has(getter)) {
      throw new Error(`brand ${view}.${getter} is not an attribute of ${view} or a mixin it includes`);
    }
    if (constructors.has(view)) {
      if (anyOf !== undefined) throw new Error(`brand ${view} is a class and cannot list anyOf`);
      continue;
    }
    const includers = [...interfaces.keys()]
      .filter((name) => constructors.has(name) && includesMixin(name, view, hierarchy)).sort();
    if (JSON.stringify([...(anyOf ?? [])].sort()) !== JSON.stringify(includers)) {
      throw new Error(`brand ${view} is a mixin; anyOf must list its including classes: ${includers.join(", ")}`);
    }
  }
}

export async function planNominalViews(config) {
  const generation = config.generation;
  const hierarchy = readHierarchy(config);
  const { interfaces, constructors } = hierarchy;
  const { objects, standalone = [], parents = {}, handwrittenMethods = {}, brands = {}, unions = {} } = generation.views;
  const views = new Map();
  const active = new Set();
  const names = new Set();
  function add(id, isStandalone = false) {
    const existing = views.get(id);
    if (existing?.standalone && !isStandalone) throw new Error(`${id} is a standalone view, not an interface view`);
    if (existing) return existing;
    if (active.has(id)) throw new Error(`cyclic nominal view inheritance at ${id}`);
    active.add(id);
    const mapping = generation.resources[id];
    const name = validateLeanIdentifier(typeof mapping === "object" ? mapping.lean : id, id);
    if (names.has(name)) throw new Error(`duplicate Lean view ${name}`);
    names.add(name);
    const bases = isStandalone ? [] : parents[id] ?? [...(interfaces.get(id) ?? [])];
    if (!isStandalone && !interfaces.has(id) && !Object.hasOwn(parents, id)) {
      throw new Error(`no TypeScript interface for nominal view ${id}`);
    }
    const classParents = bases.filter(base => constructors.has(base));
    if (classParents.length > 1) {
      throw new Error(`${id} has multiple TypeScript constructor parents: ${classParents.join(", ")}`);
    }
    const primary = classParents[0] ?? (Object.hasOwn(parents, id) ? bases[0] : undefined);
    const ordered = primary === undefined ? bases : [primary, ...bases.filter(base => base !== primary)];
    const direct = ordered.map(base => add(base));
    const inherited = new Set(direct.flatMap(base => [base, ...base.ancestors]));
    const view = {
      name, standalone: isStandalone, direct, ancestors: inherited,
      handwrittenMethods: handwrittenMethods[name] ?? [],
      coercionParent: primary === undefined ? undefined : direct[0],
    };
    views.set(id, view);
    active.delete(id);
    return view;
  }
  for (const id of Object.keys(unions)) {
    if (objects.includes(id) || standalone.includes(id)) throw new Error(`union ${id} is also listed as another view`);
  }
  for (const id of [...standalone, ...Object.keys(unions)].sort()) add(id, true);
  for (const id of objects) add(id);
  for (const owner of Object.keys(handwrittenMethods)) {
    if (!names.has(owner)) throw new Error(`unknown owner of handwritten methods: ${owner}`);
  }
  for (const view of Object.keys(brands)) {
    if (!views.has(view) || views.get(view).standalone) throw new Error(`brand ${view} is not a nominal object view`);
  }
  checkBrands(brands, hierarchy);
  for (const union of planUnions(generation, hierarchy.sources, views)) views.get(union.name).union = union;
  return {
    views: [...views.values()],
    stringEnums: planStringEnums(generation, hierarchy.sources, views),
    tagNames: planTagNames(generation, hierarchy, views),
    eventNames: planEventNames(generation, hierarchy, views),
  };
}

export function checkAncestorMethods(views, operations) {
  const methods = new Map(views.map(view => [view.name, new Set(view.handwrittenMethods)]));
  for (const { lean, receiver, arguments: args } of operations) {
    if (lean.visibility === "private") continue;
    if (receiver.kind === "argument" || args[0]?.type === lean.namespace) {
      methods.get(lean.namespace)?.add(lean.name);
    }
  }
  for (const view of views) {
    const owners = new Map();
    for (const item of [view, ...view.ancestors]) {
      for (const method of methods.get(item.name) ?? []) {
        const owner = owners.get(method);
        if (owner !== undefined) {
          throw new Error(`${view.name} inherits overlapping method ${method} from ${owner} and ${item.name}`);
        }
        owners.set(method, item.name);
      }
    }
  }
}

export function renderNominalViews({ views, stringEnums = [], tagNames = [], eventNames }, optionalEnums) {
  const declarations = views.map(({ name, standalone, direct, coercionParent, union }) => {
    const bases = direct.length === 0 ? ["Lean.Vir.Js.ObjectRef"] : direct.map(view => view.name);
    const primary = bases[0];
    const inheritance = standalone ? "" : ` extends ${bases.join(", ")}`;
    const field = standalone ? "\n  handle : Lean.Vir.JsHandle" : "";
    const create = standalone ? "handle" : `${primary}.unsafeFromHandle handle`;
    const parent = coercionParent?.name ?? "Lean.Vir.Js.ObjectRef";
    const project = coercionParent
      ? `${name}.to${parent}`
      : primary === parent
        ? `${name}.toObjectRef`
        : "fun value => value.toObjectRef";
    const coe = standalone
      ? ""
      : `\n\n@[inline] instance : CoeOut ${name} ${parent} where\n  coe := ${project}` +
        (coercionParent ? `\n\ninstance : Lean.Vir.Js.Extends ${name} ${parent} := .unsafeIntro` : "");
    const description = union === undefined
      ? `Exact native \`${name}\` view.`
      : `The TypeScript union \`${union.typescript}\`. Pass a value of any of these types directly.`;
    return `/-- ${description} -/
@[vir_js_interface "${name}"]
structure ${name}${inheritance} where
  private mk ::${field}

@[inline] def ${name}.unsafeFromHandle (handle : Lean.Vir.JsHandle) : ${name} :=
  ⟨${create}⟩

@[inline] instance : Lean.Vir.JsHandleView ${name} where
  toHandle value := value.handle
  unsafeFromHandle := ${name}.unsafeFromHandle${coe}`;
  });
  // Union arms, tag names and event names refer to views, so they follow every declaration.
  return [...declarations, ...renderUnions(views.flatMap(({ union }) => union ?? [])),
    ...renderStringEnums(stringEnums, optionalEnums), ...renderTagNames(tagNames), ...renderEventNames(eventNames)].join("\n\n");
}
