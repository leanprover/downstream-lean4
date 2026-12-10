/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { resolve } from "node:path";
import ts from "typescript";
import { repositoryRoot } from "../repository-paths.mjs";
import { validateLeanIdentifier } from "./lean-syntax.mjs";

function readHierarchy(config) {
  const files = [...new Set(config.roots.flatMap(root => root.upstream?.declarations ?? [])
    .map(file => resolve(repositoryRoot, file)))];
  const program = ts.createProgram(files, { noLib: true, noResolve: true });
  const checker = program.getTypeChecker();
  const interfaces = new Map();
  const constructors = new Set();
  for (const file of files) {
    const source = program.getSourceFile(file);
    if (!source) throw new Error(`missing TypeScript declarations: ${file}`);
    for (const statement of source.statements) {
      if (ts.isInterfaceDeclaration(statement)) {
        const name = statement.name.text;
        const bases = interfaces.get(name) ?? new Set();
        for (const clause of statement.heritageClauses ?? []) {
          for (const base of clause.types) bases.add(base.expression.getText(source));
        }
        interfaces.set(name, bases);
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
  return { interfaces, constructors };
}

export async function planNominalViews(config) {
  const generation = config.generation;
  const { interfaces, constructors } = readHierarchy(config);
  const { objects, standalone = [], parents = {}, handwrittenMethods = {} } = generation.views;
  const views = new Map();
  const active = new Set();
  const names = new Set();
  function add(id, isStandalone = false) {
    const existing = views.get(id);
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
  for (const id of standalone) add(id, true);
  for (const id of objects) add(id);
  for (const owner of Object.keys(handwrittenMethods)) {
    if (!names.has(owner)) throw new Error(`unknown owner of handwritten methods: ${owner}`);
  }
  return [...views.values()];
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

export function renderNominalViews(views) {
  return views.map(({ name, standalone, direct, coercionParent }) => {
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
      : `\n\n@[inline] instance : CoeOut ${name} ${parent} where\n  coe := ${project}`;
    return `/-- Exact native \`${name}\` view. -/
@[vir_js_interface "${name}"]
structure ${name}${inheritance} where
  private mk ::${field}

@[inline] def ${name}.unsafeFromHandle (handle : Lean.Vir.JsHandle) : ${name} :=
  ⟨${create}⟩

@[inline] instance : Lean.Vir.JsHandleView ${name} where
  toHandle value := value.handle
  unsafeFromHandle := ${name}.unsafeFromHandle${coe}`;
  }).join("\n\n");
}
