/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// A TypeScript union is one JavaScript value with no tag, so its Lean view is
// opaque. Each arm coerces into the view and keeps the exact value, and `as?`
// narrows it back. An arm is written as in TypeScript: `string`, `boolean`,
// `number`, an interface name, or a quoted literal such as `'until-found'`.

import ts from "typescript";
import { validateLeanIdentifier } from "./lean-syntax.mjs";

const primitives = new Map([
  [ts.SyntaxKind.StringKeyword, "string"],
  [ts.SyntaxKind.BooleanKeyword, "boolean"],
  [ts.SyntaxKind.NumberKeyword, "number"],
]);
const primitiveNames = new Set(primitives.values());

// Arms are a set: order and repetition do not change a TypeScript union.
function sameArms(left, right) {
  const arms = new Set(left);
  const others = new Set(right);
  return arms.size === others.size && [...arms].every((arm) => others.has(arm));
}

function literalValue(arm) {
  return /^'(.*)'$/su.exec(arm)?.[1];
}

// The configured union with exactly the arms of a TypeScript union shape.
export function unionForShape(unions, shape) {
  const arms = shape.options.map((option) => {
    if (option.kind === "primitive") return option.name;
    if (option.kind === "ref" && (option.args?.length ?? 0) === 0) return option.id;
    if (option.kind === "literal" && typeof option.value === "string") return `'${option.value}'`;
    return undefined;
  });
  if (arms.includes(undefined)) return undefined;
  return Object.keys(unions ?? {}).find((name) => sameArms(unions[name].arms, arms));
}

// `CanvasImageSource` names a type alias, `HTMLElement.hidden` a property, and
// `ParentNode.replaceChildren.nodes` a parameter of a method.
function declaredTypes(path, sources) {
  const [owner, member, parameter] = path.split(".");
  const types = [];
  const add = (type) => {
    if (type === undefined) throw new Error(`${path} has no TypeScript type`);
    types.push(type);
  };
  for (const source of sources) {
    for (const statement of source.statements) {
      if (member === undefined) {
        if (ts.isTypeAliasDeclaration(statement) && statement.name.text === owner) {
          add(statement.type);
        }
        continue;
      }
      if (!ts.isInterfaceDeclaration(statement) || statement.name.text !== owner) continue;
      for (const item of statement.members) {
        if (item.name === undefined || item.name.getText(source) !== member) continue;
        if (parameter === undefined && ts.isPropertySignature(item)) add(item.type);
        if (parameter === undefined || !ts.isMethodSignature(item)) continue;
        for (const candidate of item.parameters) {
          if (candidate.name.getText(source) !== parameter) continue;
          const { type } = candidate;
          const rest = candidate.dotDotDotToken !== undefined && type !== undefined && ts.isArrayTypeNode(type);
          add(rest ? type.elementType : type);
        }
      }
    }
  }
  return types;
}

function armsOf(type, sources, parameters, aliases = []) {
  const expand = (arm, seen = aliases) => armsOf(arm, sources, parameters, seen);
  if (ts.isParenthesizedTypeNode(type)) return expand(type.type);
  if (ts.isUnionTypeNode(type)) return type.types.flatMap((arm) => expand(arm));
  if (primitives.has(type.kind)) return [primitives.get(type.kind)];
  if (ts.isLiteralTypeNode(type) && ts.isStringLiteral(type.literal)) return [`'${type.literal.text}'`];
  if (ts.isTypeReferenceNode(type) && ts.isIdentifier(type.typeName) && type.typeArguments === undefined) {
    const name = type.typeName.text;
    if (parameters.has(name)) throw new Error(`union arm ${name} is also a TypeScript type parameter`);
    if (aliases.includes(name)) throw new Error(`recursive union alias ${name}`);
    const [alias] = declaredTypes(name, sources);
    return alias === undefined ? [name] : expand(alias, [...aliases, name]);
  }
  throw new Error(`unsupported union arm ${type.getText()}`);
}

// Whether a type is a union, looking through parentheses and aliases.
function isUnion(type, sources, aliases = []) {
  if (ts.isParenthesizedTypeNode(type)) return isUnion(type.type, sources, aliases);
  if (!ts.isTypeReferenceNode(type) || !ts.isIdentifier(type.typeName)) return ts.isUnionTypeNode(type);
  const name = type.typeName.text;
  return !aliases.includes(name) &&
    declaredTypes(name, sources).some((alias) => isUnion(alias, sources, [...aliases, name]));
}

// Members and unions refer to types by bare name, so a name must mean one type.
function declaredNames(sources) {
  const types = new Set();
  const parameters = new Set();
  const visit = (node) => {
    if (ts.isTypeParameterDeclaration(node)) parameters.add(node.name.text);
    if (ts.isInterfaceDeclaration(node) || ts.isTypeAliasDeclaration(node) ||
        ts.isClassDeclaration(node) || ts.isEnumDeclaration(node) || ts.isImportEqualsDeclaration(node) ||
        ts.isImportSpecifier(node) || ts.isImportClause(node) || ts.isNamespaceImport(node)) {
      if (node.name !== undefined) types.add(node.name.text);
    }
    ts.forEachChild(node, visit);
  };
  sources.forEach(visit);
  return { types, parameters };
}

// The names Lean and the generator define for every view, which a literal
// definition cannot reuse.
const reservedNames = ["mk", "handle", "unsafeFromHandle", "rec", "recOn", "casesOn", "ctorIdx", "toCtorIdx",
  "ctorElim", "ctorElimType", "noConfusion", "noConfusionType", "ofNat", "toString", "toJs"];

function planLiterals(name, arms) {
  const taken = new Map([...reservedNames, name].map((lean) => [lean, "the view itself"]));
  return arms.map(literalValue).filter((value) => value !== undefined).map((value) => {
    const lean = validateLeanIdentifier(
      value === "" ? "empty" : value.replace(/[^A-Za-z0-9]+([A-Za-z0-9])/gu, (_, next) => next.toUpperCase()),
      `union ${name} literal ${JSON.stringify(value)}`,
    );
    if (taken.has(lean)) {
      throw new Error(`union ${name} literal ${JSON.stringify(value)} needs the name ${lean}, used by ${taken.get(lean)}`);
    }
    taken.set(lean, JSON.stringify(value));
    return { value, lean };
  });
}

// A union of string literals becomes a view of a JavaScript string with a constant for each
// choice, so `.include` is checked and completed by editors.
export function planStringEnums(generation, sources, views) {
  const taken = new Set([...views.values()].map((view) => view.name));
  const names = generation.views.stringEnums ?? [];
  if (names.length === 0) return [];
  const { parameters } = declaredNames(sources);
  return names.map((name) => {
    validateLeanIdentifier(name, `string enum ${name}`);
    if (name === "_root_") throw new Error("string enum _root_ is reserved in Lean");
    if (taken.has(name)) throw new Error(`string enum ${name} has the name of another view`);
    taken.add(name);
    const types = declaredTypes(name, sources);
    if (types.length !== 1) throw new Error(`string enum ${name} needs one TypeScript type alias, found ${types.length}`);
    const arms = [...new Set(armsOf(types[0], sources, parameters))];
    if (arms.length < 2 || arms.some((arm) => literalValue(arm) === undefined)) {
      throw new Error(`string enum ${name} must be a union of string literals: ${arms.join(", ")}`);
    }
    // The literals appear in Lean strings and comments without escapes.
    const awkward = arms.map(literalValue).find((value) => !/^[\x20-\x7e]*$/u.test(value) || /["\\`]|\/-|-\//u.test(value));
    if (awkward !== undefined) {
      throw new Error(`string enum ${name} literal ${JSON.stringify(awkward)} has characters that Lean source needs escaped`);
    }
    return { name, literals: planLiterals(name, arms) };
  });
}

// Each choice is the JavaScript string itself, with the type of its alias, so nothing is
// converted or checked when a program passes or reads one. Quoted names keep any alias
// valid, such as `Type` or `String`. `optional` names the enums that an optional argument takes.
export function renderStringEnums(enums, optional = new Set()) {
  return enums.flatMap(({ name, literals }) => [
    `/-- TypeScript's \`${name}\`: \`${literals.map(({ value }) => JSON.stringify(value)).join(" | ")}\`.
A value is the JavaScript string, and \`toJs\` gives it as a \`Js.String\`. -/
@[vir_js_interface "${name}"]
structure «${name}» extends toJs : Lean.Vir.Js.String where
  private mk ::

@[inline] def «${name}».unsafeFromHandle (handle : Lean.Vir.JsHandle) : «${name}» :=
  ⟨Lean.Vir.Js.String.unsafeFromHandle handle⟩

@[inline] instance : Lean.Vir.JsHandleView «${name}» where
  toHandle value := value.handle
  unsafeFromHandle := «${name}».unsafeFromHandle

@[inline] instance : CoeOut «${name}» Lean.Vir.Js.String where
  coe := «${name}».toJs

instance : Lean.Vir.Js.Extends «${name}» Lean.Vir.Js.String := .unsafeIntro`,
    literals.map(({ value, lean }) => `/-- \`${JSON.stringify(value)}\` -/
@[inline] def «${name}».«${lean}» : «${name}» := ${literalView(value)}`).join("\n"),
    ...(optional.has(name) ? [renderOptionalEnum(name, literals)] : []),
  ]);
}

// Lean converts the constant once and keeps it.
function literalView(value) {
  return `Lean.Vir.JsHandleView.unsafeCast (Lean.Vir.JsValue.Internal.literal ${JSON.stringify(value)})`;
}

// Lean looks up `.evenodd` in the namespace of the expected type, so an optional
// argument needs a type whose namespace has the choices.
function renderOptionalEnum(name, literals) {
  const clash = literals.find(({ lean }) => ["none", "some", "Arg"].includes(lean));
  if (clash !== undefined) {
    throw new Error(`string enum ${name} cannot be an optional argument: .${clash.lean} is ambiguous`);
  }
  return `/-- An optional \`${name}\` argument: a choice such as \`.${literals[0].lean}\`, or \`none\`. -/
abbrev «${name}».Arg := _root_.Option «${name}»

${literals.map(({ value, lean }) => `/-- \`${JSON.stringify(value)}\` -/
abbrev «${name}».Arg.«${lean}» : «${name}».Arg := _root_.Option.some .«${lean}»`).join("\n")}`;
}

// Each union must list exactly the arms TypeScript declares, so an upgrade of
// the declarations cannot silently widen or narrow it.
export function planUnions(generation, sources, views) {
  const { constructor } = generation.abiProfile?.resource ?? {};
  const unions = Object.entries(generation.views.unions ?? {});
  if (unions.length === 0) return [];
  const names = declaredNames(sources);
  return unions.map(([name, { declaration, arms }], index) => {
    validateLeanIdentifier(name, `union ${name}`);
    if (new Set(arms).size !== arms.length) throw new Error(`union ${name} lists an arm twice`);
    // A member finds its view by its arms, so two views cannot share them.
    const twin = unions.slice(0, index).find(([, other]) => sameArms(other.arms, arms));
    if (twin !== undefined) throw new Error(`unions ${twin[0]} and ${name} have the same arms`);
    if (declaration !== name && names.types.has(name)) {
      throw new Error(`union ${name} has the name of another TypeScript type`);
    }
    const parameter = [name, ...arms].find((item) => names.parameters.has(item));
    if (parameter !== undefined) throw new Error(`union ${name}: ${parameter} is also a TypeScript type parameter`);
    // Another resource using this view would skip the comparison of its arms.
    // Lean also resolves the name with any enclosing namespaces left out.
    const fullName = `.${generation.views.namespace ?? generation.namespace}.${name}`;
    const other = Object.entries(generation.resources ?? {})
      .find(([id, { lean }]) => id !== name && fullName.endsWith(`.${lean?.replace(/^_root_\./u, "")}`));
    if (other !== undefined) throw new Error(`resource ${other[0]} cannot use the view of union ${name}`);
    const resource = generation.resources?.[name];
    if (resource !== undefined && (resource.lean !== name || resource.representation !== "view")) {
      throw new Error(`union ${name} needs a view of the same name in generation.resources`);
    }
    const found = declaredTypes(declaration, sources);
    // Other overloads of a method may give the parameter one arm of the union.
    const overloaded = found.length > 1 && declaration.split(".").length === 3;
    const types = overloaded ? found.filter((type) => isUnion(type, sources)) : found;
    if (types.length !== 1) {
      throw new Error(`union ${name} needs one TypeScript declaration ${declaration}, found ${found.length}`);
    }
    const declared = [...new Set(armsOf(types[0], sources, names.parameters))];
    if (declared.length < 2) throw new Error(`union ${name}: ${declaration} is not a union`);
    if (!sameArms(arms, declared)) {
      throw new Error(`union ${name} must list the arms of ${declaration}: ${declared.join(", ")}`);
    }
    return {
      name,
      typescript: arms.map((arm) => arm.replaceAll("'", "\"")).join(" | "),
      coercions: arms.filter((arm) => literalValue(arm) === undefined).map((arm) => {
        if (primitiveNames.has(arm)) {
          const type = generation.abiProfile?.types?.[arm];
          if (type === undefined) throw new Error(`union ${name} arm ${arm} has no type in generation.abiProfile`);
          return type.representation === "view" ? type.lean : `(${constructor} ${type.lean})`;
        }
        // A standalone view of the same name is not this interface.
        const view = views.get(arm);
        if (view === undefined || view.standalone) throw new Error(`union ${name} arm ${arm} has no Lean view`);
        return view.name;
      }),
      literals: planLiterals(name, arms),
    };
  });
}

export function renderUnions(unions) {
  return unions.flatMap(({ name, coercions, literals }) => [
    ...coercions.map((arm) => `@[inline] instance : Coe ${arm} ${name} where
  coe := Lean.Vir.JsHandleView.unsafeCast`),
    ...literals.map(({ value, lean }) => `/-- The \`"${value}"\` value of \`${name}\`. -/
@[inline] def ${name}.${lean} : ${name} := ${literalView(value)}`),
    `/-- Checks which type a \`${name}\` holds, as \`typeof\` and \`instanceof\` do. -/
@[inline] def ${name}.as? (self : ${name}) (target : Type) [Lean.Vir.JsHandleView target]
    [Lean.Vir.Js.Cast m target] : m (Option target) :=
  Lean.Vir.Js.cast? (Lean.Vir.Js.erase self)`,
  ]);
}
