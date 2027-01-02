/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// A TypeScript interface that programs fill in with a literal, such as
// `RequestInit`, becomes a `js_object` type with the same property names. Each
// property either has a type VIR maps or a reviewed entry in `properties`, so a
// TypeScript upgrade cannot add or change one silently.

import ts from "typescript";
import { leanBinderIdentifier, validateLeanIdentifier } from "./lean-syntax.mjs";

const primitives = new Map([
  [ts.SyntaxKind.StringKeyword, "string"],
  [ts.SyntaxKind.BooleanKeyword, "boolean"],
  [ts.SyntaxKind.NumberKeyword, "number"],
]);

function leanType(type, generation) {
  const primitive = primitives.get(type?.kind);
  if (primitive !== undefined) return generation.abiProfile.types[primitive]?.lean;
  if (type === undefined || !ts.isTypeReferenceNode(type) || !ts.isIdentifier(type.typeName) ||
      type.typeArguments !== undefined) return undefined;
  const name = type.typeName.text;
  if (generation.views?.stringEnums?.includes(name)) return name;
  return generation.views?.objects?.includes(name) ? name : undefined;
}

export function planObjectTypes(generation, sources) {
  const { interfaces, properties: reviewed = {} } = generation.objects;
  if (new Set(interfaces).size !== interfaces.length) throw new Error("object types are listed twice");
  const used = new Set();
  const planned = new Set();
  const objects = interfaces.map((name) => {
    validateLeanIdentifier(name, `object type ${name}`);
    const declarations = sources.flatMap((source) => source.statements)
      .filter((statement) => ts.isInterfaceDeclaration(statement) && statement.name.text === name);
    if (declarations.length === 0) throw new Error(`object type ${name} has no TypeScript interface`);
    if (declarations.some((declaration) => declaration.typeParameters !== undefined)) {
      throw new Error(`object type ${name} has type parameters`);
    }
    const parents = [...new Set(declarations.flatMap((declaration) => declaration.heritageClauses ?? [])
      .flatMap((clause) => clause.types.map((type) => type.getText())))];
    if (parents.length > 1) throw new Error(`object type ${name} has several parents: ${parents.join(", ")}`);
    // Lean needs the parent first.
    if (parents.length === 1 && !planned.has(parents[0])) {
      throw new Error(`object type ${name} must come after its parent ${parents[0]}`);
    }
    planned.add(name);
    const properties = declarations.flatMap((declaration) => [...declaration.members]).flatMap((member) => {
      const key = `${name}.${member.name?.getText()}`;
      if (!ts.isPropertySignature(member) || !ts.isIdentifier(member.name)) {
        throw new Error(`object type ${name} has an unsupported member: ${member.getText()}`);
      }
      const choice = reviewed[key];
      if (choice !== undefined) {
        used.add(key);
        const actual = member.type?.getText();
        if (choice.typescript !== actual) {
          throw new Error(`${key} was reviewed as ${choice.typescript}, but TypeScript now has ${actual}`);
        }
      }
      if (choice?.omit) {
        if (member.questionToken === undefined) throw new Error(`${key} is required, so it cannot be omitted`);
        return [];
      }
      const automatic = leanType(member.type, generation);
      if (choice !== undefined && choice.type === automatic) throw new Error(`${key} does not need a reviewed type`);
      const type = choice?.type ?? automatic;
      if (type === undefined) throw new Error(`${key} needs a reviewed type for ${member.type?.getText()}`);
      return [{ name: member.name.text, optional: member.questionToken !== undefined, type }];
    });
    return { name, parent: parents[0], properties };
  });
  const unused = Object.keys(reviewed).filter((key) => !used.has(key));
  if (unused.length > 0) throw new Error(`reviewed object properties do not exist: ${unused.join(", ")}`);
  return { objects };
}

export function renderObjectTypes({ objects }) {
  return objects.map(({ name, parent, properties }) =>
    `/-- TypeScript's \`${name}\`. Create one with \`js%{ ... }\`. -/
js_object ${name}${parent === undefined ? "" : ` extends ${parent}`} where
${properties.map((property) => `  ${leanBinderIdentifier(property.name, "object property")}${property.optional ? "?" : ""} : ${property.type}`).join("\n")}`).join("\n\n");
}
