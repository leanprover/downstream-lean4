/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// TypeScript's tag name maps give the interface of each element, as in
// `"canvas": HTMLCanvasElement`. Each map becomes a Lean class that relates a
// tag name to a view. A tag whose interface has no checked view uses its
// closest base class that has one.

import ts from "typescript";
import { validateLeanIdentifier } from "./lean-syntax.mjs";

// The class and its base classes, closest first.
export function baseClasses(name, { interfaces, constructors }) {
  const classes = [];
  for (let current = name; current !== undefined;) {
    if (classes.includes(current)) throw new Error(`cyclic TypeScript class ${current}`);
    classes.push(current);
    const bases = [...(interfaces.get(current) ?? [])].filter((base) => constructors.has(base));
    if (bases.length > 1) throw new Error(`${current} has several base classes: ${bases.join(", ")}`);
    [current] = bases;
  }
  return classes;
}

export function checkedView(name, hierarchy, views, brands) {
  const checked = baseClasses(name, hierarchy).find((item) => Object.hasOwn(brands, item));
  return checked === undefined ? undefined : views.get(checked).name;
}

export function planTagNames(generation, hierarchy, views) {
  const { tagNames = {}, brands = {} } = generation.views;
  const taken = new Set([...views.values()].map((view) => view.name));
  return Object.entries(tagNames).map(([name, map]) => {
    validateLeanIdentifier(name, `tag names ${name}`);
    if (taken.has(name)) throw new Error(`tag names ${name} has the name of a view`);
    const declarations = hierarchy.sources.flatMap((source) => source.statements)
      .filter((statement) => ts.isInterfaceDeclaration(statement) && statement.name.text === map);
    if (declarations.length !== 1 || declarations[0].heritageClauses !== undefined) {
      throw new Error(`tag names ${name} needs one TypeScript interface ${map} with no base`);
    }
    const seen = new Set();
    const tags = declarations[0].members.map((member) => {
      if (!ts.isPropertySignature(member) || member.questionToken !== undefined || !(ts.isStringLiteral(member.name) || ts.isIdentifier(member.name)) ||
          member.type === undefined || !ts.isTypeReferenceNode(member.type) ||
          !hierarchy.interfaces.has(member.type.getText())) {
        throw new Error(`${map} has an unsupported member ${member.getText()}`);
      }
      if (seen.has(member.name.text)) throw new Error(`${map} repeats the tag ${member.name.text}`);
      seen.add(member.name.text);
      if (!baseClasses(member.type.getText(), hierarchy).includes("Element")) {
        throw new Error(`${map} tag ${member.name.text} is not an Element`);
      }
      const view = checkedView(member.type.getText(), hierarchy, views, brands);
      if (view === undefined) throw new Error(`${map} tag ${member.name.text} has no view with a native check`);
      return { tag: member.name.text, view };
    });
    if (tags.length === 0) throw new Error(`${map} has no tags`);
    return { name, map, tags };
  });
}

export function renderTagNames(tables) {
  return tables.flatMap(({ name, map, tags }) => [
    `/-- The view of each tag name in TypeScript's \`${map}\`. A tag whose interface
has no checked view of its own uses the closest base class with a native check. -/
class ${name} (tag : _root_.String) (view : outParam Type)`,
    tags.map(({ tag, view }) => `instance : ${name} ${JSON.stringify(tag)} ${view} := ⟨⟩`).join("\n"),
  ]);
}
