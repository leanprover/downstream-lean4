/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// TypeScript's event maps give the interface of each event, as in
// `"keydown": KeyboardEvent`. The maps of all targets become one Lean class
// that relates an event name to a view: that of the declared interface, or of its
// closest base class with a native check. An event with no such class is left out, so its listener receives an `Event`.

import ts from "typescript";
import { validateLeanIdentifier } from "./lean-syntax.mjs";
import { baseClasses, checkedView } from "./tag-names.mjs";

function mapMembers(map, sources, path = []) {
  if (path.includes(map)) throw new Error(`cyclic event map ${map}`);
  const declarations = sources.flatMap((source) => source.statements)
    .filter((statement) => ts.isInterfaceDeclaration(statement) && statement.name.text === map);
  if (declarations.length !== 1) throw new Error(`event map ${map} needs one TypeScript interface`);
  const bases = (declarations[0].heritageClauses ?? []).flatMap((clause) => [...clause.types]);
  return [
    ...bases.flatMap((base) => mapMembers(base.expression.getText(), sources, [...path, map])),
    ...declarations[0].members.map((member) => {
      if (!ts.isPropertySignature(member) || member.questionToken !== undefined || !ts.isStringLiteral(member.name) ||
          member.type === undefined || !ts.isTypeReferenceNode(member.type)) {
        throw new Error(`${map} has an unsupported member ${member.getText()}`);
      }
      return [member.name.text, member.type.typeName.getText()];
    }),
  ];
}

export function planEventNames(generation, hierarchy, views) {
  const { eventNames, brands = {} } = generation.views;
  if (eventNames === undefined) return undefined;
  const { name, maps, overrides = {} } = eventNames;
  validateLeanIdentifier(name, `event names ${name}`);
  if ([...views.values()].some((view) => view.name === name)) {
    throw new Error(`event names ${name} has the name of a view`);
  }
  const declared = new Map();
  for (const [event, type] of maps.flatMap((map) => mapMembers(map, hierarchy.sources))) {
    declared.set(event, (declared.get(event) ?? new Set()).add(type));
  }
  for (const [event, { type }] of Object.entries(overrides)) {
    const types = [...declared.get(event) ?? []];
    // An override only gives up detail, so a listener cannot expect more than TypeScript does.
    if (types.length === 0 || !types.every((from) => baseClasses(from, hierarchy).includes(type)) ||
        types.every((from) => from === type)) {
      throw new Error(`event ${event} cannot use ${type} in place of ${types.join(", ") || "no declared type"}`);
    }
  }
  const events = [...declared].flatMap(([event, types]) => {
    const overridden = Object.hasOwn(overrides, event);
    const type = overridden ? overrides[event].type : [...types][0];
    if (!overridden && types.size !== 1) {
      throw new Error(`event ${event} has several types and needs an override: ${[...types].join(", ")}`);
    }
    if (!baseClasses(type, hierarchy).includes("Event")) throw new Error(`event ${event} has type ${type}, not an Event`);
    const view = checkedView(type, hierarchy, views, brands);
    return view === undefined ? [] : [{ event, view }];
  });
  return { name, maps, events };
}

export function renderEventNames(plan) {
  if (plan === undefined) return [];
  return [
    `/-- The view of each event name in TypeScript's event maps. An event that has no
checked view of its own uses the closest base class with a native check. A name
that is not listed here gives an \`Event\`. -/
class ${plan.name} (name : _root_.String) (event : outParam Type)`,
    plan.events.map(({ event, view }) => `instance : ${plan.name} ${JSON.stringify(event)} ${view} := ⟨⟩`).join("\n"),
  ];
}
