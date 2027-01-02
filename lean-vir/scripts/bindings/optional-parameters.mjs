/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { validateLeanIdentifier } from "./lean-syntax.mjs";

// A function with optional parameters is one public Lean function whose
// optional arguments default to `none`, over one host call for each number of
// arguments. JavaScript gets exactly the call that a TypeScript programmer
// writes: `ctx.fill()` or `ctx.fill(rule)`, never `ctx.fill(undefined)`.

const capitalize = (name) => name[0].toUpperCase() + name.slice(1);
const plain = (name) => name.replace(/^«(.*)»$/u, "$1");

function optionalArguments(operation) {
  const first = operation.arguments.findIndex((argument) => argument.optional !== undefined);
  if (first === -1) return [];
  const optional = operation.arguments.slice(first);
  if (optional.some((argument) => argument.optional === undefined)) {
    throw new Error(`${operation.id} has a required argument after an optional one`);
  }
  return optional;
}

// A single-arity operation already has its raw arguments. Only functions with
// optional parameters need a separate plan in the generated report.
export function hostCalls(operation) {
  return operation.calls ?? [{ target: operation.host.target, arguments: operation.arguments }];
}

// The host calls of an operation, from the shortest to the longest. In a longer
// call, an earlier optional argument can be missing, so it may be undefined.
// `hostTargets` names the host functions explicitly. It keeps the name of a call
// that an earlier runtime already ships, whose meaning must not change.
function planOperation(operation) {
  const optional = optionalArguments(operation);
  if (optional.length === 0) return operation;
  const required = operation.arguments.length - optional.length;
  const { hostTargets, ...base } = operation;
  const targets = hostTargets ?? [operation.host.target, ...optional.map((argument) =>
    `${operation.host.target}With${capitalize(plain(argument.name))}`)];
  if (targets.length !== optional.length + 1 || new Set(targets).size !== targets.length ||
      !targets.includes(operation.host.target)) {
    throw new Error(`${operation.id} needs a distinct host target for each of its ${optional.length + 1} calls`);
  }
  const prefix = operation.host.target.slice(0, operation.host.target.lastIndexOf("."));
  const policy = operation.typescript.signaturePolicy;
  // A call reports the parameters it leaves out by their TypeScript names.
  const declared = new Map(Object.entries(policy?.parameterRenames ?? {}).map(([name, lean]) => [lean, name]));
  const calls = targets.map((target, count) => {
    if (!target.startsWith(`${prefix}.`)) {
      throw new Error(`${operation.id} host target ${target} is outside ${prefix}`);
    }
    const leaf = validateLeanIdentifier(target.slice(prefix.length + 1), `${operation.id} host target ${target}`);
    const args = operation.arguments.slice(0, required + count).map(({ name, type, modalities }, index) => {
      if (index >= required && index < required + count - 1) {
        if (modalities.representation !== "js-resource") {
          throw new Error(`${operation.id} cannot leave out ${name} before a later argument: ${type} is immediate`);
        }
        type = `Lean.Vir.Js.UndefinedOr ${parenthesize(type)}`;
      }
      return Object.freeze({ name, type, modalities: Object.freeze({ passing: modalities.passing }) });
    });
    return Object.freeze({
      target,
      rawName: `${leaf}Raw`,
      arguments: Object.freeze(args),
      ...(policy === undefined ? {} : {
        omittedOptionalParameters: Object.freeze([
          ...policy.omittedOptionalParameters,
          ...optional.slice(count).map((argument) => plain(argument.name))
            .map((name) => declared.get(name) ?? name),
        ]),
      }),
    });
  });
  return {
    ...base,
    arguments: operation.arguments.map((argument) => argument.optional === undefined
      ? argument : { ...argument, publicType: optionalType(argument) }),
    calls: Object.freeze(calls),
  };
}

// Validate the entire library, including calls with hand-written providers.
// A shared target would silently dispatch to the wrong function.
export function planHostCalls(operations) {
  const owners = new Map();
  return operations.map((operation) => {
    const names = [
      ...(operation.receiver?.kind === "argument" ? [operation.receiver.argument] : []),
      ...operation.arguments,
    ].map((argument) => plain(argument.name));
    const repeated = names.find((name, index) => names.indexOf(name) !== index);
    if (repeated !== undefined) throw new Error(`${operation.id} has two parameters named ${repeated}`);
    const planned = planOperation(operation);
    for (const { target } of hostCalls(planned)) {
      if (owners.has(target)) {
        throw new Error(`generated host target ${target} is used by both ${owners.get(target)} and ${operation.id}`);
      }
      owners.set(target, operation.id);
    }
    return planned;
  });
}

const parenthesize = (type) => /\s/u.test(type) ? `(${type})` : type;

function optionalType(argument) {
  return argument.optional.enum === undefined
    ? `Option ${parenthesize(argument.type)}`
    : `${argument.optional.enum}.Arg`;
}

// The public function: its optional binders and its choice of host call.
export function optionalWrapper(operation, args) {
  const { calls } = operation;
  const optional = operation.arguments.slice(calls[0].arguments.length);
  const required = args.slice(0, args.length - optional.length).map((argument) => argument.name);
  const binders = args.map((argument) => argument.optional === undefined ? argument : {
    ...argument,
    // `Option` is a Lean value, so only the handle inside it is lent to JavaScript.
    modalities: { ...argument.modalities, passing: "value" },
    // Qualified, because a parameter can itself be called `none`.
    type: `${argument.publicType} := _root_.Option.none`,
  });
  const value = ({ name, optional: { enum: choice } }) =>
    choice === undefined ? name : `${name}.toJs`;
  const maybe = ({ name, optional: { enum: choice } }) =>
    `(← Lean.Vir.Js.UndefinedOr.ofOption ${choice === undefined ? name : `(${name}.map (·.toJs))`})`;
  let body = "";
  for (let count = optional.length; count > 0; count--) {
    const last = optional[count - 1];
    const passed = [...optional.slice(0, count - 1).map(maybe), value(last)];
    body += `if let .some ${last.name} := ${last.name} then\n    ` +
      `${[calls[count].rawName, ...required, ...passed].join(" ")}\n  else `;
  }
  body += [calls[0].rawName, ...required].join(" ");
  return { binders, body: `do\n  ${body}` };
}
