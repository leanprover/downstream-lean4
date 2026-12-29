/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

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

export function hasOptionalArguments(operation) {
  return optionalArguments(operation).length !== 0;
}

// The host calls of an operation, from the shortest to the longest. In a longer
// call, an earlier optional argument can be missing, so it may be undefined.
// `hostTargets` names the host functions explicitly. It keeps the name of a call
// that an earlier runtime already ships, whose meaning must not change.
export function hostCalls(operation) {
  const optional = optionalArguments(operation);
  if (optional.length === 0) return [operation];
  const required = operation.arguments.length - optional.length;
  const targets = operation.hostTargets ?? [operation.host.target, ...optional.map((argument) =>
    `${operation.host.target}With${capitalize(plain(argument.name))}`)];
  if (targets.length !== optional.length + 1 || new Set(targets).size !== targets.length ||
      !targets.includes(operation.host.target)) {
    throw new Error(`${operation.id} needs a distinct host target for each of its ${optional.length + 1} calls`);
  }
  const prefix = operation.host.target.slice(0, operation.host.target.lastIndexOf("."));
  return Array.from({ length: optional.length + 1 }, (_, count) => {
    const arguments_ = operation.arguments.slice(0, required + count).map((argument, index) => {
      const { optional: _, ...raw } = argument;
      if (index < required || index === required + count - 1) return raw;
      if (raw.modalities.representation !== "js-resource") {
        throw new Error(`${operation.id} cannot leave out ${raw.name} before a later argument: ${raw.type} is immediate`);
      }
      return { ...raw, type: `Lean.Vir.Js.UndefinedOr ${parenthesize(raw.type)}` };
    });
    const target = targets[count];
    if (!target.startsWith(`${prefix}.`)) throw new Error(`${operation.id} host target ${target} is outside ${prefix}`);
    const policy = operation.typescript.signaturePolicy;
    return {
      ...operation,
      host: { ...operation.host, target },
      lean: { ...operation.lean, name: `${target.slice(prefix.length + 1)}Raw`, visibility: "private" },
      arguments: arguments_,
      ...(policy === undefined ? {} : {
        typescript: {
          ...operation.typescript,
          signaturePolicy: {
            ...policy,
            omittedOptionalParameters: [
              ...policy.omittedOptionalParameters,
              ...optional.slice(count).map((argument) => plain(argument.name)),
            ],
          },
        },
      }),
    };
  });
}

// Checks the whole library once every operation is known, and records the host
// targets and public types of optional parameters for reports. Two calls that
// share a target would run the wrong function without any later error.
export function finishOptionalParameters(operations) {
  const owners = new Map();
  for (const operation of operations) {
    const names = [
      ...(operation.receiver?.kind === "argument" ? [operation.receiver.argument] : []),
      ...operation.arguments,
    ].map((argument) => plain(argument.name));
    const repeated = names.find((name, index) => names.indexOf(name) !== index);
    if (repeated !== undefined) throw new Error(`${operation.id} has two parameters named ${repeated}`);
    const targets = hostCalls(operation).map((call) => call.host.target);
    for (const target of targets) {
      if (owners.has(target)) {
        throw new Error(`generated host target ${target} is used by both ${owners.get(target)} and ${operation.id}`);
      }
      owners.set(target, operation.id);
    }
    if (targets.length === 1) continue;
    operation.hostTargets = targets;
    for (const argument of operation.arguments) {
      if (argument.optional !== undefined) argument.publicType = optionalType(argument);
    }
  }
}

const parenthesize = (type) => /\s/u.test(type) ? `(${type})` : type;

function optionalType(argument) {
  return argument.optional.enum === undefined
    ? `Option ${parenthesize(argument.type)}`
    : `${argument.optional.enum}.Arg`;
}

// The public function: its optional binders and its choice of host call.
export function optionalWrapper(operation, args) {
  const optional = optionalArguments(operation);
  const calls = hostCalls(operation);
  const required = args.slice(0, args.length - optional.length).map((argument) => argument.name);
  const binders = args.map((argument) => argument.optional === undefined ? argument : {
    ...argument,
    // `Option` is a Lean value, so only the handle inside it is lent to JavaScript.
    modalities: { ...argument.modalities, passing: "value" },
    // Qualified, because a parameter can itself be called `none`.
    type: `${optionalType(argument)} := _root_.Option.none`,
  });
  const value = ({ name, optional: { enum: choice } }) =>
    choice === undefined ? name : `(← Lean.Vir.JsValue.ofString ${name}.toString)`;
  const maybe = ({ name, optional: { enum: choice } }) =>
    `(← Lean.Vir.Js.UndefinedOr.ofOption ${choice === undefined ? name : `(← ${name}.mapM (Lean.Vir.JsValue.ofString ·.toString))`})`;
  let body = "";
  for (let count = optional.length; count > 0; count--) {
    const last = optional[count - 1];
    const passed = [...optional.slice(0, count - 1).map(maybe), value(last)];
    body += `if let .some ${last.name} := ${last.name} then\n    ` +
      `${[calls[count].lean.name, ...required, ...passed].join(" ")}\n  else `;
  }
  body += [calls[0].lean.name, ...required].join(" ");
  return { calls, binders, body: `do\n  ${body}` };
}
