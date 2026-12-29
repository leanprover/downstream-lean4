/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Derives JavaScript host providers for operations whose behavior is exactly
// the TypeScript member access: a method call, a getter read or a setter write
// on the receiver argument. Each provider is a literal member access in
// generated source, so no member name is looked up dynamically at runtime.

import { hostCalls } from "./optional-parameters.mjs";

const RESERVED = new Set([
  "arguments", "await", "break", "case", "catch", "class", "const", "continue",
  "debugger", "default", "delete", "do", "else", "enum", "eval", "export", "extends",
  "false", "finally", "for", "function", "if", "implements", "import", "in",
  "instanceof", "interface", "let", "new", "null", "package", "private", "protected",
  "public", "return", "static", "super", "switch", "this", "throw", "true", "try",
  "typeof", "undefined", "var", "void", "while", "with", "yield",
]);

const RECEIVER = "receiver";

function isPlainIdentifier(name) {
  return /^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(name) && !RESERVED.has(name);
}

function memberAccess(object, member) {
  return /^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(member)
    ? `${object}.${member}`
    : `${object}[${JSON.stringify(member)}]`;
}

function parameterNames(operation, args) {
  const used = new Set([RECEIVER]);
  return args.map((argument, index) => {
    // Lean escapes keyword binders as «name»; JavaScript may not need to.
    const leanName = argument.name.replace(/^«(.*)»$/u, "$1");
    const name = isPlainIdentifier(leanName) && !used.has(leanName) ? leanName : `arg${index}`;
    if (used.has(name)) throw new Error(`${operation.id} has a duplicate provider parameter ${name}`);
    used.add(name);
    return name;
  });
}

function literal(value, label) {
  if (value === null || ["string", "number", "boolean"].includes(typeof value)) {
    return JSON.stringify(value);
  }
  throw new Error(`${label} is not a JSON scalar literal`);
}

// Why an operation cannot be a generated forward, or null when it can.
// Protocol operations qualify only through a declared access, which the
// configuration validator has already checked against the same rules.
export function forwardIneligibility(operation) {
  const kind = operation.typescript?.kind;
  if (kind === "protocol") {
    return operation.access === undefined ? "protocol without a declared access" : null;
  }
  if (kind !== "method" && kind !== "property") return `TypeScript kind ${kind}`;
  if (operation.receiver?.kind !== "argument") return `receiver ${operation.receiver?.kind}`;
  if (operation.host.marker !== undefined) return `marker ${operation.host.marker}`;
  if (operation.activeEffect !== undefined) return "active effect";
  if (operation.semantics?.relation !== "preserving") {
    return `semantic relation ${operation.semantics?.relation}`;
  }
  const retained = [operation.receiver.argument, ...operation.arguments]
    .find((argument) => argument.modalities?.retention !== "call");
  if (retained !== undefined) {
    return `${retained.name} has retention ${retained.modalities?.retention}`;
  }
  return null;
}

// The JavaScript argument expressions of a method forward, in call order.
function methodArguments(operation, names, call) {
  const policy = operation.typescript.signaturePolicy;
  const omittedOptional = call.omittedOptionalParameters ?? policy.omittedOptionalParameters;
  const expressions = [];
  let next = 0;
  let omitted = null;
  const take = (parameter) => {
    if (next >= names.length) {
      throw new Error(`${operation.id} has too few Lean arguments for ${parameter}`);
    }
    return names[next++];
  };
  const push = (parameter, expression) => {
    if (omitted !== null) {
      throw new Error(`${operation.id} passes ${parameter} after omitted parameter ${omitted}`);
    }
    expressions.push(expression);
  };
  for (const parameter of operation.typescript.shape.args) {
    const name = parameter.name;
    if (parameter.rest) {
      if (policy.omittedRestParameters.includes(name)) {
        omitted ??= name;
        continue;
      }
      const fixed = policy.fixedRestParameters[name];
      if (fixed === undefined) throw new Error(`${operation.id} has an unbound rest parameter ${name}`);
      for (const _ of fixed) push(name, take(name));
      continue;
    }
    if (Object.hasOwn(policy.fixedArguments, name)) {
      push(name, literal(policy.fixedArguments[name], `${operation.id} fixed argument ${name}`));
      continue;
    }
    if (policy.omittedRequiredParameters.includes(name) ||
        (parameter.optional && omittedOptional.includes(name))) {
      omitted ??= name;
      continue;
    }
    push(name, take(name));
  }
  if (next !== names.length) {
    throw new Error(`${operation.id} leaves ${names.length - next} Lean arguments unused`);
  }
  return expressions;
}

function memberName(operation) {
  const member = operation.typescript.member;
  return member.slice(member.lastIndexOf(".") + 1);
}

// Renders a protocol operation's declared access. Constructors and statics
// name the host global directly, exactly as hand-written providers did.
function renderAccess(operation, names) {
  const access = operation.access;
  const params = `(${names.join(", ")})`;
  const [first, ...rest] = names;
  switch (access.kind) {
    case "method": {
      const leading = (access.leadingArguments ?? [])
        .map((value, index) => literal(value, `${operation.id} leading argument ${index}`));
      const passed = access.spreadLast
        ? [...rest.slice(0, -1), `...${rest.at(-1)}`]
        : rest;
      return `${params} => ${memberAccess(first, access.member)}(${[...leading, ...passed].join(", ")})`;
    }
    case "get":
      return `${first} => ${memberAccess(first, access.member)}`;
    case "new":
      return `${params} => new ${access.constructor}(${names.join(", ")})`;
    case "static":
      return `${params} => ${access.owner}.${access.member}(${names.join(", ")})`;
    case "global":
      return `() => requireGlobal(${JSON.stringify(operation.host.target)}, ${JSON.stringify(access.name)})`;
    case "call-global":
      return `${params} => globalThis.${access.name}(${names.join(", ")})`;
    case "brand": {
      const checks = access.brands.map(({ owner, getter }) =>
        `hasNativeGetterBrand(${first}, ${JSON.stringify(owner)}, ${JSON.stringify(getter)})`);
      return `${first} => ${checks.join(" || ")}`;
    }
  }
  throw new Error(`${operation.id} has access kind ${access.kind}`);
}

const REQUIRE_GLOBAL = `
function requireGlobal(target, name) {
  const value = globalThis[name];
  if (value === undefined || value === null) {
    throw new Error(\`\${target} requires globalThis.\${name}; non-browser hosts must pass explicit hostBindings\`);
  }
  return value;
}
`;

// Exported for hand-written providers that need the same brand test.
const NATIVE_GETTER_BRAND = `
// A native getter throws for any object without the class's internal slots,
// including an object that only inherits the prototype, and accepts instances
// from other realms. The constructor is looked up per call, so the module loads
// in hosts without a DOM, where every check fails.
export function hasNativeGetterBrand(value, constructorName, getterName) {
  const constructor = globalThis[constructorName];
  const prototype = typeof constructor === "function" ? constructor.prototype : undefined;
  if (prototype === null || typeof prototype !== "object") return false;
  const getter = Object.getOwnPropertyDescriptor(prototype, getterName)?.get;
  if (typeof getter !== "function") return false;
  try {
    Reflect.apply(getter, value, []);
    return true;
  } catch {
    return false;
  }
}
`;

// Render the primary target by default. It need not be the shortest call.
export function renderForward(operation, call) {
  const reason = forwardIneligibility(operation);
  if (reason !== null) throw new Error(`${operation.id} is not a forward: ${reason}`);
  call ??= hostCalls(operation).find(({ target }) => target === operation.host.target);
  const names = parameterNames(operation, call.arguments);
  if (operation.typescript.kind === "protocol") return renderAccess(operation, names);
  const member = memberName(operation);
  const target = memberAccess(RECEIVER, member);
  const params = [RECEIVER, ...names].join(", ");
  if (operation.typescript.kind === "property") {
    if (operation.typescript.accessor === "get") {
      if (names.length !== 0) throw new Error(`${operation.id} getter takes arguments`);
      return `${RECEIVER} => ${target}`;
    }
    if (operation.typescript.accessor === "set") {
      if (names.length !== 1) throw new Error(`${operation.id} setter takes ${names.length} arguments`);
      return `(${params}) => { ${target} = ${names[0]}; }`;
    }
    throw new Error(`${operation.id} has accessor ${operation.typescript.accessor}`);
  }
  const invocation = `${target}(${methodArguments(operation, names, call).join(", ")})`;
  return `(${params}) => ${operation.typescript.signaturePolicy.discardResult ? `{ ${invocation}; }` : invocation}`;
}

export function forwardOperations(operations) {
  return operations.filter((operation) => forwardIneligibility(operation) === null);
}

export function renderProviderForwards(providers, operations) {
  const entries = forwardOperations(operations).flatMap((operation) =>
    hostCalls(operation).map((call) => [call.target, renderForward(operation, call)]))
    .sort(([left], [right]) => (left < right ? -1 : left > right ? 1 : 0));
  const seen = new Set();
  for (const [target] of entries) {
    if (seen.has(target)) throw new Error(`generated providers repeat target ${target}`);
    seen.add(target);
  }
  const body = entries
    .map(([target, source]) => `  ${JSON.stringify(target)}: ${source},`)
    .join("\n");
  const uses = (name) => entries.some(([, source]) => source.includes(`${name}(`));
  const helper = [
    uses("requireGlobal") ? REQUIRE_GLOBAL : "",
    uses("hasNativeGetterBrand") ? NATIVE_GETTER_BRAND : "",
  ].join("");
  return `/*\nCopyright (c) 2026 Lean FRO LLC. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthor: Emilio J. Gallego Arias\n*/\n\n// Generated by scripts/bindings/generate-lean-bindings.mjs. Do not edit.\n// Each provider is the exact member access its binding record declares.\n${helper}\nexport const ${providers.export} = Object.freeze({\n${body}\n});\n`;
}
