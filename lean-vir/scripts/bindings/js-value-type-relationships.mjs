/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Deliberately bounded: Array relationships, native pair projections, NodeList
// array conversion, dynamic object results, closed String narrowing and selected
// Promise signatures,
// not arbitrary TS generic subtyping or runtime payload validation.
// Check the upstream binder and its occurrences before checking the configured
// Lean types. A reviewed "preserving" label is not evidence of this relationship.
export function validateJsValueTypeRelationships(protocol, symbols) {
  const arrayOperation = new Map([
    ["js.array.empty", "Array"],
    ["js.array.push", "Array.push"],
    ["js.array.map", "Array.map"],
    ["js.array.filter", "Array.filter"],
    ["js.array.find", "Array.find"],
    ["js.array.some", "Array.some"],
    ["js.array.every", "Array.every"],
    ["js.array.forEach", "Array.forEach"],
    ["js.array.join", "Array.join"],
    ["js.array.length", "Array.length"],
    ["js.array.item", "Array"],
  ]).get(protocol.target);
  const tuplePosition = { "js.tuple2.first": 0, "js.tuple2.second": 1 }[protocol.target];
  const promiseOperation = {
    "js.promise.resolve": "resolve",
    "js.promise.thenValue": "value",
    "js.promise.thenPromise": "promise",
    "js.promise.thenVoid": "void",
    "js.promise.thenValueWithRejection": "both-value",
    "js.promise.thenVoidWithRejection": "both-void",
    "js.promise.catchValue": "catch-value",
    "js.promise.catchPromise": "catch-promise",
  }[protocol.target];
  const dynamicContract = {
    "js.object.get": "dynamic property result",
    "js.string.fromAny": "closed String narrowing",
    "js.number.fromAny": "closed Number narrowing",
    "js.boolean.fromAny": "closed Boolean narrowing",
    "js.string.isString": "closed String predicate",
    "js.number.isNumber": "closed Number predicate",
    "js.boolean.isBoolean": "closed Boolean predicate",
    "js.function.isFunction": "closed Function predicate",
  }[protocol.target];
  const nodeListConversion = protocol.target === "js.nodeList.toArray";
  if (arrayOperation === undefined && tuplePosition === undefined && dynamicContract === undefined &&
      promiseOperation === undefined && !nodeListConversion) return;

  const label = dynamicContract ?? (nodeListConversion ? "VIR NodeList-to-Array element" :
    promiseOperation !== undefined ? "TypeScript Promise<T> selected subset" :
    arrayOperation === undefined ? "tuple [A, B] position" : "TypeScript Array<T> element");
  const require = (condition, detail) => {
    if (!condition) throw new Error(`${protocol.id}: ${label} relationship violated: ${detail}`);
  };
  const parameters = protocol.typeParameters ?? [];
  // These bounded contracts spell primitive constants without qualification.
  // Reject capture before textual comparison; renaming a binder to Float must
  // not turn Array.push's numeric result into its caller-selected element type.
  for (const parameter of parameters) {
    require(!["Float", "String", "Bool", "Unit"].includes(parameter),
      `type parameter ${parameter} shadows a fixed Lean type; choose a distinct name`);
  }
  const immediate = (lean) => ({ lean, representation: "immediate" });
  const resource = (lean) => ({ lean, representation: "js-resource" });
  const jsType = (inner) => resource(`Lean.Vir.Js ${inner}`);
  const string = resource("Lean.Vir.Js.String");
  const group = (type) => type.includes(" ") ? `(${type})` : type;
  const arrayType = (element) => resource(`Lean.Vir.Js.Array ${group(element)}`);
  const ternaryCallbackType = (first, second, third, output) => {
    const args = [first, second, third, output].map(group).join(" ");
    return resource(`Lean.Vir.Js.Function3 ${args}`);
  };
  const undefinedOrType = (inner) => resource(`Lean.Vir.Js.UndefinedOr ${group(inner)}`);
  const checkType = (actual, expected, position) => {
    for (const [key, value] of Object.entries(expected)) {
      require(actual?.[key] === value, `${position} ${key} must be ${value}, got ${actual?.[key]}`);
    }
  };
  const checkSignature = (args, result, receiver = true) => {
    require(protocol.arguments.length === args.length, `expected ${args.length} runtime arguments`);
    args.forEach((type, index) => checkType(protocol.arguments[index].type, type, `argument ${index}`));
    if (receiver && args.length > 0) require(protocol.arguments[0].role === "receiver", "argument 0 must be the receiver");
    checkType(protocol.result.type, result, "result");
  };

  if (nodeListConversion) {
    require(protocol.upstreamRelation.kind === "vir-owned", "must remain a VIR-owned conversion");
    require(parameters.length === 1, "input and output must share one element parameter");
    const [element] = parameters;
    checkSignature([resource(`Lean.Vir.Js.NodeList ${element}`)], arrayType(element));
    return;
  }

  if (promiseOperation !== undefined) {
    const resolve = promiseOperation === "resolve";
    const catching = promiseOperation.startsWith("catch-");
    const voidResult = promiseOperation.endsWith("void");
    const both = promiseOperation.startsWith("both-");
    const member = resolve ? "PromiseConstructor.resolve" : catching ? "Promise.catch" : "Promise.then";
    require(protocol.upstreamRelation.kind === "upstream-adapter" &&
      protocol.upstreamRelation.member === member, `must reference ${member}`);
    checkPromiseDeclaration(symbols, member, require);
    const promise = (inner) => resource(`Lean.Vir.Js.Promise ${inner}`);
    if (resolve) {
      require(parameters.length === 2, "resolve needs separate input and fulfillment parameters");
      const [input, output] = parameters;
      require(protocol.proofParameters?.length === 1 &&
        protocol.proofParameters[0] === `Lean.Vir.Js.Promise.Awaited ${input} ${output}`,
      "the fulfillment view must be selected by Awaited");
      require(protocol.viewParameters?.length === 2 &&
        parameters.every(parameter => protocol.viewParameters.includes(parameter)),
      "resolve must erase both views at the host boundary");
      checkSignature([resource(input)], promise(output), false);
      return;
    }
    require(parameters.length === (catching || voidResult ? 1 : 2),
      "receiver and selected result need correlated parameters; rejection input is always Any");
    const [input, output] = parameters;
    const result = promise(voidResult ? "Lean.Vir.Js.Undefined" : catching ? input : output);
    const callbackValue = catching ? input : output;
    const returnsPromise = promiseOperation.endsWith("promise");
    const callbackResult = voidResult ? "Unit" :
      returnsPromise ? promise(callbackValue).lean : callbackValue;
    const callback = (argument) => {
      const args = `${group(argument)} ${group(callbackResult)}`;
      return resource(`Lean.Vir.Js.Function1 ${args}`);
    };
    const args = [promise(input), callback(catching ? "Lean.Vir.Js.Any" : input)];
    if (both) args.push(callback("Lean.Vir.Js.Any"));
    checkSignature(args, result);
    return;
  }

  if (dynamicContract !== undefined) {
    require(protocol.upstreamRelation.kind === "vir-owned", "must remain a VIR-owned dynamic operation");
    const any = resource("Lean.Vir.Js.Any");
    if (protocol.target === "js.object.get") {
      require(parameters.length === 1, "only the receiver may be polymorphic; a dynamic key cannot determine a result parameter");
      checkSignature([resource(parameters[0]), string], any);
    } else {
      require(parameters.length === 0, "the predicate checks a fixed primitive only, never an arbitrary phantom");
      const result = {
        "js.string.fromAny": string,
        "js.number.fromAny": jsType("Float"),
        "js.boolean.fromAny": jsType("Bool"),
      }[protocol.target] ?? immediate("Bool");
      checkSignature([any], result, false);
    }
    return;
  }

  if (tuplePosition !== undefined) {
    require(parameters.length === 2, "each tuple position needs its own parameter");
    const [first, second] = parameters;
    checkSignature([resource(`Lean.Vir.Js.Tuple2 ${first} ${second}`)], resource(parameters[tuplePosition]));
    return;
  }

  require(protocol.upstreamRelation.kind === "upstream-adapter" &&
    protocol.upstreamRelation.member === arrayOperation, `must reference ${arrayOperation}`);
  const array = symbols?.get("Array");
  require(array?.kind === "interface" && array.typeParameters?.length === 1,
    "upstream must declare exactly one Array type parameter");
  const parameter = array.typeParameters[0];
  require(parameter.constraint === undefined && parameter.default === undefined,
    "constrained/defaulted upstream parameters are not supported by this lane");
  const element = (shape) => shape?.kind === "ref" && shape.id === parameter.name &&
    (shape.args ?? []).length === 0;
  const number = (shape) => shape?.kind === "primitive" && shape.name === "number";
  require(array.indexSignatures?.length === 1, "upstream must have one numeric index signature");
  const indexer = array.indexSignatures[0];
  require(indexer.kind === "function" && indexer.effect === "pure" &&
    indexer.args.length === 1 && number(indexer.args[0].type) &&
    !indexer.args[0].optional && !indexer.args[0].rest && element(indexer.result),
  "upstream [n: number]: T must return the receiver's T (unchecked-index lane)");
  const genericPredicate = new Set([
    "js.array.map", "js.array.filter", "js.array.find", "js.array.some", "js.array.every",
  ]);
  require(parameters.length === (genericPredicate.has(protocol.target) ? 2 : 1),
    genericPredicate.has(protocol.target)
      ? "receiver, callback and result must use exactly correlated input/output parameters"
      : "receiver/item/result must share one parameter, never independent parameters");
  const [leanElement] = parameters;
  const receiver = arrayType(leanElement);
  const value = resource(leanElement);
  const jsNumber = jsType("Float");

  switch (protocol.target) {
    case "js.array.empty":
      checkSignature([], receiver);
      break;
    case "js.array.push": {
      const push = symbols.get("Array.push");
      require(push?.optional !== true, "upstream Array.push must not be optional");
      const shape = push?.shape;
      require(push?.typeParameters?.length === 0 && shape?.kind === "function" && shape.effect === "pure" &&
        shape.args.length === 1 && shape.args[0].rest && !shape.args[0].optional &&
        shape.args[0].type.kind === "array" && element(shape.args[0].type.element) && number(shape.result),
      "upstream push(...items: T[]): number must use the receiver's T; only one-item arity is supported");
      checkSignature([receiver, value], immediate("Float"));
      break;
    }
    case "js.array.map": {
      const map = symbols.get("Array.map");
      const [output] = map?.typeParameters ?? [];
      const shape = map?.shape;
      require(map?.optional !== true, "upstream Array.map must not be optional");
      require(map?.kind === "method" && map.typeParameters?.length === 1 &&
        output.constraint === undefined && output.default === undefined && output.name !== parameter.name,
      "upstream Array.map must introduce one unconstrained output parameter");
      const callback = shape?.args?.[0]?.type;
      require(shape?.kind === "function" && shape.effect === "pure" && shape.args.length === 2 &&
        !shape.args[0].optional && !shape.args[0].rest && callback?.kind === "function" &&
        callback.effect === "pure" && callback.args.length === 3 &&
        !callback.args.some((argument) => argument.optional || argument.rest) &&
        element(callback.args[0].type) && number(callback.args[1].type) &&
        callback.args[2].type?.kind === "array" && element(callback.args[2].type.element) &&
        callback.result?.kind === "ref" && callback.result.id === output.name &&
        (callback.result.args ?? []).length === 0 && shape.args[1].optional && !shape.args[1].rest &&
        shape.args[1].type?.kind === "opaque" && shape.args[1].type.name === "any" &&
        shape.result?.kind === "array" && shape.result.element?.kind === "ref" &&
        shape.result.element.id === output.name && (shape.result.element.args ?? []).length === 0,
      "upstream map<U>(value: T, index: number, array: T[], thisArg?: any): U[] must preserve T and U");
      require(parameters.length === 2, "receiver, ternary callback and result need correlated input/output parameters");
      const [input, result] = parameters;
      checkSignature([arrayType(input), ternaryCallbackType(
        input, jsNumber.lean, arrayType(input).lean, result,
      )], arrayType(result));
      break;
    }
    case "js.array.filter":
    case "js.array.find":
    case "js.array.some":
    case "js.array.every": {
      const method = symbols.get(arrayOperation);
      require(method?.optional !== true, `upstream ${arrayOperation} must not be optional`);
      const shapes = method?.shape?.kind === "union" ? method.shape.options : [method?.shape];
      const ordinary = shapes.filter((shape) => {
        const callback = shape?.args?.[0]?.type;
        return shape?.kind === "function" && shape.effect === "pure" && shape.args.length === 2 &&
          !shape.args[0].optional && !shape.args[0].rest && callback?.kind === "function" &&
          callback.effect === "pure" && callback.args.length === 3 &&
          !callback.args.some((argument) => argument.optional || argument.rest) &&
          element(callback.args[0].type) && number(callback.args[1].type) &&
          callback.args[2].type?.kind === "array" && element(callback.args[2].type.element) &&
          callback.result?.kind === "opaque" && callback.result.name === "unknown" &&
          shape.args[1].optional && !shape.args[1].rest &&
          shape.args[1].type?.kind === "opaque" && shape.args[1].type.name === "any";
      });
      require(ordinary.length === 1,
        `upstream ${arrayOperation} must have exactly one ordinary three-argument unknown-result predicate overload`);
      const [input, callbackResult] = parameters;
      const callback = ternaryCallbackType(
        input, jsNumber.lean, arrayType(input).lean, callbackResult,
      );
      const shape = ordinary[0];
      if (protocol.target === "js.array.filter") {
        require(shape.result?.kind === "array" && element(shape.result.element),
          "upstream filter ordinary overload must return T[]");
        checkSignature([arrayType(input), callback], arrayType(input));
      } else if (protocol.target === "js.array.find") {
        require(shape.result?.kind === "option" && shape.result.absence === "undefined" && element(shape.result.element),
          "upstream find ordinary overload must return T | undefined");
        checkSignature([arrayType(input), callback], undefinedOrType(input));
      } else {
        require(shape.result?.kind === "primitive" && shape.result.name === "boolean",
          `upstream ${arrayOperation} ordinary overload must return boolean`);
        checkSignature([arrayType(input), callback], immediate("Bool"));
      }
      break;
    }
    case "js.array.forEach": {
      const method = symbols.get("Array.forEach");
      const shape = method?.shape;
      const callback = shape?.args?.[0]?.type;
      require(method?.optional !== true && shape?.kind === "function" && shape.effect === "pure" &&
        shape.args.length === 2 && !shape.args[0].optional && !shape.args[0].rest &&
        callback?.kind === "function" && callback.effect === "pure" && callback.args.length === 3 &&
        !callback.args.some((argument) => argument.optional || argument.rest) &&
        element(callback.args[0].type) && number(callback.args[1].type) &&
        callback.args[2].type?.kind === "array" && element(callback.args[2].type.element) &&
        callback.result?.kind === "primitive" && callback.result.name === "void" &&
        shape.args[1].optional && !shape.args[1].rest && shape.args[1].type?.kind === "opaque" &&
        shape.args[1].type.name === "any" && shape.result?.kind === "primitive" && shape.result.name === "void",
      "upstream forEach(callback: (value: T, index: number, array: T[]) => void, thisArg?: any): void must preserve T");
      checkSignature([receiver, ternaryCallbackType(value.lean, jsNumber.lean, receiver.lean, "Unit")],
        { lean: "Unit", representation: "immediate" });
      break;
    }
    case "js.array.join": {
      const method = symbols.get("Array.join");
      const shape = method?.shape;
      require(method?.optional !== true && method?.typeParameters?.length === 0 &&
        shape?.kind === "function" && shape.effect === "pure" && shape.args.length === 1 &&
        shape.args[0].optional && !shape.args[0].rest && shape.args[0].type?.kind === "primitive" &&
        shape.args[0].type.name === "string" && shape.result?.kind === "primitive" && shape.result.name === "string",
      "upstream join(separator?: string): string must retain its optional string separator");
      checkSignature([receiver, undefinedOrType(string.lean)], string);
      break;
    }
    case "js.array.item":
      checkSignature([receiver, immediate("Float")], value);
      break;
    case "js.array.length":
      require(symbols.get("Array.length")?.optional !== true, "upstream Array.length must not be optional");
      require(number(symbols.get("Array.length")?.accessors?.get), "upstream length getter must return number");
      checkSignature([receiver], immediate("Float"));
      break;
  }
}

// Recognize the pinned declaration's relationships before checking Lean policy.
// Binder/argument spelling is irrelevant; unsupported overloads, defaults and
// constraints fail closed. This is not a general TS assignability algorithm.
function checkPromiseDeclaration(symbols, member, require) {
  const isRef = (shape, name) => shape?.kind === "ref" && shape.id === name &&
    (shape.args ?? []).length === 0;
  const opaque = (shape, name) => shape?.kind === "opaque" && shape.name === name;
  const applied = (shape, name, element) => shape?.kind === "ref" && shape.id === name &&
    shape.args?.length === 1 && element(shape.args[0]);
  const union = (shape, left, right) => shape?.kind === "union" && shape.options.length === 2 &&
    ((left(shape.options[0]) && right(shape.options[1])) ||
     (right(shape.options[0]) && left(shape.options[1])));
  const method = symbols?.get(member);
  require(method?.optional !== true, `upstream ${member} must not be optional`);
  if (member === "PromiseConstructor.resolve") {
    const shapes = method?.shape?.kind === "union" ? method.shape.options : [];
    require(method?.kind === "method" && method.owner === "PromiseConstructor",
      "upstream resolve must be a Promise constructor method");
    const unary = shapes.filter(shape => shape.kind === "function" && shape.effect === "pure" &&
      shape.args.length === 1 && !shape.args[0].optional && !shape.args[0].rest &&
      shape.args[0].name !== "this");
    const resolves = (shape, accepts) => {
      const parameter = shape.result?.args?.[0]?.args?.[0]?.id;
      return parameter !== undefined &&
        applied(shape.result, "Promise", result => applied(result, "Awaited", t => isRef(t, parameter))) &&
        accepts(shape.args[0].type, parameter);
    };
    require(unary.length === 2 &&
      unary.some(shape => resolves(shape, isRef)) &&
      unary.some(shape => resolves(shape, (argument, parameter) => union(argument,
        t => isRef(t, parameter), t => applied(t, "PromiseLike", inner => isRef(inner, parameter))))),
    "upstream resolve must return Promise<Awaited<T>> for T and T | PromiseLike<T>");
    return;
  }
  const promise = symbols?.get("Promise");
  require(promise?.kind === "interface" && promise.typeParameters?.length === 1,
    "upstream Promise must have one type parameter");
  const parameter = promise.typeParameters[0];
  require(parameter.constraint === undefined && parameter.default === undefined,
    "upstream Promise parameter must be unconstrained and have no default");
  const catching = member === "Promise.catch";
  const parameters = method?.typeParameters;
  require(method?.kind === "method" && parameters?.length === (catching ? 1 : 2),
    "unexpected upstream method type parameters");
  require(parameters.every((p) => p.constraint === undefined) &&
    new Set([parameter.name, ...parameters.map((p) => p.name)]).size === parameters.length + 1,
  "upstream method parameters must be unconstrained and must not shadow the receiver");
  require(catching ? opaque(parameters[0].default, "never") :
    isRef(parameters[0].default, parameter.name) && opaque(parameters[1].default, "never"),
  "unsupported upstream method defaults");
  const shape = method.shape;
  require(shape?.kind === "function" && shape.effect === "pure" &&
    shape.args.length === (catching ? 1 : 2), "unexpected upstream method arity or overloads");
  const handler = (argument, input, output) => {
    const fn = argument?.type?.element;
    // TypeScript's explicit this describes the receiver, not a runtime argument.
    require(!fn?.args?.some((arg) => arg.name === "this"),
      "upstream callback this parameters are not supported");
    return argument?.optional && !argument.rest && argument.type.kind === "option" &&
      argument.type.absence === "nullish" && fn?.kind === "function" && fn.effect === "pure" &&
      fn.args.length === 1 && !fn.args[0].optional && !fn.args[0].rest && input(fn.args[0].type) &&
      union(fn.result, (s) => isRef(s, output),
        (s) => applied(s, "PromiseLike", (t) => isRef(t, output)));
  };
  const output = parameters[0].name;
  require(handler(shape.args[0], (s) => catching ? opaque(s, "any") : isRef(s, parameter.name), output),
    "upstream handler must preserve its input and R | PromiseLike<R> result");
  if (!catching) require(handler(shape.args[1], (s) => opaque(s, "any"), parameters[1].name),
    "upstream rejection handler must accept any and preserve its own result parameter");
  require(applied(shape.result, "Promise", (s) => union(s,
    (t) => isRef(t, catching ? parameter.name : output),
    (t) => isRef(t, catching ? output : parameters[1].name))),
  "upstream result must be Promise<T | R> for catch or Promise<R1 | R2> for then");
}
