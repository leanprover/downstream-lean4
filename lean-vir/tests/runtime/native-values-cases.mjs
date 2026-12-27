/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { readIrPackageInfo } from "../../scripts/packages/irpkg-format.mjs";
import { assert, generateIrPackage, join, readFile, writeRuntimeFixture } from "./shared.mjs";

export async function runNativeValuesSmoke({ freshDir, wasmBytes }) {
  const source = join(freshDir, "FreshNativeValues.lean");
  const pkg = join(freshDir, "native-values.irpkg");
  await writeRuntimeFixture(source, "FreshNativeValues.lean");
  await generateIrPackage("FreshNativeValues", source, pkg);
  const packageBytes = await readFile(pkg);
  const imports = readIrPackageInfo(packageBytes).manifest.hostImports;
  for (const [name, valueArgs] of [
    ["call2", 3], ["call3", 4], ["call3Void", 4],
  ]) {
    const target = `js.function.${name}`;
    const entry = imports.find(entry => entry.target === target);
    assert.ok(entry, `missing host import ${target}`);
    assert.equal(entry.erasedPrefixArgs, 0, `${target} has a monomorphic host signature`);
    assert.equal(entry.args.length, valueArgs, `${target} has only JS values in its public signature`);
    assert.equal(entry.arity, valueArgs + 1, `${target} IR arity includes JS values and the IO world`);
  }
  const runtime = await createVirRuntimeFactory({ wasmBytes }).createRuntime({
    irPackageSet: [packageBytes],
  });
  try {
    const fulfilledValue = {};
    let resolveFirst;
    const pending = new Promise(resolve => { resolveFirst = resolve; });
    const native = Promise.resolve(fulfilledValue);
    assert.equal(runtime.call("promiseResolve", native), native);
    assert.equal(await runtime.call("promiseResolve", fulfilledValue), fulfilledValue);
    const textPromise = Promise.resolve("  exact  ");
    assert.equal(await runtime.call("promiseResolveKnown", textPromise), "exact");
    assert.equal(await runtime.call("promiseResolveOptional", textPromise), "exact");
    assert.equal(await runtime.call("promiseResolveOptional", undefined), undefined);
    const joined = runtime.call("promiseAll", [pending, native]);
    resolveFirst("first");
    const joinedValues = await joined;
    assert.equal(joinedValues[0], "first");
    assert.equal(joinedValues[1], fulfilledValue);
    assert.deepEqual(await runtime.call("promiseAll", []), []);

    const rejection = { get then() { throw new Error("reasons are never assimilated"); } };
    const exactReason = error => error === rejection;
    assert.equal(await runtime.call("promiseReject", rejection).then(() => false, exactReason), true);
    assert.equal(await runtime.call("promiseAll", [native, Promise.reject(rejection)])
      .then(() => false, exactReason), true);
    const recovery = runtime.call("promiseCatch", Promise.reject(rejection), reason => {
      assert.equal(reason, rejection);
      return native;
    });
    assert.equal(await recovery, fulfilledValue);
    assert.equal(await runtime.call("promiseCatch", native, () => {
      assert.fail("a fulfilled promise skips the rejection handler");
    }), fulfilledValue);

    assert.deepEqual(runtime.call("parseJson", '{"a":[null,false,2]}'), { a: [null, false, 2] });
    assert.equal(runtime.call("parseJson", '"\\ud800"'), "\ud800");
    assert.throws(() => runtime.call("parseJson", "{"), SyntaxError);
    assert.equal(runtime.call("parseJson", "false"), false, "native parse failure leaves the runtime callable");
    assert.equal(runtime.call("isArray", []), true);
    assert.equal(runtime.call("isArray", new Uint8Array()), false);
    assert.equal(runtime.call("isArray", null), false);
    for (const value of [undefined, null, false, 1, 2n, "text", Symbol(), () => {}, native])
      assert.equal(runtime.call("nativeTypeof", value), typeof value);

    const object = Object.assign(Object.create({ inherited: 1 }), { z: 0, 3: 1, 1: 2 });
    Object.defineProperty(object, "hidden", { value: undefined });
    object[Symbol()] = 3;
    assert.deepEqual(runtime.call("objectKeys", object), ["1", "3", "z"]);
    assert.equal(runtime.call("objectHasOwn", object, "hidden"), true);
    assert.equal(runtime.call("objectHasOwn", object, "inherited"), false);

    assert.equal(runtime.call("stringEqual", "\ud800", "\ud801"), false);
    assert.equal(runtime.call("stringConcat", "\ud800", "\udfff"), "\ud800\udfff");
    assert.equal(runtime.call("stringSlice", "a😀z", 1, 2), "\ud83d");
    assert.equal(runtime.call("stringSlice", "abc", -1, undefined), "c");
    assert.equal(runtime.call("stringIncludes", "a\ud800b", "\ud800"), true);
    assert.equal(runtime.call("stringStartsWith", "abc", "ab"), true);
    assert.equal(runtime.call("stringEndsWith", "abc", "bc"), true);
    assert.equal(runtime.call("stringTrim", " \tword\n"), "word");
    assert.equal(runtime.call("stringToLowerCase", "İ"), "i\u0307");
    assert.equal(runtime.call("stringToUpperCase", "ß"), "SS");
    assert.equal(runtime.call("numberString", 255, 16), "ff");
    assert.equal(runtime.call("numberString", -0, undefined), "0");
    assert.equal(runtime.call("natString", 255n, 16), "ff");
    assert.throws(() => runtime.call("numberString", 1, 1), RangeError);
    for (const value of [undefined, null, false, -0, NaN, Infinity, 2n ** 256n, "\ud800"])
      assert.equal(runtime.call("interpolate", value), `value:${value}!`);
    const interpolationEvents = [];
    const firstInterpolation = () => {
      interpolationEvents.push("first callback");
      return { [Symbol.toPrimitive]() { interpolationEvents.push("first primitive"); return "first"; } };
    };
    const secondInterpolation = () => {
      interpolationEvents.push("second callback");
      return { [Symbol.toPrimitive]() { interpolationEvents.push("second primitive"); return "second"; } };
    };
    assert.equal(runtime.call("interpolateSequence", firstInterpolation, secondInterpolation), "first|second");
    assert.deepEqual(interpolationEvents,
      ["first callback", "first primitive", "second callback", "second primitive"]);
    const interpolationFailure = new Error("exact interpolation failure");
    let secondInterpolationCalls = 0;
    assert.throws(() => runtime.call("interpolateSequence", () => ({
      [Symbol.toPrimitive]() { throw interpolationFailure; },
    }), () => { secondInterpolationCalls++; return "unreached"; }), error => error === interpolationFailure);
    assert.equal(secondInterpolationCalls, 0, "a failing first ToPrimitive prevents the second callback");
    assert.throws(() => runtime.call("interpolate", Symbol("native symbol")), TypeError);

    for (const value of ["", "\ud800"]) {
      assert.equal(runtime.call("isString", value), true);
      assert.equal(runtime.call("narrowString", value), value);
      assert.equal(runtime.call("castString", value), value);
    }
    for (const value of [-0, NaN, Infinity, -Infinity]) {
      assert.equal(runtime.call("isNumber", value), true);
      assert.ok(Object.is(runtime.call("narrowNumber", value), value));
      assert.ok(Object.is(runtime.call("castNumber", value), value));
    }
    for (const value of [false, true]) {
      assert.equal(runtime.call("isBoolean", value), true);
      assert.equal(runtime.call("narrowBoolean", value), value);
      assert.equal(runtime.call("castBoolean", value), value);
    }
    // A React host can pass `retry={failed && onRetry}`, so false must not look like a callback.
    for (const value of [() => { throw new Error("not called"); }, class {}])
      assert.equal(runtime.call("isFunction", value), true);
    for (const value of [false, null, undefined, "text", { call() {} }])
      assert.equal(runtime.call("isFunction", value), false);
    // USize and ISize have 32 bits in Wasm, so native Lean cannot be the oracle for their limits.
    for (const [value, expected] of [
      [404.9, "404,404"], [-1.5, "0,-1"], [2 ** 31, "2147483648,2147483647"],
      [2 ** 32, "4294967295,2147483647"], [-(2 ** 31) - 1, "0,-2147483648"],
      [Infinity, "4294967295,2147483647"], [-Infinity, "0,-2147483648"], [NaN, "0,0"],
    ]) assert.equal(runtime.call("floatToMachineIntegers", value), expected);
    let failedNarrowingConversions = 0;
    const failedNarrowingValue = {
      valueOf() { failedNarrowingConversions++; return 1; },
      toString() { failedNarrowingConversions++; return "text"; },
      [Symbol.toPrimitive]() { failedNarrowingConversions++; return true; },
    };
    const failedNarrowingProxy = new Proxy(failedNarrowingValue, {
      get() { throw new Error("narrowing must not enter a proxy trap"); },
    });
    for (const value of [new String("text"), new Number(1), new Boolean(false), null, undefined,
      failedNarrowingValue, failedNarrowingProxy]) {
      for (const [predicate, narrow, cast] of [
        ["isString", "narrowString", "castString"],
        ["isNumber", "narrowNumber", "castNumber"],
        ["isBoolean", "narrowBoolean", "castBoolean"],
      ]) {
        assert.equal(runtime.call(predicate, value), false);
        assert.equal(runtime.call(cast, value), null);
        assert.throws(() => runtime.call(narrow, value), TypeError);
      }
    }
    assert.equal(failedNarrowingConversions, 0,
      "failed narrowings and casts preserve the exact object without coercion or property access");

    const sparse = [, "present"];
    const findVisits = [];
    assert.equal(runtime.call("arrayFind", sparse, (value, index, source) => {
      findVisits.push([value, index, source]);
      return false;
    }), undefined);
    assert.deepEqual(findVisits, [[undefined, 0, sparse], ["present", 1, sparse]],
      "native find visits sparse holes with its source array");
    assert.deepEqual(runtime.call("arrayFilter", [0, 1, 2], value => value ? "truthy" : ""), [1, 2]);
    const someVisits = [];
    assert.equal(runtime.call("arraySome", [0, 1, 2], value => {
      someVisits.push(value);
      return value === 1 ? { truthy: true } : 0;
    }), true);
    assert.deepEqual(someVisits, [0, 1], "native some short-circuits on a non-Bool truthy value");
    const everyVisits = [];
    assert.equal(runtime.call("arrayEvery", [1, 0, 2], value => {
      everyVisits.push(value);
      return value;
    }), false);
    assert.deepEqual(everyVisits, [1, 0], "native every short-circuits on a falsey generic value");
    assert.equal(runtime.call("arrayJoin", ["left", null, undefined, , "right"], undefined), "left,,,,right");
    assert.equal(runtime.call("arrayJoin", ["left", null, undefined, , "right"], "|"), "left||||right");
    const joinFailure = new Error("exact join failure");
    assert.throws(() => runtime.call("arrayJoin", [{ toString() { throw joinFailure; } }], ","),
      error => error === joinFailure);
    const forEachVisits = [];
    assert.equal(runtime.call("arrayForEach", sparse, function (value, index, source) {
      forEachVisits.push([arguments.length, value, index, source, this]);
      return { ignored: true };
    }), undefined);
    assert.deepEqual(forEachVisits, [[3, "present", 1, sparse, undefined]],
      "forEach skips holes and its void callback conversion discards the native return");
    const voidCalls = [];
    assert.equal(runtime.call("binaryVoid", function (left, right) {
      voidCalls.push([arguments.length, left, right, this]);
      return { ignored: true };
    }, "left", "right"), undefined);
    assert.deepEqual(voidCalls, [[2, "left", "right", undefined]],
      "ofLean2Void retains the exact binary argument shape and discards its result");
    const arrayFailure = new Error("exact array predicate failure");
    assert.throws(() => runtime.call("arrayFilter", [1], () => { throw arrayFailure; }),
      error => error === arrayFailure);
    for (const [method, a, b, expected] of [
      ["Add", 0.1, 0.2, 0.1 + 0.2], ["Sub", 1, 2, -1], ["Mul", -0, 2, -0],
      ["Div", 1, 0, Infinity], ["Rem", -5, 2, -1], ["Equal", NaN, NaN, false],
      ["Equal", -0, 0, true], ["Lt", NaN, 1, false], ["Le", Infinity, Infinity, true],
    ]) assert.ok(Object.is(runtime.call(`number${method}`, a, b), expected));
    assert.ok(Object.is(runtime.call("numberNeg", 0), -0));
    assert.equal(runtime.call("numberIsNaN", NaN), true);
    assert.equal(runtime.call("numberIsFinite", Infinity), false);
    assert.equal(runtime.call("numberIsInteger", 1.5), false);
    const large = 2n ** 256n + 1n;
    assert.equal(runtime.call("natAdd", large, large), large + large);
    assert.equal(runtime.call("natMul", large, large), large * large);
    assert.equal(runtime.call("natEqual", large, large), true);
    assert.equal(runtime.call("natLt", large, large + 1n), true);
    assert.equal(runtime.call("natLe", large, large), true);
    assert.equal(runtime.call("booleanNot", true), false);
    assert.equal(runtime.call("booleanEqual", true, false), false);
    for (let arity = 0; arity <= 3; arity++) {
      const args = [undefined, Object.freeze({ exact: true }), "\ud800"].slice(0, arity);
      const result = Object.freeze({ result: arity });
      let calls = 0;
      const fn = function (...actual) {
        calls++;
        assert.equal(this, undefined);
        assert.deepEqual(actual, args);
        return result;
      };
      assert.equal(runtime.call(`call${arity}`, fn, ...args), result);
      assert.equal(runtime.call(`call${arity}`, () => undefined, ...args), undefined);
      const promise = Promise.resolve(result);
      assert.equal(runtime.call(`call${arity}`, () => promise, ...args), promise);
      assert.equal(runtime.call(`call${arity}Void`, fn, ...args), undefined);
      assert.equal(calls, 2, "exact call count and void discards only the result");
      const failure = new Error(`call${arity} failure`);
      for (const suffix of ["", "Void"])
        assert.throws(() => runtime.call(`call${arity}${suffix}`, () => { throw failure; }, ...args),
          error => error === failure);
    }
  } finally { runtime.dispose(); }
}
