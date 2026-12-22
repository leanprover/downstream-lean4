import assert from "node:assert/strict";
import test from "node:test";
import vm from "node:vm";

const modulePath = "../../web/src/host/vir-js-value-bindings.js";

// The module picks its Error check when it loads, so the fallback needs a fresh
// copy loaded without Error.isError.
async function bindingsWithoutNativeCheck() {
  const native = Object.getOwnPropertyDescriptor(Error, "isError");
  if (native !== undefined) delete Error.isError;
  try {
    return (await import(`${modulePath}?without-is-error`)).createJsValueHostBindings();
  } finally {
    if (native !== undefined) Object.defineProperty(Error, "isError", native);
  }
}

const throwing = new Proxy({}, { get() { throw new Error("getter"); } });

for (const [name, load] of [
  ["native", async () => (await import(modulePath)).createJsValueHostBindings()],
  ["without Error.isError", bindingsWithoutNativeCheck],
]) {
  test(`js.error.isError recognizes errors from any realm (${name})`, async () => {
    const isError = (await load())["js.error.isError"];
    for (const value of [
      new Error("x"),
      new TypeError("x"),
      new DOMException("x", "SyntaxError"),
      vm.runInNewContext("new RangeError('x')"),
    ]) assert.equal(isError(value), true);
    for (const value of [null, undefined, "Error", 42, {}, { name: "Error", message: "x" }, throwing]) {
      assert.equal(isError(value), false);
    }
  });
}

test("js.error.nameOf gives a string name or null and never throws", async () => {
  const nameOf = (await import(modulePath)).createJsValueHostBindings()["js.error.nameOf"];
  assert.equal(nameOf(new DOMException("x", "SyntaxError")), "SyntaxError");
  assert.equal(nameOf({ name: "Custom" }), "Custom");
  for (const value of [null, undefined, "oops", { name: 42 }, Object.create(null), throwing]) {
    assert.equal(nameOf(value), null);
  }
});
