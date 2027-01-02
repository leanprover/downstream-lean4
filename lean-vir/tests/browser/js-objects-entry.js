/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import * as React from "react";
import { flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime.js";

globalThis.runJsObjects = async (wasmBytes, packageBytes) => {
  const calls = {};
  const runtime = await createVirRuntime({
    wasmBytes: new Uint8Array(wasmBytes),
    irPackageSet: [new Uint8Array(packageBytes)],
    defaultHostBindings: () => {
      const bindings = createBrowserHostBindings({ reactHostBindings: createBrowserReactHostBindings });
      const counted = Object.create(Object.getPrototypeOf(bindings), Object.getOwnPropertyDescriptors(bindings));
      for (const [name, value] of Object.entries(bindings)) {
        if (typeof value !== "function") continue;
        Object.defineProperty(counted, name, { enumerable: true, configurable: true, writable: true,
          value: Object.assign(function (...args) { calls[name] = (calls[name] ?? 0) + 1; return value.apply(this, args); }, value) });
      }
      return counted;
    },
  });
  const call = (name, ...args) => runtime.call(`Vir.Fixtures.JsObjects.${name}`, ...args);
  const counted = (run) => {
    for (const name of Object.keys(calls)) delete calls[name];
    const value = run();
    return { value, calls: { ...calls }, total: Object.values(calls).reduce((a, b) => a + b, 0) };
  };
  const result = {};

  // Options: exactly the fields that were written.
  const seen = [];
  const receive = value => { seen.push(value); };
  call("openOnce", receive);
  call("openFrom", receive, false);
  call("openFrom", receive, true);
  call("openLater", receive, false);
  call("openLater", receive, true);
  result.options = seen;
  result.plain = seen.every(value => Object.getPrototypeOf(value) === Object.prototype);

  const counter = () => ({ mode: "side", get delay() { return this.count++; }, count: 5 });
  const change = object => { object.count = 50; return "full"; };
  const base = counter();
  result.order = { lean: call("copyThenRun", counter(), change), js: { ...base, mode: change(base) } };
  result.open = [false, true].map(delay => call("openValues", delay));

  // Constant text and property names are converted once in a program.
  const constants = [1, 2, 3].map(() => counted(() => call("constantText", { mode: "", delay: 1 })));
  result.constants = { conversions: constants.map(({ calls }) => calls["js.string.literal"] ?? 0),
    others: constants.map(({ calls }) => calls["js.string"] ?? 0),
    value: constants[2].value, fresh: constants[1].value !== constants[2].value };

  // Styles.
  const styled = counted(() => call("buttonStyle", false));
  const style = styled.value;
  result.style = style;
  result.styleCalls = styled.calls;
  result.borderAbsent = !("border" in style);
  result.border = call("buttonStyle", true).border;

  // A conversion under an `if` only runs when the condition holds.
  let conversions = 0;
  const convert = () => { conversions++; return "7"; };
  const quiet = call("debugProps", false, convert, "part", () => {});
  const quietConversions = conversions;
  const debug = counted(() => call("debugProps", true, convert, "part", () => {}));
  result.debug = { quiet: Object.keys(quiet), quietConversions, on: Object.keys(debug.value),
    conversions, opacity: debug.value.style.opacity,
    objects: debug.calls["js.construction.objectFromLayout"] };

  const settings = { on: true, size: 2, raw: 7, label: "x", dark: false };
  result.rewritten = [settings, { ...settings, limit: 4, label: undefined, mode: "no-cors" }].map(value => call("rewritten", value));
  const requests = [{}, { method: "POST", body: "x", cache: "no-store" }, { method: "PROPFIND", cache: "not-declared" }];
  result.requests = requests.map(init => call("copyRequest", init));
  result.sameRequests = requests;

  result.many = [0n, 33n, 99n].map(skip => Object.keys(call("manyOptional", "x", skip)));

  // Identity: one object, however often it is passed.
  const onPress = () => {};
  const props = call("propsObject", "Feed", style, onPress);
  const recorded = [];
  call("sameProps", value => { recorded.push(value); }, props);
  result.sameProps = recorded.length === 2 && recorded.every(value => value === props);
  result.sameFields = props.style === style && props.onPress === onPress;
  const copy = call("copyProps", props, "Pet");
  result.copy = { fresh: copy !== props, label: copy.label, original: props.label,
    keepsStyle: copy.style === style, keys: Object.keys(copy) };
  let reads = 0;
  const getter = { get label() { reads++; return "x"; }, style, onPress };
  const fromGetter = call("copyProps", getter, "y");
  result.getter = { reads, own: Object.getOwnPropertyDescriptor(fromGetter, "style").value === style };

  // React: a memoized child compares the values inside its props.
  const renders = [];
  // `React.memo` has no binding yet, so JavaScript wraps the Lean component.
  const Button = React.memo(call("createButton", value => { renders.push(value); }));
  const host = document.body.appendChild(document.createElement("div"));
  const errors = [];
  const root = createRoot(host, { onUncaughtError: error => errors.push(String(error)) });
  const show = node => flushSync(() => root.render(node));
  const Parent = ({ inline }) => inline
    ? call("withInlineStyle", Button, "Feed", onPress)
    : call("withHeldStyle", Button, "Feed", style, onPress);
  const parent = extra => React.createElement(Parent, extra);
  show(parent({ tick: 1 })); show(parent({ tick: 2 })); show(parent({ tick: 3 }));
  result.heldRenders = renders.length;
  result.html = host.innerHTML;
  result.gotStyle = renders[0].style === style;
  result.frozen = Object.isFrozen(renders[0]);
  renders.length = 0;
  show(null);
  show(parent({ inline: true, tick: 1 })); show(parent({ inline: true, tick: 2 }));
  result.inlineRenders = renders.length;
  show(null);

  // Passing on a missing prop writes no property.
  const passed = [];
  const Target = props => { passed.push(props); return props.children ?? "none"; };
  for (const extra of [{}, { style, children: "child" }]) {
    show(call("passOn", Target, Target, { label: "Feed", onPress, ...extra }));
    result.passOnHtml = (result.passOnHtml ?? []).concat(host.innerHTML);
  }
  result.passOn = { missing: passed.slice(0, 2).every(value => !("style" in value)),
    given: passed.slice(2).every(value => value.style === style) };
  show(null);
  result.errors = errors;
  runtime.dispose();
  return result;
};
