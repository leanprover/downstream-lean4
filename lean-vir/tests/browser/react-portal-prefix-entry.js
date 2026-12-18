/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import { checkInteractions } from "./react-interactions-entry.js";
import * as React from "react";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime.js";

export async function checkPortalPrefix(wasmBytes, packageBytes) {
  const runtime = await createVirRuntime({
    wasmBytes,
    irPackageSet: [packageBytes],
    defaultHostBindings: () => createBrowserHostBindings({
      reactHostBindings: createBrowserReactHostBindings,
    }),
  });
  const call = (name, ...args) => runtime.call("Vir.Fixtures.ReactPortalPrefix." + name, ...args);
  const containers = [document.createElement("div"), document.createElement("div")];
  const portalTarget = document.createElement("aside");
  document.body.append(...containers, portalTarget);
  const previousActEnvironment = globalThis.IS_REACT_ACT_ENVIRONMENT;
  globalThis.IS_REACT_ACT_ENVIRONMENT = true;
  try {
    const prefixes = ["alpha-", "beta-"];
    let roots;
    await React.act(async () => {
      roots = containers.map((container, index) => call("mount", container, portalTarget, prefixes[index]));
    });
    const ids = containers.map((container) => container.firstElementChild?.id);
    check(ids.every((id, index) => id?.includes(prefixes[index])) && ids[0] !== ids[1],
      "each Lean-created root must apply its prefix to useId");
    check(containers.every(container => container.querySelector('[data-item]')?.tabIndex === 0) &&
      [...portalTarget.children].every(child => child.style.position === "fixed"),
      "hooks must attach to refs created by a Lean component");
    check(containers.every((container) => !container.querySelector(".portal-child")),
      "the portal children must be outside both roots");
    const portalContents = () => [...portalTarget.children].map((element) => element.textContent);
    check(ids.every((id) => portalContents().includes(id)) && portalTarget.children.length === 2,
      "each portal must render its subtree into the caller's destination");
    await React.act(async () => call("unmount", roots[0]));
    check(portalTarget.children.length === 1 && portalContents()[0] === ids[1],
      "unmount must remove only the portal owned by that root");

    checkDecodedContainers(call);
  } finally {
    try {
      await React.act(async () => runtime.dispose());
    } finally {
      globalThis.IS_REACT_ACT_ENVIRONMENT = previousActEnvironment;
      [...containers, portalTarget].forEach((element) => element.remove());
    }
  }
  check(portalTarget.children.length === 0, "disposal must clear the remaining portal");
  await checkInteractions(wasmBytes, packageBytes);
}

function checkDecodedContainers(call) {
  const entries = [{ label: "first", count: "9007199254740993" }, { label: "second", count: "0" }];
  for (const decode of ["decodeArray", "decodeList"]) {
    const { kind, value } = call(decode, entries);
    check(kind === "ok" && value.length === 2 && value[0].label === "first" &&
      value[0].count === 9007199254740993n && value[1].label === "second" && value[1].count === 0n,
      decode + " must preserve element order and exact integers");
    const empty = call(decode, []);
    check(empty.kind === "ok" && empty.value.length === 0, decode + " must accept an empty array");
    for (const nonArray of [null, { length: 0 }, new Uint8Array()]) {
      const error = call(decode, nonArray);
      check(error.kind === "error" && error.value === "expected an array",
        decode + " must reject a non-array");
    }
    const invalid = call(decode, [entries[0], { label: "bad", count: 7 }]);
    check(invalid.kind === "error" && invalid.value.startsWith("[1]: ") && invalid.value.includes("count"),
      decode + " must report the invalid element index and the field error");
  }
  const sparse = call("decodeArray", Array(1));
  check(sparse.kind === "error" && sparse.value.startsWith("[0]: "), "a hole must reach the element decoder");
  const nested = call("decodeNested", [entries, [entries[0], null]]);
  check(nested.kind === "error" && nested.value.startsWith("[1]: [1]: "),
    "nested arrays must compose the element indices");
  check(call("decodeArray", entries).kind === "ok", "a mismatch must leave the runtime usable");
}

function check(condition, message) {
  if (!condition) throw new Error(message);
}
