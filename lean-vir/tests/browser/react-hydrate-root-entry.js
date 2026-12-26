/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import { flushSync } from "react-dom";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime.js";

function check(condition, message) {
  if (!condition) throw new Error(message);
}

async function settle(fn) {
  flushSync(fn);
  await new Promise(resolve => setTimeout(resolve, 0));
}

function hydrateRuntime(wasmBytes, packageBytes) {
  return createVirRuntime({
    wasmBytes,
    irPackageSet: [packageBytes],
    defaultHostBindings: () => createBrowserHostBindings({
      reactHostBindings: createBrowserReactHostBindings,
    }),
  });
}

export async function checkHydrateRoot(wasmBytes, packageBytes, htmlAlpha, htmlBeta) {
  const host = document.createElement("div");
  const containerA = document.createElement("div");
  const containerB = document.createElement("div");
  const containerMismatch = document.createElement("div");
  host.append(containerA, containerB, containerMismatch);
  document.body.append(host);

  try {
    // 1. Matching markup preserves DOM node identity and focus with zero recovery,
    //    disjoint useId prefixes across two roots, and independent unmount.
    const runtime = await hydrateRuntime(wasmBytes, packageBytes);
    const call = (name, ...args) => runtime.call("ReactHydrateRoot." + name, ...args);
    let rootA = null;
    let rootB = null;
    let rootMismatch = null;
    try {
      containerA.innerHTML = htmlAlpha;
      containerB.innerHTML = htmlBeta;
      const sectionABefore = containerA.querySelector("section");
      const inputABefore = containerA.querySelector("input");
      const buttonABefore = containerA.querySelector("button");
      const sectionBBefore = containerB.querySelector("section");
      const inputBBefore = containerB.querySelector("input");
      const buttonBBefore = containerB.querySelector("button");
      check(sectionABefore && inputABefore && buttonABefore, "alpha SSR DOM missing");
      check(sectionBBefore && inputBBefore && buttonBBefore, "beta SSR DOM missing");

      inputABefore.focus();
      check(document.activeElement === inputABefore, "expected focus on alpha input before hydration");

      const alphaErrors = [];
      const betaErrors = [];
      await settle(() => {
        rootA = call(
          "hydrate",
          containerA,
          "alpha",
          { kind: "some", value: "alpha-" },
          { kind: "some", value: error => alphaErrors.push(error) },
        );
        rootB = call(
          "hydrate",
          containerB,
          "beta",
          { kind: "some", value: "beta-" },
          { kind: "some", value: error => betaErrors.push(error) },
        );
      });

      check(alphaErrors.length === 0, "matching alpha markup must not report recoverable errors");
      check(betaErrors.length === 0, "matching beta markup must not report recoverable errors");
      check(containerA.querySelector("section") === sectionABefore, "alpha section node identity must survive hydration");
      check(containerA.querySelector("input") === inputABefore, "alpha input node identity must survive hydration");
      check(containerA.querySelector("button") === buttonABefore, "alpha button node identity must survive hydration");
      check(containerB.querySelector("section") === sectionBBefore, "beta section node identity must survive hydration");
      check(containerB.querySelector("input") === inputBBefore, "beta input node identity must survive hydration");
      check(containerB.querySelector("button") === buttonBBefore, "beta button node identity must survive hydration");
      check(document.activeElement === inputABefore, "focus on alpha input must survive hydration");

      const idA = containerA.querySelector("input")?.id;
      const idB = containerB.querySelector("input")?.id;
      check(typeof idA === "string" && idA.includes("alpha-"), "alpha useId must use alpha- prefix: " + idA);
      check(typeof idB === "string" && idB.includes("beta-"), "beta useId must use beta- prefix: " + idB);
      check(idA !== idB, "independent hydrated roots must have disjoint useId values");

      await settle(() => {
        buttonABefore.click();
      });
      check(buttonABefore.textContent === "1", "alpha hydrated click handler must run");

      // Unmounting root A leaves root B live and interactive.
      await settle(() => {
        call("unmount", rootA);
        rootA = null;
      });
      check(containerA.innerHTML === "", "unmounted alpha root should clear container A");
      await settle(() => {
        buttonBBefore.click();
      });
      check(buttonBBefore.textContent === "1", "beta root must stay live after alpha unmounts");

      // 2. Deliberate mismatch reports recoverable error preserving exact JS Error value;
      //    unmount before retirement.
      containerMismatch.innerHTML = htmlAlpha.replace(">alpha<", ">stale-server<");
      const mismatchErrors = [];
      const originalConsoleError = console.error;
      console.error = () => {};
      try {
        await settle(() => {
          rootMismatch = call(
            "hydrate",
            containerMismatch,
            "alpha",
            { kind: "some", value: "alpha-" },
            { kind: "some", value: error => mismatchErrors.push(error) },
          );
        });
      } finally {
        console.error = originalConsoleError;
      }
      check(mismatchErrors.length > 0, "deliberate hydration mismatch must invoke onRecoverableError");
      check(mismatchErrors.every(error => error instanceof Error),
        "onRecoverableError must preserve the original JavaScript Error object");
      check(containerMismatch.querySelector("label")?.textContent === "alpha",
        "mismatched root should recover to client text");

      await settle(() => {
        call("unmount", rootMismatch);
        rootMismatch = null;
        call("unmount", rootB);
        rootB = null;
      });
      check(runtime.failure === null, "expected healthy runtime before disposal");
    } finally {
      try {
        flushSync(() => {
          if (rootMismatch) call("unmount", rootMismatch);
          if (rootA) call("unmount", rootA);
          if (rootB) call("unmount", rootB);
        });
      } finally {
        runtime.dispose();
      }
    }

    // 3. Disposing the program during pending hydration detaches the handler and
    //    unmounts the root without entering Lean.
    const retiredRuntime = await hydrateRuntime(wasmBytes, packageBytes);
    const retiredContainer = document.createElement("div");
    host.append(retiredContainer);
    retiredContainer.innerHTML = htmlAlpha.replace(">alpha<", ">stale-retired<");
    let postRetirementEntries = 0;
    const originalConsoleError = console.error;
    console.error = () => {};
    try {
      retiredRuntime.call(
        "ReactHydrateRoot.hydrate",
        retiredContainer,
        "alpha",
        { kind: "some", value: "alpha-" },
        { kind: "some", value: () => { postRetirementEntries++; } },
      );
      retiredRuntime.dispose();
      await new Promise(resolve => setTimeout(resolve, 20));
    } finally {
      console.error = originalConsoleError;
      retiredContainer.remove();
    }
    check(postRetirementEntries === 0,
      "onRecoverableError must not enter Lean after program retirement");
  } finally {
    host.remove();
  }
}
