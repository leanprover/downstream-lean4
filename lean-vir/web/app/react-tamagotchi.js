/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import "./style.css";
import { createElement } from "react";
import { createRoot } from "../src/vir-react-dom-client.js";
import { createBrowserReactRuntimeFactory } from "./browser-react-runtime.js";
import { hostPackageFile, wasmPublicFile } from "./pages/browser-packages.js";
import { errorMessage, setReadyState } from "./pages/page-utils.js";
import { fetchBytes } from "../src/vir-runtime.js";

const packageFile = hostPackageFile;
const runtimeFactory = createBrowserReactRuntimeFactory({ wasmUrl: `${import.meta.env.BASE_URL}${wasmPublicFile}` });

const statusEl = document.querySelector("#react-status");
const packageEl = document.querySelector("#react-package");
const declsEl = document.querySelector("#react-decls");
const exportsEl = document.querySelector("#react-exports");
const ptrEl = document.querySelector("#react-ptr");
const reloadButton = document.querySelector("#react-reload");
const container = document.querySelector("#react-pet-root");
const resultEl = document.querySelector("#react-pet-result");

let mounted = null;
let closed = false;

function setTamagotchiResult(text, failed = false) {
  resultEl.textContent = text;
  resultEl.dataset.failed = String(failed);
}

function renderRuntimeSummary(runtime) {
  packageEl.textContent = packageFile;
  declsEl.textContent = String(runtime.packageInfo.count);
  exportsEl.textContent = String(runtime.packageInfo.interfaceExports);
  ptrEl.textContent = `${runtime.targetPointerBytes()} bytes`;
}

// The page owns both resources. React can still run Lean effects during
// unmount, including a passive setup that has not run yet.
function unmount() {
  const previous = mounted;
  mounted = null;
  if (!previous) return;
  try {
    previous.root?.unmount();
  } finally {
    previous.runtime.dispose();
  }
}

async function mountTamagotchi() {
  reloadButton.disabled = true;
  setReadyState(statusEl, "Loading package", false);
  setTamagotchiResult("...");
  try {
    // A reload can be requested from a commit or a Lean call. Leave both
    // stacks before unmounting, then dispose before reusing the container.
    await Promise.resolve();
    unmount();
    if (closed) return;
    const packageMemberBytes = await fetchBytes(`${import.meta.env.BASE_URL}${packageFile}`);
    if (closed) return;
    const runtime = await runtimeFactory.createRuntime({ irPackageSet: [packageMemberBytes] });
    if (closed) {
      runtime.dispose();
      return;
    }
    mounted = { runtime, root: null };
    renderRuntimeSummary(runtime);
    const View = runtime.call("ReactTamagotchi.View");
    mounted.root = createRoot(container);
    mounted.root.render(createElement(View));
    setTamagotchiResult("mounted");
    setReadyState(statusEl, "Ready", true);
  } catch (error) {
    setReadyState(statusEl, "Failed", false);
    setTamagotchiResult(errorMessage(error), true);
    console.error(error);
    unmount();
  } finally {
    reloadButton.disabled = closed;
  }
}

reloadButton.addEventListener("click", mountTamagotchi);

window.addEventListener("pagehide", event => {
  if (event.persisted) return;
  closed = true;
  reloadButton.disabled = true;
  // Like reload, a close request can arrive during effect setup.
  queueMicrotask(unmount);
});

mountTamagotchi();
