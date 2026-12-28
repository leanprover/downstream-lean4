/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import assert from "node:assert/strict";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { renderToString } from "react-dom/server";
import { build } from "esbuild";
import { wasmDevPublicFile, wasmPublicFile } from "../../scripts/packages/browser-package-config.mjs";
import { createHostLifecycle } from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { evaluate, launchChromium, openChromiumPage } from "../browser/harness.mjs";
import { generateIrPackage } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-react-hydrate-root-"));
let chromium;
let cdp;
try {
  const sourcePath = join(directory, "ReactHydrateRoot.lean");
  await writeFile(sourcePath, `module
public meta import Vir.Attributes
public import Vir.ProofWidgets.Jsx
public import Vir.React
public section
open Lean.Vir Lean.Vir.Browser Lean.Vir.React
open scoped Lean.Vir.Js
namespace ReactHydrateRoot

private def makePanel (label : Js.String) : ReactM React.Node := do
  let view ← FunctionComponent.ofLean fun (_ : Js.Object) => do
    let id ← Hooks.useId
    js#let (clicks, setClicks) ← Hooks.useState (← js#"0")
    let onClick ← Js.Function.ofLeanVoid fun (_ : SyntheticEvent) => do
      let next ← if (← JsValue.toString clicks) == "0" then js#"1" else js#"2"
      setClicks.callVoid (SetStateAction.ofValue next)
    jsx%{
      <section data-use-id={id}>
        <label htmlFor={id}>{pure label}</label>
        <input id={id} type="text" />
        <button type="button" onClick={onClick}>{pure clicks}</button>
      </section>
    }
  Node.functionComponent view (← Js.Object.empty) (← Js.Array.empty (α := Node))

@[vir_export] def makeElement (label : Js.String) : ReactM React.Node :=
  makePanel label

@[vir_export] def hydrate (container : Element) (label : Js.String)
    (identifierPrefix : Option Js.String)
    (onRecoverableError : Option (Js.Function1 Js.Any Unit)) : DomM Root := do
  let element ← ReactM.run (makePanel label)
  let handler := onRecoverableError.map fun callback err => do
    callback.callVoid (← err.toJs)
  Root.hydrate container element
    (identifierPrefix := identifierPrefix)
    (onRecoverableError := handler)

@[vir_export] def unmount (root : Root) : DomM Unit :=
  root.unmount

end ReactHydrateRoot
`);
  const pkg = join(directory, "hydrate-root.irpkg");
  await generateIrPackage("ReactHydrateRoot", sourcePath, pkg, "marked");

  const bundle = (mode, globalName) => build({
    entryPoints: [fileURLToPath(new URL("../browser/react-hydrate-root-entry.js", import.meta.url))],
    bundle: true, write: false, format: "iife", globalName,
    platform: "browser", target: "chrome120",
    define: { "process.env.NODE_ENV": JSON.stringify(mode) },
  });
  const [packageBytes, development, production] = await Promise.all([
    readFile(pkg), bundle("development", "virHydrateDev"), bundle("production", "virHydrateProd"),
  ]);

  // Render real server HTML with matching per-root identifierPrefix values.
  const ssrLifecycle = createHostLifecycle();
  const ssrRuntime = await createVirRuntime({
    wasmBytes: await readFile(new URL(`../../web/public/${wasmPublicFile}`, import.meta.url)),
    irPackageSet: [packageBytes],
    hostBindings: createBrowserReactHostBindings(ssrLifecycle),
  });
  let htmlAlpha;
  let htmlBeta;
  try {
    htmlAlpha = renderToString(
      ssrRuntime.call("ReactHydrateRoot.makeElement", "alpha"),
      { identifierPrefix: "alpha-" },
    );
    htmlBeta = renderToString(
      ssrRuntime.call("ReactHydrateRoot.makeElement", "beta"),
      { identifierPrefix: "beta-" },
    );
    assert.ok(htmlAlpha.includes("alpha-"), `expected alpha- prefix in SSR HTML: ${htmlAlpha}`);
    assert.ok(htmlBeta.includes("beta-"), `expected beta- prefix in SSR HTML: ${htmlBeta}`);
  } finally {
    try {
      ssrLifecycle.dispose();
    } finally {
      ssrRuntime.dispose();
    }
  }

  chromium = await launchChromium();
  cdp = await openChromiumPage(chromium);
  await cdp.send("Emulation.setFocusEmulationEnabled", { enabled: true });
  for (const built of [development, production]) {
    await evaluate(cdp, built.outputFiles[0].text + "\nvoid 0;");
  }
  for (const profile of [wasmPublicFile, wasmDevPublicFile]) {
    const wasm = await readFile(new URL(`../../web/public/${profile}`, import.meta.url));
    const check = await evaluate(cdp, `(async () => {
      const bytes = encoded => Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
      try {
        const wasm = bytes("${wasm.toString("base64")}"), pkg = bytes("${packageBytes.toString("base64")}");
        const htmlAlpha = ${JSON.stringify(htmlAlpha)};
        const htmlBeta = ${JSON.stringify(htmlBeta)};
        await virHydrateProd.checkHydrateRoot(wasm, pkg, htmlAlpha, htmlBeta);
        await virHydrateDev.checkHydrateRoot(wasm, pkg, htmlAlpha, htmlBeta);
        return { ok: true };
      } catch (error) { return { ok: false, error: error.stack ?? String(error) }; }
    })()`);
    assert.equal(check.ok, true, `${profile}: ${check.error ?? "failed"}`);
    console.log(`Root.hydrate (dev+prod React, ${profile}) PASS`);
  }
} finally {
  cdp?.close();
  await chromium?.close();
  await rm(directory, { recursive: true, force: true });
}
