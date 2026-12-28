/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { wasmDevPublicFile, wasmPublicFile } from "../../scripts/packages/browser-package-config.mjs";
import { evaluate, launchChromium, openChromiumPage } from "../browser/harness.mjs";
import { generateIrPackage } from "./shared.mjs";

// Use real pointer events so :hover, focus changes and native selection all run.
async function dragSelection(cdp) {
  const { payload } = await cdp.waitFor("Runtime.bindingCalled");
  const { anchor, popup, text } = JSON.parse(payload);
  const mouse = (type, x, y, buttons = 0) => cdp.send("Input.dispatchMouseEvent", {
    type, x, y, buttons,
    button: buttons || type === "mouseReleased" ? "left" : "none", clickCount: 1,
  });
  const y = text.top + text.height / 2;
  await mouse("mouseMoved", anchor.left + 1, anchor.bottom - 2);
  await mouse("mouseMoved", anchor.left + 1, popup.bottom + 3);
  await mouse("mouseMoved", text.left + 1, y);
  await mouse("mousePressed", text.left + 1, y, 1);
  await mouse("mouseMoved", text.right - 1, y, 1);
  await mouse("mouseMoved", text.right - 1, popup.bottom + 3, 1);
  await new Promise(resolve => setTimeout(resolve, 220));
  await mouse("mouseReleased", text.right - 1, popup.bottom + 3);
  await mouse("mouseMoved", 0, 0);
}

const directory = await mkdtemp(join(tmpdir(), "vir-react-portal-"));
let chromium;
let cdp;
try {
  const pkg = join(directory, "portal.irpkg");
  const source = fileURLToPath(new URL("../../fixtures/runtime/ReactPortalPrefix.lean", import.meta.url));
  await generateIrPackage("ReactPortalPrefix", source, pkg, "marked");
  const bundle = (mode, globalName) => build({
    entryPoints: [fileURLToPath(new URL("../browser/react-portal-prefix-entry.js", import.meta.url))],
    bundle: true, write: false, format: "iife", globalName,
    platform: "browser", target: "chrome120",
    define: { "process.env.NODE_ENV": JSON.stringify(mode) },
  });
  const [packageBytes, development, production] = await Promise.all([
    readFile(pkg), bundle("development", "virReactPortal"), bundle("production", "virProduction"),
  ]);
  chromium = await launchChromium();
  cdp = await openChromiumPage(chromium);
  await cdp.send("Emulation.setFocusEmulationEnabled", { enabled: true });
  await cdp.send("Runtime.addBinding", { name: "dragSelection" });
  for (const build of [development, production]) {
    await evaluate(cdp, build.outputFiles[0].text + "\nvoid 0;");
  }
  for (const profile of [wasmPublicFile, wasmDevPublicFile]) {
    const wasm = await readFile(new URL("../../web/public/" + profile, import.meta.url));
    const check = evaluate(cdp, `(async () => {
      const bytes = encoded => Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
      try {
        const wasm = bytes("${wasm.toString("base64")}"), pkg = bytes("${packageBytes.toString("base64")}");
        await virProduction.checkAttachmentReplay(wasm, pkg);
        await virReactPortal.checkAttachmentReplay(wasm, pkg);
        await virReactPortal.checkPortalPrefix(wasm, pkg);
        return { ok: true };
      } catch (error) { return { ok: false, error: error.stack ?? String(error) }; }
    })()`);
    await Promise.all([dragSelection(cdp), check.then(result => {
      assert.equal(result.ok, true, `${profile}: ${result.error}`);
    })]);
    console.log(`Chromium React prefix, portals, interaction hooks and JSON-safe containers passed on ${profile}`);
  }
} finally {
  cdp?.close();
  await chromium?.close();
  await rm(directory, { recursive: true, force: true });
}
