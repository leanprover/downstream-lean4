/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { build } from "esbuild";
import { buildMonoClockPackage, checkMonoClock, wasmProfiles } from "../runtime/mono-clock-smoke.mjs";
import { evaluate, launchChromium, openChromiumPage } from "./harness.mjs";

export async function smokeBrowserMonoClock(
  cdp,
  artifactDirectory = fileURLToPath(new URL("../../web/public/", import.meta.url)),
) {
  const [packageBytes, bundle] = await Promise.all([
    buildMonoClockPackage(),
    build({
      entryPoints: [fileURLToPath(new URL("../../web/src/vir-runtime.js", import.meta.url))],
      bundle: true,
      write: false,
      format: "iife",
      globalName: "virMonoClockSmoke",
      platform: "browser",
      target: "chrome120",
    }),
  ]);
  await evaluate(cdp, `${bundle.outputFiles[0].text}\nvoid 0;`);
  for (const profile of wasmProfiles) {
    const wasmBytes = await readFile(resolve(artifactDirectory, profile));
    const result = await evaluate(cdp, `(async () => {
      const bytes = base64 => Uint8Array.from(atob(base64), c => c.charCodeAt(0));
      try {
        const runtime = await virMonoClockSmoke.createVirRuntime({
          wasmBytes: bytes("${wasmBytes.toString("base64")}"),
          irPackageSet: [bytes("${packageBytes.toString("base64")}")],
        });
        try {
          (${checkMonoClock})(runtime);
        } finally {
          runtime.dispose();
        }
        return { ok: true };
      } catch (error) {
        return { ok: false, error: error.stack ?? String(error) };
      }
    })()`);
    assert.equal(result.ok, true, `${profile}: ${result.error}`);
    console.log(`Chromium monotonic clock smoke passed on ${profile}`);
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const chromium = await launchChromium();
  let cdp;
  try {
    cdp = await openChromiumPage(chromium);
    await smokeBrowserMonoClock(cdp);
  } finally {
    cdp?.close();
    await chromium.close();
  }
}
