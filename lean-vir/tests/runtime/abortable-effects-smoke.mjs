/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import { readFile, mkdir } from "node:fs/promises";
import { hostPackageFile, wasmDevPublicFile, wasmPublicFile } from "../../scripts/packages/browser-package-config.mjs";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { prepareVirIrpkgSync } from "../../scripts/packages/irpkg-generator.mjs";
import { spawnSync } from "node:child_process";
import { evaluate, launchChromium, openChromiumPage } from "../browser/harness.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const directory = `${root}/build/native-abort-effect`;
await mkdir(directory, { recursive: true });
const generator = prepareVirIrpkgSync({ lakeTargets: ["VirInfoview"], modules: ["tutorials.RpcReferenceWidget"] });
assert.equal(generator.ok, true, JSON.stringify(generator));
const generated = spawnSync(generator.path, [
  `${directory}/rpc.irpkg`, `${directory}/rpc.report.md`, ...generator.setupArgs,
  "--target-module", "tutorials.RpcReferenceWidget",
  ...["View", "render", "reference"].map(name => `RpcReferenceWidget.${name}`),
], { cwd: root, env: generator.env, encoding: "utf8" });
assert.equal(generated.status, 0, generated.stderr || generated.stdout);
const bundle = await build({
  entryPoints: [`${root}/tests/browser/abortable-effects-entry.js`],
  bundle: true, write: false, format: "iife", globalName: "probe", platform: "browser",
  define: { "process.env.NODE_ENV": '"development"' },
});
const pkg = await readFile(`${directory}/rpc.irpkg`);
const host = await readFile(`${root}/web/public/${hostPackageFile}`);
const chromium = await launchChromium();
let cdp;
try {
  cdp = await openChromiumPage(chromium);
  await evaluate(cdp, bundle.outputFiles[0].text + "\nvoid 0;");
  for (const profile of [wasmPublicFile, wasmDevPublicFile]) {
    const wasm = await readFile(`${root}/web/public/${profile}`);
    const result = await evaluate(cdp, `(async () => {
      const bytes = encoded => Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
      try {
        return await probe.runAbortableEffects(
          bytes("${wasm.toString("base64")}"), bytes("${pkg.toString("base64")}"),
          bytes("${host.toString("base64")}")
        );
      } catch (error) { return { error: error.stack ?? String(error) }; }
    })()`);
    assert.equal(result.error, undefined, JSON.stringify(result));
    console.log(`Native abort effects (${profile}):`, JSON.stringify(result));
  }
} finally {
  cdp?.close();
  await chromium.close();
}
