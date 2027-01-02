/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import { build } from "esbuild";
import { repositoryRoot } from "../../scripts/repository-paths.mjs";

test("Node runtime excludes browser and Infoview providers", async () => {
  const result = await build({
    absWorkingDir: repositoryRoot,
    entryPoints: ["web/src/vir-runtime-node.js"],
    bundle: true,
    write: false,
    metafile: true,
    format: "esm",
    platform: "neutral",
  });
  for (const input of Object.keys(result.metafile.inputs)) {
    assert.doesNotMatch(
      input,
      /vir-(?:dom|active|infoview|react).*bindings|vir-host-bindings\.js|web\/app\//,
    );
    assert.doesNotMatch(input, /node_modules/);
  }
  assert.ok(result.metafile.inputs["web/src/host/vir-common-host-bindings.js"]);
});

test("owned program entry points exclude the raw runtime factory", async () => {
  for (const entry of ["resource-program.js", "resources/prepared-runtime.js"]) {
    const { metafile } = await build({
      absWorkingDir: repositoryRoot,
      entryPoints: [`web/src/${entry}`],
      bundle: true,
      write: false,
      metafile: true,
      format: "esm",
      platform: "browser",
    });
    assert.ok(metafile.inputs["web/src/runtime/instance.js"], entry);
    assert.ok(!metafile.inputs["web/src/runtime/factory.js"], entry);
  }
});

test("the Infoview widget bundle excludes raw runtime acquisition", async () => {
  const { metafile } = await build({
    absWorkingDir: repositoryRoot,
    entryPoints: ["web/app/vir-infoview-widget.js"],
    external: ["@leanprover/infoview", "react", "react-dom", "react-dom/client"],
    bundle: true,
    write: false,
    metafile: true,
    format: "esm",
    platform: "browser",
  });
  const [widget] = Object.values(metafile.outputs);
  assert.ok(widget.inputs["web/src/runtime/instance.js"].bytesInOutput > 0);
  assert.equal(widget.inputs["web/src/runtime/factory.js"]?.bytesInOutput ?? 0, 0);
});
