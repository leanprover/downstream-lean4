/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import {
  appendFileSync,
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const repo = fileURLToPath(new URL("../..", import.meta.url));
const temporary = mkdtempSync(path.join(tmpdir(), "vir-downstream-bundle-"));
const producer = path.join(temporary, "producer");
const consumer = path.join(temporary, "consumer");
const output = "build/generated/infoview/vir-infoview-widget.js";

// Cold source dependency to exercise Lake ownership and bundle traces.
try {
  mkdirSync(producer);
  mkdirSync(consumer);
  for (const file of [
    "lakefile.lean",
    "lean-toolchain",
    "package.json",
    "package-lock.json",
    "Vir",
    "Vir.lean",
    "tools",
    "vir-resources",
    "wasm/upstream_shim/abi/resource_null_host.c",
    "scripts/build-infoview-widget.mjs",
    "web/app/vir-infoview-widget.js",
    "web/app/vir-widget-errors.js",
    "web/src",
  ]) {
    const destination = path.join(producer, file);
    mkdirSync(path.dirname(destination), { recursive: true });
    cpSync(path.join(repo, file), destination, { recursive: true });
  }
  cpSync(
    path.join(repo, "lean-toolchain"),
    path.join(consumer, "lean-toolchain"),
  );
  writeFileSync(
    path.join(consumer, "lakefile.lean"),
    [
      "import Lake",
      "open Lake DSL",
      "package bundle_consumer",
      'require lean_vir from "../producer"',
      "@[default_target] lean_exe native_imports where",
      "  root := `NativeImports",
      "lean_lib BrowserImports",
      "lean_lib WidgetImports",
      "lean_lib InfoviewImports",
      "",
    ].join("\n"),
  );
  // A wrong npm cwd must fail instead of accidentally finding a parent script.
  const consumerPackage = JSON.stringify({
    private: true,
    scripts: { "build:infoview": 'node -e "process.exit(91)"' },
  });
  writeFileSync(path.join(consumer, "package.json"), consumerPackage);
  for (const [module, lines] of [
    ["NativeImports", [
      "import Vir.Infoview.Client.Types",
      "import Vir.Infoview.Panel.Types",
      "import Vir.Infoview.Assets",
      "import Vir.Infoview.Package",
      "#check Lean.Vir.Infoview.RpcSession",
      "#check Lean.Vir.Infoview.PanelWidgetProps",
      'def main : IO Unit := IO.println "native Infoview imports ok"',
    ]],
    ["BrowserImports", [
      "import Vir.Infoview.Client",
      "import Vir.Infoview.Panel",
      "#check Lean.Vir.Infoview.RpcSession.call",
      "#check Lean.Vir.Infoview.InteractiveGoals.goals",
    ]],
    ["WidgetImports", ["import Vir.Infoview.Widget", "#check Lean.Vir.Infoview.widget"]],
    ["InfoviewImports", ["import Vir.Infoview", "#check Lean.Vir.Infoview.widget"]],
  ]) {
    writeFileSync(path.join(consumer, `${module}.lean`), lines.join("\n") + "\n");
  }

  function lakeBuild(targets, env = process.env) {
    const result = spawnSync(
      "lake",
      ["--offline", "-v", "build", ...targets],
      {
        cwd: consumer,
        encoding: "utf8",
        env,
        timeout: 300_000,
        maxBuffer: 8 * 1024 * 1024,
      },
    );
    const log = `${result.stdout ?? ""}\n${result.stderr ?? ""}`;
    assert.ifError(result.error);
    assert.equal(result.status, 0, log);
    return log;
  }

  const noNpmBin = path.join(temporary, "no-npm");
  mkdirSync(noNpmBin);
  const unexpectedNpm = "unexpected npm invocation from an Infoview import";
  writeFileSync(path.join(noNpmBin, "npm"), `#!/bin/sh\necho '${unexpectedNpm}' >&2\nexit 92\n`, { mode: 0o755 });
  writeFileSync(path.join(noNpmBin, "npm.cmd"), `@echo ${unexpectedNpm} 1>&2\r\n@exit /b 92\r\n`);
  const withoutNpm = { ...process.env, PATH: [noNpmBin, process.env.PATH].join(path.delimiter) };
  const leanArtifacts = path.join(producer, ".lake/build/lib/lean/Vir/Infoview");
  function buildWithoutBundle(targets) {
    assert.doesNotMatch(lakeBuild(targets, withoutNpm), /infoviewBundle|unexpected npm invocation/);
    assert.ok(!existsSync(path.join(producer, output)));
    assert.ok(!existsSync(path.join(producer, "node_modules")));
    assert.ok(!existsSync(path.join(leanArtifacts, "Widget.olean")));
  }
  buildWithoutBundle([]);
  for (const module of ["Client", "Panel"]) {
    assert.ok(existsSync(path.join(leanArtifacts, module, "Types.olean")));
    assert.ok(!existsSync(path.join(leanArtifacts, module, "Generated.olean")));
  }
  for (const module of ["Browser", "React", "Js/Generated"])
    assert.ok(!existsSync(path.join(leanArtifacts, "..", `${module}.olean`)),
      `native imports unexpectedly built Vir.${module}`);
  const executable = process.platform === "win32" ? "native_imports.exe" : "native_imports";
  const native = spawnSync(path.join(consumer, ".lake", "build", "bin", executable),
    { cwd: consumer, encoding: "utf8", timeout: 10_000 });
  assert.ifError(native.error);
  assert.equal(native.status, 0, native.stderr);
  assert.equal(native.stdout.trim(), "native Infoview imports ok");
  console.log("VIR downstream native Infoview imports built and ran without npm or generated bindings");

  buildWithoutBundle(["BrowserImports"]);
  for (const module of ["Client", "Panel"])
    assert.ok(existsSync(path.join(leanArtifacts, module, "Generated.olean")));
  console.log("VIR downstream Infoview Client and Panel built without npm");

  symlinkSync(path.join(repo, "node_modules"), path.join(producer, "node_modules"), "dir");
  function build(targets = ["@lean_vir/infoviewBundle"]) {
    const log = lakeBuild(targets);
    assert.ok(existsSync(path.join(producer, output)), log);
    assert.ok(
      !existsSync(path.join(consumer, "build")),
      "bundle leaked into consumer build/",
    );
    assert.ok(
      !existsSync(path.join(consumer, "node_modules")),
      "npm modified consumer",
    );
    assert.ok(
      !existsSync(path.join(consumer, "package-lock.json")),
      "npm modified consumer",
    );
    assert.equal(
      readFileSync(path.join(consumer, "package.json"), "utf8"),
      consumerPackage,
    );
    return log;
  }

  for (const target of ["WidgetImports", "InfoviewImports", "@lean_vir/VirInfoview"]) {
    rmSync(path.join(producer, output), { force: true });
    assert.match(build([target]), /Built .*infoviewBundle/, `${target} did not build its bundle`);
  }
  console.log("VIR downstream widget imports and library target build the bundle");
  const before = statSync(path.join(producer, output), {
    bigint: true,
  }).mtimeNs;
  assert.doesNotMatch(
    build(),
    /Built .*infoviewBundle/,
    "unchanged bundle was rebuilt",
  );
  assert.equal(
    statSync(path.join(producer, output), { bigint: true }).mtimeNs,
    before,
  );

  for (const [file, suffix, marker] of [
    [
      "web/app/vir-infoview-widget.js",
      '\nglobalThis.__virEntryTrace = "entry-trace";\n',
      "entry-trace",
    ],
    [
      "web/app/vir-widget-errors.js",
      '\nglobalThis.__virErrorsTrace = "errors-trace";\n',
      "errors-trace",
    ],
    [
      "web/src/runtime/interface-effects.js",
      '\nglobalThis.__virSourceTrace = "source-trace";\n',
      "source-trace",
    ],
    [
      "scripts/build-infoview-widget.mjs",
      '\nconsole.log("script-trace");\n',
      null,
    ],
    ["package.json", "\n", null],
    ["package-lock.json", "\n", null],
  ]) {
    appendFileSync(path.join(producer, file), suffix);
    assert.match(
      build(),
      /Built .*infoviewBundle/,
      `${file} did not invalidate the bundle`,
    );
    if (marker !== null) {
      assert.ok(
        readFileSync(path.join(producer, output), "utf8").includes(marker),
        file,
      );
    }
  }
  console.log("VIR downstream infoview bundle smoke ok");
} finally {
  rmSync(temporary, { recursive: true, force: true });
}
