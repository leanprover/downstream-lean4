/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { cp, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import test, { after, before } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { sdkPayloads } from "../../scripts/packages/sdk-payloads.mjs";
import { openOwnedProgram } from "../../web/src/resources/owned-program.js";
import { VirRuntime } from "../../web/src/runtime/core.js";

const root = fileURLToPath(new URL("../../", import.meta.url));
const consumer = join(root, "tests/support/type-consumer/consumer.ts");
const strict = {
  strict: true, exactOptionalPropertyTypes: true, noUncheckedIndexedAccess: true, noEmit: true,
  target: ts.ScriptTarget.ES2022, lib: ["lib.es2022.d.ts", "lib.dom.d.ts"], types: [],
};
const resolutions = {
  bundler: { module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler },
  nodenext: { module: ts.ModuleKind.NodeNext, moduleResolution: ts.ModuleResolutionKind.NodeNext },
};

const check = (files, options) => ts.formatDiagnostics(
  ts.getPreEmitDiagnostics(ts.createProgram(files, { ...strict, ...options })),
  { getCurrentDirectory: () => root, getCanonicalFileName: (name) => name, getNewLine: () => "\n" },
);

// Outside the checkout, so no installed types can hide a missing declaration.
let directory;
before(async () => {
  directory = await realpath(await mkdtemp(join(tmpdir(), "vir-types-")));
  await writeFile(join(directory, "package.json"), '{"type":"module"}\n');
  for (const [dest, source] of sdkPayloads(root, { LEAN4_SRC: root })) {
    if (!dest.startsWith("js/")) continue;
    await mkdir(dirname(join(directory, "sdk", dest)), { recursive: true });
    await cp(join(root, source), join(directory, "sdk", dest));
  }
});
after(() => rm(directory, { recursive: true, force: true }));

for (const [name, options] of Object.entries(resolutions)) {
  test(`a strict ${name} host compiles against the SDK files alone`, async () => {
    const file = join(directory, `consumer-${name}.ts`);
    await writeFile(file, (await readFile(consumer, "utf8")).replaceAll('"SDK/', '"./sdk/js/'));
    assert.equal(check([file], options), "");
  });
}

test("package specifiers resolve to the declarations", async () => {
  const app = join(directory, "app");
  const installed = join(app, "node_modules/lean-vir");
  await mkdir(installed, { recursive: true });
  await cp(join(root, "package.json"), join(installed, "package.json"));
  await cp(join(root, "web/src"), join(installed, "web/src"), { recursive: true });
  await writeFile(join(app, "package.json"), '{"type":"module"}\n');
  const { exports } = JSON.parse(await readFile(join(root, "package.json"), "utf8"));
  const file = join(app, "index.ts");
  await writeFile(file, Object.keys(exports).map((path, index) =>
    `import * as m${index} from "lean-vir${path.slice(1)}"; console.log(m${index});`).join("\n"));
  for (const options of Object.values(resolutions)) assert.equal(check([file], options), "");
});

const modules = ["vir-runtime", "vir-runtime-node", "vir-host-bindings", "vir-react-host-bindings", "resource-program"];
const program = ts.createProgram(modules.map((name) => join(root, `web/src/${name}.d.ts`)),
  { ...strict, ...resolutions.nodenext });
const checker = program.getTypeChecker();
const declared = (name) => checker.getExportsOfModule(
  checker.getSymbolAtLocation(program.getSourceFile(join(root, `web/src/${name}.d.ts`))));
const valueOf = (symbol) => symbol.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(symbol) : symbol;
const typeNamed = (module, name) => checker.getDeclaredTypeOfSymbol(
  valueOf(declared(module).find((symbol) => symbol.name === name)));
const members = (module, name) => typeNamed(module, name).getProperties().map((property) => property.name);

for (const name of modules) {
  test(`${name} declares exactly the exports it has`, async () => {
    const values = declared(name)
      .filter((symbol) => valueOf(symbol).flags & ts.SymbolFlags.Value)
      .map((symbol) => symbol.name);
    assert.deepEqual(values.sort(), Object.keys(await import(`../../web/src/${name}.js`)).sort());
  });
}

test("declared members and options exist at runtime", async () => {
  const runtime = new VirRuntime({ memory: new WebAssembly.Memory({ initial: 1 }) });
  for (const name of members("vir-runtime", "VirRuntime")) assert.ok(name in runtime, `VirRuntime.${name}`);

  const { VirRuntimeFactory } = await import("../../web/src/vir-runtime.js");
  for (const name of members("vir-runtime", "VirRuntimeFactory"))
    assert.equal(typeof VirRuntimeFactory.prototype[name], "function", `VirRuntimeFactory.${name}`);
  // The factory rejects options it does not know.
  for (const name of members("vir-runtime", "VirRuntimeFactoryOptions"))
    assert.doesNotThrow(() => new VirRuntimeFactory({ [name]: undefined }), name);

  const exports = [];
  const owned = await openOwnedProgram({
    prepare: () => ({
      packageSet: { packages: [], root: { manifest: { exports } } },
      instantiate: () => ({
        failure: null, interfaceManifest: { exports }, installIrPackageSetBytes() {}, dispose() {},
      }),
    }),
  });
  assert.deepEqual(members("vir-runtime", "Program").sort(), Object.keys(owned).sort());
  owned.dispose();
});
