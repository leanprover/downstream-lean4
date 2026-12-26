/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import { spawnSync } from "node:child_process";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, resolve } from "node:path";
import { createVirImports, VirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-reentrant-disposal-"));
try {
  const project = await createRuntimeModuleProject(directory, {
    ReentrantDisposal: `module
meta import Vir.Attributes
public import Vir.Js

public section
open Lean.Vir
namespace ReentrantDisposal

@[vir_js "test.disposal.visit"] opaque visit : RuntimeM Unit := pure ()
@[noinline] private def fitsInWord (n : Nat) : Bool := n.toUSize.toNat == n

initialize installed : Nat ← do
  -- Lake also loads the initializer in its native process.
  if fitsInWord 4294967296 then return 0
  try
    visit.run
    pure 41
  catch _ =>
    pure 7

@[vir_export] def readInstalled : Nat := installed
@[vir_export] def count (values : Array Nat) : RuntimeM Nat := do
  visit
  pure values.size
@[vir_export] def makeCounter : RuntimeM (Array Nat → RuntimeM Nat) := pure count

end ReentrantDisposal`,
  });
  const built = spawnSync("lake", ["build", "+ReentrantDisposal:vir"], {
    cwd: project.directory,
    encoding: "utf8",
    timeout: 120_000,
  });
  assert.equal(built.status, 0, `${built.error ?? ""}\n${built.stdout}\n${built.stderr}`);

  const descriptor = join(directory, ".lake/build/vir/module-sets/ReentrantDisposal.irpkg-set.json");
  const { packages } = JSON.parse(await readFile(descriptor, "utf8"));
  const irPackageSet = await Promise.all(packages.map(({ path }) =>
    readFile(resolve(dirname(descriptor), path)),
  ));
  for (const profile of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    const wasmBytes = await readFile(new URL(`../../web/public/${profile}`, import.meta.url));
    for (const entry of ["load", "factory"]) {
      for (const mode of ["healthy", "dispose", "dispose-and-throw"]) {
        let attached;
        let runtime;
        let visits = 0;
        const primary = new Error("initializer host failure");
        const factory = new VirRuntimeFactory({
          wasmBytes,
          imports(module, hostState) {
            attached = hostState;
            return createVirImports(module, {}, hostState);
          },
          hostBindings: {
            "test.disposal.visit"() {
              visits++;
              runtime = attached.runtime;
              if (mode !== "healthy") runtime.dispose();
              if (mode === "dispose-and-throw") throw primary;
            },
          },
        });
        if (entry === "load") runtime = await factory.createRuntime();
        const install = async () => entry === "factory"
          ? factory.createRuntime({ irPackageSet })
          : runtime.loadIrPackageSetBytes(irPackageSet);
        const label = `${profile} ${entry} ${mode}`;
        try {
          if (mode === "healthy") {
            await install();
            assert.equal(runtime.call("ReentrantDisposal.readInstalled"), 41n, label);
            assert.ok(runtime.packageInfo, label);
          } else {
            await assert.rejects(install, mode === "dispose"
              ? /has been disposed/
              : (error) => error === primary, label);
            assert.equal(runtime.disposed, true, label);
            assert.equal(runtime.hostState, null, label);
            assert.equal(runtime.packageInfo, null, label);
            assert.equal(runtime.packageMetadata, null, label);
            assert.equal(runtime.interfaceManifest, null, label);
          }
          assert.equal(visits, 1, label);
        } finally {
          runtime?.dispose();
        }
      }
    }
    console.log(`initializer disposal through direct load and factory: ${profile} PASS`);

    // The check for required bindings can run a getter before initializers start.
    for (const entry of ["load", "factory"]) {
      for (const mode of ["healthy", "dispose", "dispose-and-throw"]) {
        let attached;
        let runtime;
        let entries = 0;
        const primary = new Error("binding getter failure");
        const factory = new VirRuntimeFactory({
          wasmBytes,
          requireHostBindings: true,
          imports(module, hostState) {
            attached = hostState;
            const imports = createVirImports(module, {}, hostState);
            const dispatch = imports.env.vir_js_call_objects;
            imports.env.vir_js_call_objects = (...args) => {
              entries++;
              return dispatch(...args);
            };
            return imports;
          },
          hostBindings: {
            get "test.disposal.visit"() {
              runtime = attached.runtime ?? runtime;
              if (mode !== "healthy") runtime.dispose();
              if (mode === "dispose-and-throw") throw primary;
              return () => {};
            },
          },
        });
        if (entry === "load") runtime = await factory.createRuntime();
        const install = async () => entry === "factory"
          ? factory.createRuntime({ irPackageSet })
          : runtime.loadIrPackageSetBytes(irPackageSet);
        const label = `${profile} ${entry} binding getter ${mode}`;
        try {
          if (mode === "healthy") {
            await install();
            assert.equal(runtime.call("ReentrantDisposal.readInstalled"), 41n, label);
          } else {
            await assert.rejects(install, mode === "dispose"
              ? /has been disposed/
              : (error) => error === primary, label);
            assert.equal(runtime.disposed, true, label);
            assert.equal(runtime.interfaceManifest, null, label);
          }
          assert.equal(entries, mode === "healthy" ? 1 : 0, `${label} initializer entries`);
        } finally {
          runtime?.dispose();
        }
      }
    }
    console.log(`disposal while checking required bindings: ${profile} PASS`);

    for (const entry of ["named", "callback"]) {
      let entries = 0;
      const factory = new VirRuntimeFactory({
        wasmBytes,
        imports(module, hostState) {
          const imports = createVirImports(module, {}, hostState);
          const dispatch = imports.env.vir_js_call_objects;
          // Count attempts before the host bridge can reject a retired runtime.
          imports.env.vir_js_call_objects = (...args) => {
            entries++;
            return dispatch(...args);
          };
          return imports;
        },
        hostBindings: { "test.disposal.visit": () => {} },
      });
      const runtime = await factory.createRuntime({ irPackageSet });
      try {
        const call = entry === "named"
          ? (value) => runtime.call("ReentrantDisposal.count", value)
          : runtime.call("ReentrantDisposal.makeCounter");
        entries = 0;
        const label = `${profile} ${entry}`;
        assert.equal(call([1n]), 1n, label);
        assert.equal(entries, 1, `${label} healthy call must reach the host import`);
        entries = 0;
        const values = [0n];
        Object.defineProperty(values, 0, {
          get() {
            runtime.dispose();
            return 1n;
          },
        });
        assert.throws(() => call(values),
          entry === "named" ? /has been disposed/ : /live Lean object handle resource/,
          label);
        assert.equal(entries, 0, `${label} must not enter the Lean body after disposal`);
      } finally {
        runtime.dispose();
      }
    }
    console.log(`disposal during named and callback argument conversion: ${profile} PASS`);
  }
} finally {
  await rm(directory, { recursive: true, force: true });
}
