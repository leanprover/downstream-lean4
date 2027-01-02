/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { runtimeSourceCandidates } from "../../scripts/analysis/wasm-size-report/lean-object.mjs";
import { parseLinkMap } from "../../scripts/analysis/wasm-size-report.mjs";

import {
  annotateRuntimeContextTree,
  annotateSurfaceSummaries,
  binaryPayload,
  buildOwnershipTree,
  buildSectionTree,
  connectSurfaceLinks,
  countKind,
  indexSurfaceLinks,
  runtimeBoundaryObjects,
} from "../../scripts/analysis/wasm-size-report/model.mjs";

test("repeated Lean archive members retain their distinct sources in archive order", async (t) => {
  const root = mkdtempSync(join(tmpdir(), "lean-archive-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const cases = [
    ["libleanrt.a", "process.cpp", ["runtime", "runtime/uv"]],
    ["libleancpp.a", "init_module.cpp", ["util", "kernel", "library", "library/constructions"]],
  ];
  mkdirSync(join(root, "src/initialize"), { recursive: true });
  for (const [, file, groups] of cases) {
    for (const group of groups) {
      const dir = join(root, "src", group);
      mkdirSync(dir, { recursive: true });
      writeFileSync(join(dir, file), "");
    }
  }
  const sources = await runtimeSourceCandidates(root, new Map());
  await assert.rejects(
    runtimeSourceCandidates(root, new Map([["src/runtime/uv/process.cpp", {}]])),
    /ambiguous native archive member.*libleanrt\.a\/process\.cpp\.o/,
  );
  for (const [archive, file, groups] of cases) {
    assert.deepEqual(
      sources.get(`${archive}/${file}.o`).map((source) => source.path),
      groups.map((group) => `src/${group}/${file}`),
    );
  }
});

test("binary and section models retain sizes and account for framing bytes", () => {
  const report = {
    rawBytes: 120,
    gzipBytes: 61,
    sections: [
      { label: "Code", rawBytes: 80, gzipBytes: 40 },
      { label: "Data", rawBytes: 20, gzipBytes: 12 },
    ],
  };
  assert.deepEqual(binaryPayload(report, "/tmp/vir-release.wasm"), {
    file: "vir-release.wasm",
    rawBytes: 120,
    gzipBytes: 61,
    sections: [
      { name: "Code", rawBytes: 80, gzipBytes: 40 },
      { name: "Data", rawBytes: 20, gzipBytes: 12 },
    ],
  });
  assert.deepEqual(buildSectionTree(report, "release"), {
    id: "release-sections-root",
    name: "Release Wasm binary",
    kind: "root",
    bytes: 120,
    children: [
      { id: "section-0", name: "Code", kind: "section", bytes: 80, gzipBytes: 40 },
      { id: "section-1", name: "Data", kind: "section", bytes: 20, gzipBytes: 12 },
      {
        id: "section-header",
        name: "Wasm header",
        kind: "section",
        bytes: 20,
        gzipBytes: null,
      },
    ],
  });
});

test("linker input paths distinguish Lean sources even when flattened names collide", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "vir-link-map-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const path = join(dir, "link.map");
  const sources = [
    "src/library/constructions_cache.cpp",
    "src/library/constructions/cache.cpp",
    "src/runtime/object.cpp",
    "src/library/ir_interpreter.cpp",
    "stage0/stdlib/Lean/Data/KVMap.c",
  ];
  const inputs = [
    ...sources.map((source) => `build/upstream-probe/obj/lean/${source}.o`),
    "build/upstream-probe/obj/wasm_upstream_shim_src_runtime_object.cpp.o",
  ];
  writeFileSync(path, [
    "- 0 6 CODE",
    ...inputs.map((input, i) => `- ${i} 1 ${input}:(f)`),
  ].join("\n"));
  const report = parseLinkMap(path, { buffer: Buffer.alloc(6) });
  assert.equal(report.details.length, inputs.length);
  const tree = buildOwnershipTree(report);
  const objects = tree.children.flatMap((area) => area.children);
  const byInput = new Map(objects.map((object) => [object.meta.input, object]));
  assert.deepEqual(inputs.map((input) => byInput.get(input).meta.source), [...sources, undefined]);
  assert.equal(byInput.get(inputs[0]).name, "Lean/library/constructions_cache.cpp");
  assert.equal(byInput.get(inputs[1]).name, "Lean/library/constructions/cache.cpp");
  assert.equal(byInput.get(inputs[4]).name, "Lean stage0/Lean/Data/KVMap.c");
  assert.equal(tree.children.find((area) => area.name === "Lean library support").bytes, 2);
  const native = runtimeBoundaryObjects(tree);
  assert.equal(native.size, 4);
  assert.equal(native.get(sources[0]), byInput.get(inputs[0]));
});

test("archive matching rejects missing or ambiguous source identity", () => {
  const source = "src/runtime/alloc.cpp";
  const tree = (symbols) => buildOwnershipTree({ codeDataBytes: 2, symbols });
  assert.throws(() => runtimeBoundaryObjects(tree([symbol()])), /no Lean source paths/);
  const duplicate = tree([symbol({ source }), symbol({ source, input: "other/alloc.cpp.o" })]);
  assert.throws(() => runtimeBoundaryObjects(duplicate), /duplicate Lean linker input/);
});

test("ownership models aggregate symbols and connect runnable-surface declarations", () => {
  const tree = buildOwnershipTree({
    codeDataBytes: 100,
    symbols: [
      symbol({ rawBytes: 30, name: "lean_alloc", displayName: "lean_alloc" }),
      symbol({ rawBytes: 5, name: "lean_alloc", displayName: "lean::alloc" }),
      symbol({ rawBytes: 20, name: "lean_free", displayName: "lean::free" }),
      symbol({
        area: "VIR JS/WASM ABI",
        input: "build/wasm_upstream_shim_abi_call_abi.cpp.o",
        object: "wasm_upstream_shim_abi_call_abi.cpp.o",
        rawBytes: 25,
        name: "vir_call",
        displayName: "vir_call",
      }),
      symbol({ rawBytes: 0, name: "discarded", displayName: "discarded" }),
    ],
  });

  assert.equal(tree.bytes, 100);
  assert.deepEqual(tree.children.map((child) => [child.name, child.bytes]), [
    ["Lean C runtime", 55],
    ["VIR JS/WASM ABI", 25],
    ["Unattributed Code+Data", 20],
  ]);
  const runtimeObject = tree.children[0].children[0];
  assert.equal(runtimeObject.name, "Lean/runtime/alloc.cpp");
  assert.deepEqual(runtimeObject.children.map((child) => [child.name, child.bytes]), [
    ["lean::alloc", 35],
    ["lean::free", 20],
  ]);
  assert.equal(countKind(tree, "area"), 3);
  assert.equal(countKind(tree, "object"), 2);
  assert.equal(countKind(tree, "symbol"), 3);

  const links = indexSurfaceLinks({
    externs: [
      {
        name: "Lean.alloc",
        module: "Lean.Runtime",
        status: "native",
        targets: ["lean_alloc"],
        primaryRoots: 2,
        primaryPublicRoots: 1,
      },
      {
        name: "Lean.missing",
        module: "Lean.Runtime",
        status: "missing",
        targets: ["lean_missing"],
      },
    ],
  });
  assert.equal(connectSurfaceLinks(tree, links), 1);
  annotateSurfaceSummaries(tree);
  assert.deepEqual(tree.meta.surfaceSummary, {
    entries: 1,
    nativeEntries: 1,
    missingEntries: 0,
    primaryRoots: 2,
    primaryPublicRoots: 1,
  });
  assert.deepEqual(runtimeObject.meta.surfaceDeclarations.map((entry) => entry.name), [
    "Lean.alloc",
  ]);
});

test("runtime context annotation summarizes functions, boundaries, and frontier pressure", () => {
  const nativeDeclaration = surfaceDeclaration({
    name: "Lean.alloc",
    status: "native",
    primaryRoots: 2,
    primaryPublicRoots: 1,
  });
  const missingDeclaration = surfaceDeclaration({
    name: "Lean.missing",
    status: "missing",
    primaryRoots: 1,
  });
  const tree = {
    id: "runtime-root",
    name: "Runtime",
    kind: "root",
    bytes: 200,
    children: [
      {
        id: "member",
        name: "alloc.o",
        kind: "runtimeMember",
        bytes: 150,
        meta: { zeroFillBytes: 10 },
        children: [
          {
            id: "function-a",
            name: "lean_alloc",
            kind: "runtimeFunction",
            bytes: 100,
            meta: {
              inVirBoundary: true,
              retainedWasmBytes: 40,
              surfaceDeclarations: [nativeDeclaration],
            },
          },
          {
            id: "overhead",
            name: "Object metadata",
            kind: "runtimeOverhead",
            bytes: 50,
            meta: { inVirBoundary: false },
          },
        ],
      },
      {
        id: "function-b",
        name: "lean_missing",
        kind: "runtimeFunction",
        bytes: 50,
        meta: {
          inVirBoundary: false,
          retainedWasmBytes: 0,
          surfaceDeclarations: [missingDeclaration],
        },
      },
    ],
  };

  const annotations = annotateRuntimeContextTree(tree);
  assert.deepEqual(annotations.surfaceSummary, {
    entries: 2,
    nativeEntries: 1,
    missingEntries: 1,
    primaryRoots: 3,
    primaryPublicRoots: 1,
  });
  assert.deepEqual(
    {
      functionCount: tree.meta.functionCount,
      functionBytes: tree.meta.functionBytes,
      overheadBytes: tree.meta.overheadBytes,
      retainedFunctionCount: tree.meta.retainedFunctionCount,
      retainedNativeFunctionBytes: tree.meta.retainedNativeFunctionBytes,
      retainedWasmFunctionBytes: tree.meta.retainedWasmFunctionBytes,
      zeroFillBytes: tree.meta.zeroFillBytes,
    },
    {
      functionCount: 2,
      functionBytes: 150,
      overheadBytes: 50,
      retainedFunctionCount: 1,
      retainedNativeFunctionBytes: 100,
      retainedWasmFunctionBytes: 40,
      zeroFillBytes: 10,
    },
  );
  assert.equal(tree.meta.boundaryDensity, 0.5);
  assert.equal(tree.meta.frontierDensity, 3 * (1024 ** 2) / 200);
  assert.equal(annotations.maxFrontierDensity, 2 * (1024 ** 2) / 100);
});

function symbol(overrides = {}) {
  return {
    area: "Lean C runtime",
    input: "build/upstream-probe/obj/lean/src/runtime/alloc.cpp.o",
    object: "Lean/runtime/alloc.cpp",
    section: "CODE",
    name: "lean_alloc",
    displayName: "lean_alloc",
    rawBytes: 1,
    ...overrides,
  };
}

function surfaceDeclaration(overrides = {}) {
  return {
    name: "Lean.entry",
    module: "Lean.Runtime",
    status: "native",
    target: "lean_entry",
    primaryRoots: 0,
    primaryPublicRoots: 0,
    frontierCosts: [],
    ...overrides,
  };
}
