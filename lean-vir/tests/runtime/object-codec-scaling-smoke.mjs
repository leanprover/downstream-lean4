/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { parseArgs } from "node:util";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { createRuntimeModuleProject } from "./shared.mjs";

const { values: options } = parseArgs({ options: {
  package: { type: "string" },
  "emit-package": { type: "string" },
  wasm: { type: "string" },
  runs: { type: "string" },
  rows: { type: "string", default: "2048" },
  mode: { type: "string", default: "both" },
  factor: { type: "string", multiple: true },
} });
const rows = Number(options.rows);
const factors = (options.factor ?? ["1", "2", "4", "8"]).map(Number);
const runs = Number(options.runs ?? 1);
assert.ok(Number.isSafeInteger(rows) && rows > 0);
assert.ok(Number.isSafeInteger(runs) && runs > 0);
assert.ok(factors.every(factor => Number.isSafeInteger(factor) && factor > 0));
assert.ok(["both", "rpc", "json-safe"].includes(options.mode));

const jsonSafe = { argumentRepresentation: "json-safe-v1" };
const jsonRoundTrip = { ...jsonSafe, resultRepresentation: "json-safe-v1" };

function rpcRow(index) {
  return {
    kind: "object",
    fields: {
      keys: ["title", "children"],
      values: [
        { kind: "string", value: `Section ${index}` },
        { kind: "array", value: [
          { kind: "number", fields: { mantissa: -(2n ** 60n) + BigInt(index), exponent: 2n } },
          { kind: "string", value: `Example ${index} – α` },
          { kind: "bool", value: index % 2 === 0 },
          { kind: "null" },
        ] },
      ],
    },
  };
}

function documentRow(index) {
  return {
    kind: "heading",
    fields: { title: `Section ${index}`, level: String(index % 6 + 1), children: [
      { kind: "group", value: [
        { kind: "text", value: `Example ${index} – α` },
        { kind: "text", value: `More detail for section ${index}` },
      ] },
    ] },
  };
}

function repeatRows(kind, base, factor) {
  return { kind, value: Array.from({ length: factor }, () => base).flat() };
}

async function buildPackage(directory) {
  const module = "ObjectCodecScaling";
  const source = await readFile(new URL(`./${module}.lean`, import.meta.url), "utf8");
  const project = await createRuntimeModuleProject(join(directory, "modules"), { [module]: source });
  const built = project.build();
  assert.equal(built.status, 0, built.stderr + built.stdout);
  const path = join(directory, "object-codec-scaling.irpkg");
  const generated = project.runVirIrpkg([path, `${path}.md`, "--target-marked-module", module]);
  assert.equal(generated.status, 0, generated.stderr + generated.stdout);
  return readFile(path);
}

function callAndCheck(runtime, { mode, input }, expected) {
  if (mode === "rpc") {
    assert.equal(runtime.call("ObjectCodecScaling.rpcWidth", input), expected);
  } else {
    assert.equal(runtime.callWith(jsonSafe, "ObjectCodecScaling.documentWidth", input), expected);
  }
}

function checkHeapGrowth(runtime) {
  const { memory } = runtime.exports;
  const blockBytes = 65536;
  const blocks = [];
  let grows = 0;
  try {
    for (let i = 0; i < 128; i++) {
      const before = memory.buffer.byteLength;
      const ptr = runtime.allocByteLength(blockBytes, "heap growth probe");
      blocks.push(ptr);
      if (before !== memory.buffer.byteLength) grows++;
      new DataView(memory.buffer, ptr, blockBytes).setUint32(blockBytes - 4, i);
    }
    assert.ok(grows < 24, `128 page-sized allocations grew memory ${grows} times`);
    const view = new DataView(memory.buffer);
    for (const [i, ptr] of blocks.entries())
      assert.equal(view.getUint32(ptr + blockBytes - 4), i, "growth preserves live allocations");
  } finally {
    for (const ptr of blocks.reverse()) runtime.freeBytes(ptr);
  }
}

// Rewrite only the defined memory section of a test copy. Use real runtime
// binaries with a smaller memory budget without rebuilding either profile.
function withMemoryLimit(wasmBytes, maxPages) {
  let offset = 8; // Wasm magic and version
  function readU32() {
    let value = 0;
    for (let shift = 0; shift < 35; shift += 7) {
      const byte = wasmBytes[offset++];
      value |= (byte & 0x7f) << shift;
      if (byte < 0x80) return value >>> 0;
    }
    throw new Error("invalid Wasm u32");
  }
  while (offset < wasmBytes.length) {
    const start = offset;
    const id = wasmBytes[offset++];
    const size = readU32();
    const end = offset + size;
    if (id !== 5) { // Memory section
      offset = end;
      continue;
    }
    assert.equal(readU32(), 1, "expected one defined memory");
    const flags = readU32();
    assert.ok(flags === 0 || flags === 1, "expected unshared wasm32 memory");
    const minStart = offset;
    const minPages = readU32();
    const minimum = wasmBytes.subarray(minStart, offset);
    assert.ok(minPages <= maxPages && maxPages >= 128 && maxPages < 16384);
    if (flags === 1) assert.ok(readU32() >= maxPages);
    assert.equal(offset, end, "unexpected trailing memory section bytes");
    // The test maxima fit in two ULEB128 bytes.
    const maximum = [(maxPages & 0x7f) | 0x80, maxPages >> 7];
    const memory = [1, 1, ...minimum, ...maximum];
    const section = Buffer.from([id, memory.length, ...memory]);
    return Buffer.concat([wasmBytes.subarray(0, start), section, wasmBytes.subarray(end)]);
  }
  throw new Error("missing Wasm memory section");
}

async function checkCappedStrings(wasmBytes, packageBytes) {
  const text = "x".repeat(2 * 1024 * 1024);
  const input = { kind: "group", value: [
    { kind: "text", value: text },
    { kind: "text", value: text + "y" },
  ] };
  for (const maxPages of [160, 192]) { // 10 MiB and 12 MiB
    const factory = createVirRuntimeFactory({ wasmBytes: withMemoryLimit(wasmBytes, maxPages) });
    const runtime = await factory.createRuntime({ irPackageSet: [packageBytes] });
    try {
      assert.deepEqual(
        runtime.callWith(jsonRoundTrip, "ObjectCodecScaling.documentIdentity", input),
        input,
      );
      assert.equal(
        runtime.callWith(jsonSafe, "ObjectCodecScaling.documentWidth", { kind: "group", value: [] }),
        0n,
      );
    } finally {
      runtime.dispose();
    }
  }
}

function run(runtime) {
  const indices = Array.from({ length: rows }, (_, i) => i);
  const cases = [];
  for (const [mode, kind, makeRow] of [["rpc", "array", rpcRow], ["json-safe", "group", documentRow]]) {
    if (options.mode !== "both" && options.mode !== mode) continue;
    const base = indices.map(makeRow);
    for (const factor of factors) {
      const input = repeatRows(kind, base, factor);
      const bytes = Buffer.byteLength(JSON.stringify(input, (_key, value) =>
        typeof value === "bigint" ? value.toString() : value));
      cases.push({ mode, input, bytes, factor, samples: [] });
    }
  }
  // Prime codec compilation and Wasm tiering before timing.
  for (const measurement of cases) callAndCheck(runtime, measurement, BigInt(measurement.input.value.length));
  for (let round = 0; round < runs; round++) {
    for (let offset = 0; offset < cases.length; offset++) {
      const measurement = cases[(round + offset) % cases.length];
      const expected = BigInt(measurement.input.value.length);
      const start = performance.now();
      callAndCheck(runtime, measurement, expected);
      measurement.samples.push(performance.now() - start);
    }
  }

  if (options.runs !== undefined) {
    console.log(JSON.stringify(cases.map(({ mode, bytes, factor, samples }) => ({ mode, bytes, factor, samples }))));
    return;
  }
  assert.deepEqual(runtime.call("ObjectCodecScaling.rpcIdentity", rpcRow(0)), rpcRow(0));
  const unicode = { kind: "group", value: [
    { kind: "text", value: "" },
    { kind: "text", value: "α雪😀\u0000".repeat(8192) },
    { kind: "text", value: "tail α雪😀\u0000" },
  ] };
  assert.deepEqual(
    runtime.callWith(jsonRoundTrip, "ObjectCodecScaling.documentIdentity", unicode),
    unicode,
  );
  const large = repeatRows("group", indices.map(documentRow), 8);
  const invalid = {
    kind: "group",
    value: [...large.value.slice(0, -1), { kind: "heading", fields: { title: "invalid", level: "01", children: [] } }],
  };
  const checkRecovery = () => {
    assert.throws(() => runtime.callWith(jsonSafe, "ObjectCodecScaling.documentWidth", invalid),
      /canonical unsigned decimal/);
    assert.equal(runtime.failure, null);
    assert.equal(runtime.exports.vir_resource_roots_active(), 0);
    callAndCheck(runtime, { mode: "json-safe", input: large }, BigInt(large.value.length));
  };
  checkRecovery();
  const warmedCapacity = runtime.exports.memory.buffer.byteLength;
  for (let i = 0; i < 3; i++) checkRecovery();
  assert.equal(runtime.exports.memory.buffer.byteLength, warmedCapacity,
    "repeated late failures and successful calls reuse the warmed heap");
}

const directory = await mkdtemp(join(tmpdir(), "vir-object-codec-scaling-"));
try {
  const packageBytes = options.package ? await readFile(options.package) : await buildPackage(directory);
  if (options["emit-package"]) await writeFile(options["emit-package"], packageBytes);
  const profiles = options.wasm ? [options.wasm] : [
    new URL("../../web/public/vir-upstream.wasm", import.meta.url),
    new URL("../../web/public/vir-upstream.dev.wasm", import.meta.url),
  ];
  for (const profile of options["emit-package"] ? [] : profiles) {
    const wasmBytes = await readFile(profile);
    if (options.runs === undefined) await checkCappedStrings(wasmBytes, packageBytes);
    const factory = createVirRuntimeFactory({ wasmBytes });
    const runtime = await factory.createRuntime({ irPackageSet: [packageBytes] });
    try {
      if (options.runs === undefined) checkHeapGrowth(runtime);
      run(runtime);
    }
    finally { runtime.dispose(); }
  }
  if (options.runs === undefined && options["emit-package"] === undefined)
    console.log("Recursive object and JSON-safe codec scaling smoke passed");
} finally {
  await rm(directory, { recursive: true, force: true });
}
