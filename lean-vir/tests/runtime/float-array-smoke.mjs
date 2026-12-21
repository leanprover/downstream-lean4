/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { runInNewContext } from "node:vm";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { assert, generateIrPackage, join, manifestEntry, readFile } from "./shared.mjs";

const rawBits = BigUint64Array.of(
  0n, 0x8000000000000000n, 0x7ff0000000000000n, 0xfff0000000000000n,
  0x7ff800000000abcdn, 0x3ff4000000000000n, 1n,
);
const specials = new Float64Array(rawBits.buffer);
const large = Float64Array.from({ length: 131072 }, (_, i) => (i - 65536) * 0.125);
const bits = view => new BigUint64Array(view.buffer, view.byteOffset, view.length);

function expectStandalone(view, wasmBuffer) {
  assert.ok(view.buffer instanceof ArrayBuffer);
  assert.notEqual(view.buffer, wasmBuffer);
  assert.equal(view.byteOffset, 0);
  assert.equal(view.byteLength, view.buffer.byteLength);
}

const dir = await mkdtemp(join(tmpdir(), "vir-float-array-"));
try {
  const pkg = join(dir, "float-array.irpkg");
  await generateIrPackage("FloatArrayValues",
    new URL("../../fixtures/runtime/FloatArrayValues.lean", import.meta.url), pkg, "marked");
  const packageBytes = await readFile(pkg);
  for (const profile of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    const wasmBytes = await readFile(new URL(`../../web/public/${profile}`, import.meta.url));
    const runtime = await createVirRuntime({
      wasmBytes, irPackageSet: [packageBytes],
      hostBindings: {
        "floatArray.fromJs": value => value,
        "floatArray.toJs": value => value,
        "floatArray.fromJsBytes": value => value,
      },
    });
    try {
      const pair = { native: { type: { tag: "floatArray" } }, value: { tag: "float64Array" } };
      const entry = manifestEntry(runtime.interfaceManifest, "FloatArrayValues.echo");
      assert.deepEqual(entry.args[0].type, pair);
      assert.deepEqual(entry.result, pair);
      const call = (name, ...args) => runtime.call(`FloatArrayValues.${name}`, ...args);
      for (const [name, values] of [
        ["echo", new Float64Array(0)],
        ["echo", specials],
        ["echo", specials.subarray(1, 5)],
        ["echo", large],
        ["echoBytes", new Uint8Array(0)],
        ["echoBytes", Uint8Array.of(0, 29, 255)],
      ]) {
        const first = call(name, values);
        const second = call(name, values);
        const wasmBuffer = runtime.exports.memory.buffer;
        for (const output of [first, second]) {
          assert.equal(output.constructor, values.constructor);
          expectStandalone(output, wasmBuffer);
          assert.deepEqual(output, values);
          assert.notEqual(output.buffer, values.buffer);
          if (output instanceof Float64Array) assert.deepEqual(bits(output), bits(values));
        }
        assert.notEqual(first.buffer, second.buffer);
        const transferred = structuredClone(first, { transfer: [first.buffer] });
        assert.throws(() => new Uint8Array(first.buffer), TypeError);
        assert.equal(runtime.exports.memory.buffer, wasmBuffer);
        assert.deepEqual(transferred, values);
        if (transferred instanceof Float64Array) assert.deepEqual(bits(transferred), bits(values));
        assert.deepEqual(second, values);
        assert.deepEqual(call(name, values), values);
      }
      assert.equal(call("size", large), BigInt(large.length));
      for (const [index, word] of rawBits.entries()) {
        const observed = call("bits", specials, index);
        // The array codec preserves the raw payload. The scalar Float path
        // used by get! and toBits can canonicalize NaNs inside Lean/Wasm.
        if (Number.isNaN(specials[index])) {
          assert.ok(Number.isNaN(new Float64Array(BigUint64Array.of(observed).buffer)[0]));
        } else {
          assert.equal(observed, word);
        }
      }
      const hostValue = call("throughHost", specials);
      expectStandalone(hostValue, runtime.exports.memory.buffer);
      assert.deepEqual(bits(hostValue), rawBits);
      assert.notEqual(hostValue.buffer, specials.buffer);
      assert.deepEqual(call("throughHostBytes", runInNewContext("Uint8Array.of(7, 42)")),
        Uint8Array.of(7, 42));

      const callback = call("callback", undefined);
      const allocate = runtime.allocByteLength;
      function acrossGrowth(run) {
        const pointer = allocate.call(runtime, 16, "borrowed array fixture");
        const memory = runtime.exports.memory;
        const floats = new Float64Array(memory.buffer, pointer, 1);
        const bytes = new Uint8Array(memory.buffer, pointer + 8, 2);
        floats[0] = 37.5;
        bytes.set([17, 81]);
        let grew = false;
        runtime.allocByteLength = function (size, label) {
          if (!grew) {
            memory.grow(1);
            grew = true;
          }
          return allocate.call(this, size, label);
        };
        try {
          run(floats, bytes);
          assert.ok(grew);
          assert.equal(floats.byteLength, 0);
          assert.equal(bytes.byteLength, 0);
        } finally {
          runtime.allocByteLength = allocate;
          runtime.freeBytes(pointer);
        }
      }
      acrossGrowth(floats => assert.deepEqual(call("secondFloats", specials, floats), Float64Array.of(37.5)));
      acrossGrowth((_, bytes) => assert.deepEqual(call("secondBytes", Uint8Array.of(1), bytes), Uint8Array.of(17, 81)));
      acrossGrowth(floats => assert.deepEqual(callback(specials, floats), Float64Array.of(37.5)));

      const expectedOptional = { kind: "some", value: Float64Array.of(37.5) };
      acrossGrowth(floats => {
        const option = Object.assign(Object.create({ kind: "some" }), { value: floats });
        assert.deepEqual(call("secondOptional", specials, option), expectedOptional);
      });
      for (const inherited of [false, true]) {
        acrossGrowth(floats => {
          let reads = 0;
          const tag = {
            get kind() {
              reads++;
              assert.equal(floats.byteLength, 0, "read the tag during lowering, after memory growth");
              return "some";
            },
          };
          const option = Object.assign(inherited ? Object.create(tag) : tag, { value: floats });
          assert.deepEqual(call("secondOptional", specials, option), expectedOptional);
          assert.equal(reads, 1);
        });
      }

      acrossGrowth((floats, bytes) => {
        let reads = 0;
        const first = Uint8Array.of(1);
        const output = call("echoNested", {
          get first() { reads++; return first; },
          nested: { kind: "some", value: [{ fst: floats, snd: bytes }] },
        });
        assert.deepEqual(output, {
          first, nested: { kind: "some", value: [{ fst: Float64Array.of(37.5), snd: Uint8Array.of(17, 81) }] },
        });
        assert.equal(reads, 1);
      });

      for (const mode of [{ argumentRepresentation: "json-safe-v1" }, { resultRepresentation: "json-safe-v1" }])
        assert.throws(() => runtime.callWith(mode, "FloatArrayValues.echo", specials),
          /floatArray is unsupported by json-safe-v1/);
      assert.throws(() => call("echo", [1.25]), /must be a Float64Array/);
      const detached = new Float64Array(1);
      structuredClone(detached, { transfer: [detached.buffer] });
      assert.throws(() => call("echo", detached), /attached buffer/);
      assert.deepEqual(bits(call("echo", specials)), rawBits);
      console.log(`${profile}: FloatArray native calls, explicit host conversions and standalone typed-array transfers PASS`);
    } finally { runtime.dispose(); }
  }
} finally { await rm(dir, { recursive: true, force: true }); }
