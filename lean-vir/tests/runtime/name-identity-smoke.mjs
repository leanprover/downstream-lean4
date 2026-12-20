/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import test from "node:test";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { encodeInterfaceManifest, readIrPackageInfo, replaceIrPackageManifest } from "../../scripts/packages/irpkg-format.mjs";
import { INTERFACE_MANIFEST_VERSION } from "../../web/src/runtime/interface-manifest.js";
import { IR_PACKAGE_SECTION, irPackageManifestChecksum } from "../../web/src/runtime/ir-package.js";
import { declarationRecords, readUleb, replaceSection, sectionBytes, uleb } from "./irpkg-fixture.mjs";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const dispatchNumerals = [4294967296n, 4294967297n];
const hostSource = `
open Lean.Vir

@[vir_js "test.nameIdentity.zero"] opaque hostZero : RuntimeM Bool
@[vir_export] def dispatchZero : RuntimeM Bool := hostZero

@[vir_js "test.nameIdentity.one"] opaque hostOne (value : Bool) : Bool := value
@[vir_export] def dispatchOne (value : Bool) : Bool := hostOne value
`;
const hostBindings = {
  "test.nameIdentity.zero": () => true,
  "test.nameIdentity.one": value => !value,
};

const directory = await mkdtemp(join(tmpdir(), "vir-name-identity-"));
try {
  const source = await readFile(new URL("../../fixtures/runtime/EscapedCallNames.lean", import.meta.url), "utf8");
  const numerals = [4294967295n, 4294967296n, (1n << 64n) - 2n, (1n << 64n) - 1n, 1n << 128n];
  const numeralNames = [
    ...numerals.map(n => "Lean.Name.num `Large " + n + ","),
    ...dispatchNumerals.map(n => "Lean.Name.num .anonymous " + n + ","),
  ].join(" ");
  const project = await createRuntimeModuleProject(join(directory, "modules"), {
    NameIdentity: source.replace("public meta import Vir.Attributes", "public import Vir.Js\npublic meta import Vir.Attributes")
      .replace("Lean.Name.num `Numeral 1,", "Lean.Name.num `Numeral 1, " + numeralNames)
      + '\n@[vir_export] def boxedIdentity (n : UInt64) : UInt64 := n\n' + hostSource,
  });
  const built = project.build();
  assert.equal(built.status, 0, `${built.stderr}\n${built.stdout}`);
  const path = join(directory, "names.irpkg");
  const generated = project.runVirIrpkg([path, join(directory, "names.report.md"), "--target-marked-module", "NameIdentity"]);
  assert.equal(generated.status, 0, `${generated.stderr}\n${generated.stdout}`);
  const bytes = await readFile(path);
  const info = readIrPackageInfo(bytes);
  assert.equal(info.manifest.version, INTERFACE_MANIFEST_VERSION);
  const runtimeFactory = async profile => createVirRuntimeFactory({
    wasmBytes: await readFile(new URL(`../../web/public/${profile}`, import.meta.url)),
    hostBindings,
  });
  const factory = await runtimeFactory("vir-upstream.wasm");
  const key = parts => parts.map(part => typeof part === "string"
    ? `s${Buffer.from(part, "utf8").toString("hex")}/` : `n${part.num}/`).join("");
  const cases = [
    ["«foo.bar»", ["foo.bar"], 1],
    ["Numeric.«1»", ["Numeric", "1"], 2],
    ["Numeral.1", ["Numeral", { num: "1" }], 2],
    ...numerals.map(n => [`Large.${n}`, ["Large", { num: n.toString() }], 2]),
    ["café", ["café"], 3],
    ["αβ₁", ["αβ₁"], 4],
    ["Empty.«»", ["Empty", ""], 2],
    ["Closing.»", ["Closing", "»"], 2],
    ["#meta.part.with.dot", ["#meta", "part.with.dot"], 5],
    ["Hygienic.part.with.dot._hyg", ["Hygienic", "part.with.dot", "_hyg"], 2],
  ];
  await test("structural keys preserve exotic exported entry names", async () => {
    const runtime = await factory.createRuntime({ irPackageSet: [bytes] });
    try {
      for (const [entry, parts, increment] of cases) {
        assert.equal(info.manifest.exports.find(value => value.entry === entry)?.nameKey, key(parts), entry);
        assert.equal(runtime.call(entry, 10), BigInt(10 + increment));
      }
    } finally { runtime.dispose(); }
  });
  for (const [profile, profileFactory] of [
    ["release", factory],
    ["dev", await runtimeFactory("vir-upstream.dev.wasm")],
  ]) {
    for (const numeral of dispatchNumerals) {
      const entry = String(numeral);
      const exportIndex = info.manifest.exports.findIndex(value => value.nameKey === `n${entry}/`);
      assert.equal(info.manifest.exports[exportIndex]?.entry, entry);
      await test(`${profile} preserves atomic Name ${entry} alongside dispatchers of both arities`, async () => {
        const runtime = await profileFactory.createRuntime({ irPackageSet: [bytes] });
        try {
          assert.equal(runtime.call("dispatchZero"), true);
          assert.equal(runtime.call("dispatchOne", true), false);
          assert.equal(runtime.call(entry, 10), 12n);
          assert.equal(runtime.call("dispatchOne", false), true);
        } finally { runtime.dispose(); }
      });
      await test(`${profile} rejects an unimplemented atomic extern ${entry} during preparation`, async () => {
        const malformed = replaceWithExtern(bytes, exportIndex);
        const runtime = await profileFactory.createRuntime();
        try {
          assert.throws(() => runtime.loadIrPackageSetBytes([malformed]),
            new RegExp(`IR declaration \`${entry}\` is an extern with no native implementation`));
          assert.equal(runtime.packageDeclCount(), 0);
          assert.equal(runtime.failure, null);
          runtime.loadIrPackageSetBytes([bytes]);
          assert.equal(runtime.call(entry, 10), 12n);
          assert.equal(runtime.call("dispatchZero"), true);
        } finally { runtime.dispose(); }
      });
    }
  }
  await test("checksum-consistent structural identity mismatch rejects before finish and permits retry", async () => {
    const renamed = structuredClone(info.manifest);
    renamed.exports[0].nameKey = key(["missing"]);
    const runtime = await factory.createRuntime();
    let finishes = 0;
    const original = runtime.exports;
    runtime.exports = { ...original, vir_finish_ir_package_set() { finishes++; return original.vir_finish_ir_package_set(); } };
    try {
      assert.throws(() => runtime.loadIrPackageSetBytes([replaceIrPackageManifest(bytes, renamed)]), /manifest\/binary contract mismatch:.*entry/);
      assert.equal(finishes, 0);
      assert.equal(runtime.packageDeclCount(), 0);
      runtime.loadIrPackageSetBytes([bytes]);
      assert.equal(runtime.call("café", 10), 13n);
    } finally { runtime.dispose(); }
  });
  await test("retired export keys reject before initialization and allow retry", async () => {
    const reserved = structuredClone(info.manifest);
    reserved.metadata.testPadding = "x".repeat(256);
    const padded = replaceIrPackageManifest(bytes, reserved);
    for (const field of ["id", "jsName"]) {
      const legacy = structuredClone(reserved);
      delete legacy.metadata.testPadding;
      legacy.exports[0][field] = "legacy";
      const malformed = rewriteSameLengthManifest(padded, legacy);
      const runtime = await factory.createRuntime();
      const original = runtime.exports;
      let begins = 0;
      let finishes = 0;
      runtime.exports = { ...original,
        vir_begin_ir_package_set() { begins++; return original.vir_begin_ir_package_set(); },
        vir_finish_ir_package_set() { finishes++; return original.vir_finish_ir_package_set(); },
      };
      try {
        assert.throws(() => runtime.loadIrPackageSetBytes([malformed]), /is retired; use the full Lean entry name/);
        assert.equal(begins, 0);
        assert.equal(finishes, 0);
        assert.equal(runtime.packageDeclCount(), 0);
        assert.equal(runtime.interfaceManifest, null);
        assert.equal(runtime.failure, null);
        runtime.loadIrPackageSetBytes([bytes]);
        assert.equal(runtime.call("café", 10), 13n);
        assert.equal("exportsByName" in runtime, false);
      } finally { runtime.dispose(); }
    }
  });
  await test("old manifests reject before initialization and permit a current-package retry", async () => {
    const canonical = replaceIrPackageManifest(bytes, info.manifest);
    for (const version of [6, 7, 8, 9, 10, 11, 12, 14]) {
      const legacy = structuredClone(info.manifest);
      legacy.version = legacy.metadata.manifestVersion = version;
      // Bypass the writer's current-schema validation. Changing only the two
      // versions plus JSON whitespace preserves offsets and isolates admission.
      const oldPackage = rewriteSameLengthManifest(canonical, legacy);
      const runtime = await factory.createRuntime();
      let finishes = 0;
      const original = runtime.exports;
      runtime.exports = { ...original, vir_finish_ir_package_set() {
        finishes++;
        return original.vir_finish_ir_package_set();
      } };
      try {
        assert.throws(
          () => runtime.loadIrPackageSetBytes([oldPackage]),
          new RegExp(`version: ${INTERFACE_MANIFEST_VERSION}.*regenerate packages with the matching SDK`),
        );
        assert.equal(finishes, 0);
        assert.equal(runtime.packageDeclCount(), 0);
        assert.equal(runtime.interfaceManifest, null);
        assert.equal(runtime.failure, null);
        runtime.loadIrPackageSetBytes([bytes]);
        assert.equal(finishes, 1);
        assert.equal(runtime.call("café", 10), 13n);
      } finally { runtime.dispose(); }
    }
  });
} finally { await rm(directory, { recursive: true, force: true }); }

// Rewrite only the chosen declaration's tag and payload. The producer
// correctly refuses to emit an unimplemented extern for this runtime.
function replaceWithExtern(bytes, exportIndex) {
  const summaries = sectionBytes(bytes, IR_PACKAGE_SECTION.EXPORT_SUMMARIES);
  let offset = readUleb(summaries).offset;
  for (let i = 0; i < exportIndex; i++) {
    const ref = readUleb(summaries, offset);
    offset = readUleb(summaries, ref.offset + 1).offset + 1;
  }
  const name = readUleb(summaries, offset).value;
  const record = declarationRecords(bytes).find(record => record.name === name);
  assert.equal(record.tag, 0, "fixture export should have an interpreted base declaration");
  const decls = sectionBytes(bytes, IR_PACKAGE_SECTION.DECLARATIONS);
  const params = readUleb(decls, record.payloadOffset);
  let resultType = params.offset;
  for (let i = 0; i < params.value; i++) resultType = readUleb(decls, resultType).offset + 2;
  const signature = decls.subarray(record.payloadOffset, resultType + 1);
  return replaceSection(bytes, IR_PACKAGE_SECTION.DECLARATIONS, Buffer.concat([
    decls.subarray(0, record.lengthOffset - 1),
    Buffer.from([1, ...uleb(signature.length)]),
    signature,
    decls.subarray(record.payloadOffset + record.payloadLength),
  ]));
}

function rewriteSameLengthManifest(bytes, manifest) {
  const section = readIrPackageInfo(bytes).package.sections.find(
    value => value.kind === IR_PACKAGE_SECTION.INTERFACE_MANIFEST,
  );
  assert.ok(section, "fixture must contain an interface manifest");
  // Keep shared wire indices even when bypassing admission for negative fixtures.
  const text = JSON.stringify(encodeInterfaceManifest(manifest));
  const missingBytes = section.byteLength - 12 - Buffer.byteLength(text);
  assert.ok(missingBytes >= 0, "version fixture must fit the existing section");
  const manifestBytes = new TextEncoder().encode(text + " ".repeat(missingBytes));
  assert.equal(manifestBytes.byteLength, section.byteLength - 12);
  const output = Uint8Array.from(bytes);
  output.set(manifestBytes, section.offset + 12);
  new DataView(output.buffer).setBigUint64(section.offset, irPackageManifestChecksum(manifestBytes), true);
  return output;
}
