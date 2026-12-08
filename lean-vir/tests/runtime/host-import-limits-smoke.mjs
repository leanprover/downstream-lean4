/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import test from "node:test";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import {
  IR_PACKAGE_SECTION as SECTION, readIrPackageInfo, replaceIrPackageManifest,
} from "../../scripts/packages/irpkg-format.mjs";
import { irPackageManifestChecksum } from "../../web/src/runtime/ir-package.js";
import { INTERFACE_MANIFEST_VERSION, PACKAGE_FORMAT_VERSION } from "../../web/src/runtime/versions.js";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const forms = [
  ...Array.from({ length: 6 }, (_, index) => ({ args: index + 1, io: false, erased: false })),
  ...Array.from({ length: 6 }, (_, args) => ({ args, io: true, erased: false })),
  { args: 4, io: false, erased: true },
  { args: 3, io: true, erased: true },
  { args: 9, io: false, erased: true },
  { args: 15, io: true, erased: true },
  { args: 1, io: false, erased: false, borrowed: true },
];
while (forms.length < 161) forms.push({ args: 5, io: true, erased: false });
const directory = await mkdtemp(join(tmpdir(), "vir-host-limits-"));
try {
  const project = await createRuntimeModuleProject(join(directory, "modules"), {
    Nullary: ["module", "meta import Vir.Attributes", "public import Vir.Js", "public section",
      "namespace Nullary", '@[vir_js "test.nullary"]', "opaque host : Unit := ()",
      "@[vir_export] def run : Unit := host", "end Nullary"].join("\n"),
    HostLimits: moduleSource("HostLimits", forms),
    ArityOverflow: moduleSource("ArityOverflow", [
      { args: 16, io: false, erased: false },
      { args: 16, io: true, erased: true },
    ]),
    RawString: `module
meta import Vir.Attributes
public import Vir.Js
public section
@[vir_js "test.rawString"] opaque rawString (value : String) : String := value
`,
    RawStringCallback: `module
meta import Vir.Attributes
public import Vir.Js
public section
open Lean.Vir
@[vir_js "test.rawStringArg"] opaque rawArg (f : String → RuntimeM Unit) : RuntimeM Unit
@[vir_js "test.rawStringResult"] opaque rawResult (f : Float → RuntimeM String) : RuntimeM Unit
`,
    HostScalar: `module
meta import Vir.Attributes
public import Vir.Js
public section
namespace HostScalar
open Lean.Vir
@[vir_js "test.lossless.bool"] opaque hostBool (a : Bool) : Bool := a
@[vir_js "test.lossless.float"] opaque hostFloat (a : Float) : Float := a
@[vir_js "test.lossless.floatIO"] opaque hostFloatIO (a : Float) : RuntimeM Float
@[vir_js "test.timestamp"] opaque hostTimestamp (f : Float → RuntimeM Unit) : RuntimeM Unit
@[vir_js "test.predicate"] opaque hostPredicate (f : Float → Bool → RuntimeM Bool) : RuntimeM Bool
@[vir_export] def callBool (a : Bool) : Bool := hostBool a
@[vir_export] def callFloat (a : Float) : Float := hostFloat a
@[vir_export] def callFloatIO (a : Float) : RuntimeM Float := hostFloatIO a
@[vir_export] def callTimestamp : RuntimeM Unit := hostTimestamp fun timestamp => do
  let _ ← hostFloatIO timestamp
  pure ()
@[vir_export] def callPredicate : RuntimeM Bool := hostPredicate fun value flag =>
  pure (if flag then value == 12.5 else value.isNaN)
@[noinline, nospecialize] def countNulls {α : Type} (a b : @& Js.Nullable α) : UInt8 :=
  (if Js.Nullable.isNull a then 1 else 0) +
  (if Js.Nullable.isNull b then 1 else 0)
@[vir_export] def nullsUnit (a : Js.Nullable Unit) : UInt8 := countNulls a a
@[vir_export] def nullsString (a : Js.Nullable (Js String)) : UInt8 := countNulls a a
@[vir_export] def nullableValue (value : @& Js.Nullable Js.Any) : RuntimeM Js.Any :=
  match Js.Nullable.toOption value with
  | none => pure (Js.erase value)
  | some present => pure present
@[vir_export] def floatArray (x : Float) : Float :=
  let a := (FloatArray.emptyWithCapacity 2).push x |>.push 0.0
  let a := FloatArray.mk (a.set! 1 (x + 0.5)).data
  if h : (0 : USize).toNat < a.size then
    let a := a.uset 0 (x + 1.0) h
    if h' : (0 : USize).toNat < a.size then
      a.uget 0 h' + a.get! 1 + a.usize.toNat.toFloat
    else 0.0
  else 0.0
end HostScalar
`,
    HostNames: `module
meta import Vir.Attributes
public import Vir.Js
public section
open Lean.Vir
namespace Names
@[vir_js "test.first"] opaque hook_ (a : Js Unit) : Js Unit := a
@[vir_js "test.second"] opaque hook.«__boxed» (a : Js Unit) : Js Unit := a
@[vir_export] def both (a : Js Unit) : Js Unit := hook_ (hook.«__boxed» a)
end Names
@[vir_export] def vir_js_dispatch_1 (n : Nat) : Nat := n + 1
`,
    DispatcherName: `module
meta import Vir.Attributes
public section
@[vir_export] def vir_js_dispatch_1 (n : Nat) : Nat := n + 1
`,
    HostSet: `module
meta import Vir.Attributes
public import Vir.Js
import HostLimits
import HostScalar
public section
open Lean.Vir
namespace HostSet
@[vir_export] def many (a b c d e : Js String) : RuntimeM (Js String) :=
  HostLimits.call160 a b c d e
@[vir_export] def immediate (a : Float) : Float := HostScalar.callFloat a
end HostSet
`,
  });
  const built = project.build([
    "Nullary", "HostLimits", "ArityOverflow", "HostScalar",
    "HostNames", "DispatcherName", "HostSet",
  ]);
  assert.equal(built.status, 0, `${built.stderr}\n${built.stdout}`);
  const bytes = await generate("HostLimits");
  const info = readIrPackageInfo(bytes);
  assert.equal(info.manifest.hostImports.length, forms.length);
  assert.ok(info.manifest.hostImports.some(entry =>
    entry.args.length === 15 && entry.erasedPrefixArgs === 2 && entry.effect === "runtime"));
  const wasmBytes = await readFile(process.argv[2] ?? new URL("../../web/public/vir-upstream.wasm", import.meta.url));
  const factory = createVirRuntimeFactory({
    wasmBytes,
    hostBindings: Object.fromEntries(forms.map((form, id) => [
      `test.limits.${id}`, (...args) => {
        assert.equal(args.length, form.args, `host ${id} must omit erased/world arguments`);
        return `${id}:${args.join("/")}`;
      },
    ])),
  });

  await test("161 imports preserve wide pure/effectful and erased calls", async () => {
    const runtime = await factory.createRuntime({ irPackageSet: [bytes] });
    try {
      for (const [id, form] of forms.entries()) {
        const args = Array.from({ length: form.args }, (_, i) => `arg${i}`);
        assert.equal(runtime.call(`HostLimits.call${pad(id)}`, ...args), `${id}:${args.join("/")}`);
      }
    } finally { runtime.dispose(); }
  });

  await test("previous package and manifest versions are rejected", async () => {
    const oldPackage = Uint8Array.from(bytes);
    const view = new DataView(oldPackage.buffer, oldPackage.byteOffset, oldPackage.byteLength);
    view.setUint32(4 + view.getUint32(0, true), PACKAGE_FORMAT_VERSION - 1, true);
    await assert.rejects(() => factory.createRuntime({ irPackageSet: [oldPackage] }), /version/);
    const runtime = await factory.createRuntime();
    const ptr = runtime.allocBytes(oldPackage);
    try {
      assert.equal(runtime.exports.vir_begin_ir_package_set(), 1);
      assert.equal(runtime.exports.vir_append_ir_package(ptr, oldPackage.length), 0);
      assert.match(runtime.lastPackageError(), /unsupported IR package version 11/);
      assert.equal(runtime.packageDeclCount(), 0);
    } finally {
      runtime.freeBytes(ptr);
      runtime.dispose();
    }

    const oldManifest = Uint8Array.from(bytes);
    const section = info.package.sections.find(entry => entry.kind === SECTION.INTERFACE_MANIFEST);
    const payload = oldManifest.subarray(section.offset + 12, section.offset + section.byteLength);
    const currentText = new TextDecoder().decode(payload);
    const oldText = currentText.replace(`"version":${INTERFACE_MANIFEST_VERSION}`,
      `"version":${INTERFACE_MANIFEST_VERSION - 1}`);
    assert.notEqual(oldText, currentText);
    const encoded = new TextEncoder().encode(oldText);
    assert.equal(encoded.length, payload.length);
    payload.set(encoded);
    new DataView(oldManifest.buffer).setBigUint64(section.offset, irPackageManifestChecksum(payload), true);
    await assert.rejects(
      () => factory.createRuntime({ irPackageSet: [oldManifest] }),
      new RegExp(`version: ${INTERFACE_MANIFEST_VERSION}.*regenerate packages with the matching SDK`),
    );
  });

  await test("duplicate host display names do not replace structural identity", async () => {
    const aliases = structuredClone(info.manifest);
    for (const entry of aliases.hostImports) entry.name = "client host alias";
    const runtime = await factory.createRuntime({ irPackageSet: [replaceIrPackageManifest(bytes, aliases)] });
    try {
      assert.equal(runtime.call("HostLimits.call127", "a", "b", "c", "d", "e"), "127:a/b/c/d/e");
    } finally { runtime.dispose(); }
  });

  await test("producer rejects nullary constants, 16 JS args, and raw String", () => {
    for (const [module, pattern] of [
      ["Nullary", /nullary JavaScript host imports are unsupported/],
      ["ArityOverflow", /JavaScript import value arity 16 exceeds current limit 15/],
    ]) {
      const result = generateResult(module);
      assert.notEqual(result.status, 0);
      assert.match(`${result.stderr}
${result.stdout}`, pattern);
    }
    const raw = project.build(["RawString"]);
    assert.notEqual(raw.status, 0);
    assert.match(`${raw.stderr}
${raw.stdout}`, /raw Lean type `String` is not a JavaScript boundary type/);
    const callbacks = project.build(["RawStringCallback"]);
    assert.notEqual(callbacks.status, 0);
    for (const name of ["rawArg", "rawResult"]) {
      assert.match(`${callbacks.stderr}\n${callbacks.stdout}`,
        new RegExp(`invalid .+ declaration \`${name}\`: unsupported JavaScript import argument`));
    }
  });

  await test("load-time dispatch preserves lossless immediate scalar codecs and native providers", async () => {
    const scalarBytes = await generate("HostScalar");
    const inspected = readIrPackageInfo(scalarBytes).manifest;
    assert.equal(inspected.hostImports.length, 5, "FloatArray and null use native providers");
    const noOverride = Symbol();
    let override = noOverride;
    const counters = [];
    const roundtrip = value => {
      counters.push(value);
      return override === noOverride ? value : override;
    };
    const scalarFactory = createVirRuntimeFactory({ wasmBytes, hostBindings: {
      "test.lossless.bool": roundtrip,
      "test.lossless.float": roundtrip,
      "test.lossless.floatIO": roundtrip,
    }});
    const runtime = await scalarFactory.createRuntime({ irPackageSet: [scalarBytes] });
    try {
      for (const value of [true, false]) {
        assert.equal(runtime.call("HostScalar.callBool", value), value);
        assert.equal(counters.pop(), value);
      }
      for (const value of [0, -0, Infinity, -Infinity, NaN, 13.25]) {
        for (const name of ["callFloat", "callFloatIO"]) {
          assert(Object.is(runtime.call(`HostScalar.${name}`, value), value));
          assert(Object.is(counters.pop(), value));
        }
      }
      assert.equal(runtime.call("HostScalar.floatArray", 2), 7.5);
      const object = {};
      const roots = runtime.hostState.resourceRootCounts().active;
      for (let iteration = 0; iteration < 128; iteration++) {
        for (const value of [null, undefined, object, false, 0, ""]) {
          for (const name of ["nullsUnit", "nullsString"]) {
            assert.equal(runtime.call(`HostScalar.${name}`, value), value === null ? 2 : 0);
          }
          assert.equal(runtime.call("HostScalar.nullableValue", value), value);
        }
        assert.equal(runtime.hostState.resourceRootCounts().active, roots);
      }
    } finally { runtime.dispose(); }
    for (const [name, invalid, expected] of [
      ["callBool", 1, /must be a boolean/],
      ["callBool", undefined, /must be a boolean/],
      ["callFloat", "42", /must be a number/],
      ["callFloatIO", undefined, /must be a number/],
    ]) {
      override = invalid;
      const next = await scalarFactory.createRuntime({ irPackageSet: [scalarBytes] });
      try {
        assert.throws(() => next.call(`HostScalar.${name}`, name === "callBool" ? true : 0), expected);
      } finally { next.dispose(); }
    }
  });

  await test("effectful callbacks use lossless Float and Bool codecs", async () => {
    const scalarBytes = await generate("HostScalar");
    const seen = [];
    let timestamp;
    let predicateArgs;
    const runtime = await createVirRuntimeFactory({ wasmBytes, hostBindings: {
      "test.timestamp": callback => callback(timestamp),
      "test.lossless.floatIO": value => {
        seen.push(value);
        return value;
      },
      "test.predicate": callback => callback(...predicateArgs),
    }}).createRuntime({ irPackageSet: [scalarBytes] });
    try {
      for (timestamp of [0, -0, Infinity, -Infinity, NaN, 12.5]) {
        assert.equal(runtime.call("HostScalar.callTimestamp"), undefined);
        assert(Object.is(seen.pop(), timestamp));
      }
      for (const [value, flag, expected] of [[12.5, true, true], [0, true, false], [NaN, false, true]]) {
        predicateArgs = [value, flag];
        assert.equal(runtime.call("HostScalar.callPredicate"), expected);
      }
      for (const [input, diagnostic] of [
        [["42", true], /callback argument 1 must be a number/],
        [[0, 1], /callback argument 2 must be a boolean/],
      ]) {
        predicateArgs = input;
        assert.throws(() => runtime.call("HostScalar.callPredicate"), diagnostic);
      }
    } finally { runtime.dispose(); }
  });

  await test("distinct host names with formerly colliding aliases still load", async () => {
    const runtime = await createVirRuntimeFactory({ wasmBytes, hostBindings: {
      "test.first": value => `first(${value})`,
      "test.second": value => `second(${value})`,
    }}).createRuntime({ irPackageSet: [await generate("HostNames")] });
    try {
      assert.equal(runtime.call("Names.both", "x"), "first(second(x))");
      assert.equal(runtime.call("vir_js_dispatch_1", 6n), 7n);
    } finally { runtime.dispose(); }
  });

  await test("an ordinary dispatcher-named export loads with zero imports", async () => {
    const bytes = await generate("DispatcherName");
    assert.equal(readIrPackageInfo(bytes).manifest.hostImports.length, 0);
    const runtime = await factory.createRuntime({ irPackageSet: [bytes] });
    try {
      assert.equal(runtime.call("vir_js_dispatch_1", 6n), 7n);
    } finally { runtime.dispose(); }
  });

  await test("a package set dispatches slots assigned across binary members", async () => {
    const descriptor = join(directory, "set.json");
    const rootPackage = join(directory, "root.irpkg");
    const result = project.runVirIrpkg([rootPackage, join(directory, "set.report.md"),
      "--module-set-output", descriptor, join(directory, "parts"), "HostSet", "root.irpkg",
      "parts", "--target-marked-module", "HostSet"]);
    assert.equal(result.status, 0, `${result.stderr}
${result.stdout}`);
    const { packages } = JSON.parse(await readFile(descriptor, "utf8"));
    const members = await Promise.all(packages.map(member => readFile(join(directory, member.path))));
    const imports = readIrPackageInfo(members.at(-1)).manifest.hostImports;
    assert.equal(imports.length, 2);
    const setFactory = createVirRuntimeFactory({ wasmBytes, hostBindings: {
      "test.limits.160": (...args) => args.join("/"),
      "test.lossless.float": value => value * 2,
    }});
    async function checkCalls(input) {
      const runtime = await setFactory.createRuntime({ irPackageSet: input });
      try {
        assert.equal(runtime.call("HostSet.many", "a", "b", "c", "d", "e"), "a/b/c/d/e");
        assert.equal(runtime.call("HostSet.immediate", 2.5), 5);
      } finally { runtime.dispose(); }
    }
    await checkCalls(members);
    // Keep the aggregate manifest, but place the first binary host record in
    // a dependency member. The dispatcher must still use global slot order.
    await checkCalls([
      replaceSection(members[0], SECTION.HOST_IMPORTS, encodeHosts(imports.slice(0, 1))),
      ...members.slice(1, -1),
      replaceSection(members.at(-1), SECTION.HOST_IMPORTS, encodeHosts(imports.slice(1))),
    ]);
  });

  await test("raw loader rejects duplicate structural host identities before initialization", async () => {
    const conflicting = structuredClone(info.manifest.hostImports);
    conflicting[1].name = conflicting[0].name;
    const malformed = replaceSection(bytes, SECTION.HOST_IMPORTS, encodeHosts(conflicting));
    const runtime = await factory.createRuntime();
    const e = runtime.exports;
    try {
      const ptr = runtime.allocBytes(malformed);
      try {
        assert.equal(e.vir_begin_ir_package_set(), 1);
        assert.equal(e.vir_append_ir_package(ptr, malformed.length), 0);
        assert.match(runtime.lastPackageError(), /duplicate JavaScript host import/);
        assert.equal(runtime.packageDeclCount(), 0);
      } finally {
        runtime.freeBytes(ptr);
        e.vir_abort_ir_package_set();
      }
      runtime.loadIrPackageSetBytes([bytes]);
      assert.equal(runtime.call("HostLimits.call127", "a", "b", "c", "d", "e"), "127:a/b/c/d/e");
    } finally { runtime.dispose(); }
  });

  {
    const tooMany = structuredClone(info.manifest);
    tooMany.hostImports.push({ ...tooMany.hostImports[127], slot: forms.length,
      name: "HostLimits.extra", nameKey: "s486f73744c696d697473/s6578747261/" });
    const tooWide = structuredClone(info.manifest);
    const entry = tooWide.hostImports.find(entry => entry.arity === 6 && entry.effect === "pure" && entry.erasedPrefixArgs === 0);
    entry.arity = 16;
    while (entry.args.length < 16) entry.args.push({ ...entry.args[0], name: `extra${entry.args.length}` });
    const nullary = structuredClone(info.manifest);
    nullary.hostImports[0].arity = 0;
    nullary.hostImports[0].effect = "pure";
    nullary.hostImports[0].erasedPrefixArgs = 0;
    nullary.hostImports[0].args = [];
    for (const [label, manifest, pattern] of [
      ["nullary native constant", nullary, /nullary JavaScript host import .* is unsupported/],
      ["host entry without IR", tooMany, /has no matching external IR declaration/],
      ["value arity 16", tooWide, /has value arity 16; limit is 15/],
    ]) await test(`loader rejects ${label} before finalization and permits retry`, async () => {
      const runtime = await factory.createRuntime();
      let finishes = 0;
      const original = runtime.exports;
      runtime.exports = { ...original, vir_finish_ir_package_set() {
        finishes++;
        return original.vir_finish_ir_package_set();
      } };
      try {
        assert.throws(() => runtime.loadIrPackageSetBytes([withHosts(bytes, manifest)]), pattern);
        assert.equal(finishes, 0);
        assert.equal(runtime.packageDeclCount(), 0);
        assert.equal(runtime.interfaceManifest, null);
        runtime.loadIrPackageSetBytes([bytes]);
        assert.equal(finishes, 1);
        assert.equal(runtime.call("HostLimits.call127", "a", "b", "c", "d", "e"), "127:a/b/c/d/e");
      } finally { runtime.dispose(); }
    });
  }

  for (const [label, mutate] of [
    ["erased prefix", entry => { entry.erasedPrefixArgs = 0xffffffff; }],
    ["missing world", entry => { entry.arity = 0; entry.erasedPrefixArgs = 0; entry.effect = "runtime"; }],
  ]) await test(`raw preparation rejects invalid ${label} counts`, async () => {
    const manifest = structuredClone(info.manifest);
    mutate(manifest.hostImports[0]);
    // Keep the original valid manifest: this probe exercises the raw binary
    // boundary independently of the JS schema/contract checks.
    const malformed = replaceSection(bytes, SECTION.HOST_IMPORTS, encodeHosts(manifest.hostImports));
    const runtime = await factory.createRuntime();
    const e = runtime.exports;
    const ptr = runtime.allocBytes(malformed);
    try {
      assert.equal(e.vir_begin_ir_package_set(), 1);
      assert.equal(e.vir_append_ir_package(ptr, malformed.length), 1);
      assert.equal(e.vir_prepare_ir_package_set(), 0);
      assert.match(runtime.lastPackageError(), /invalid erased-prefix\/world argument counts/);
      assert.equal(e.vir_finish_ir_package_set(), 0);
    } finally { runtime.freeBytes(ptr); runtime.dispose(); }
  });

  function generateResult(module) {
    return project.runVirIrpkg([join(directory, `${module}.irpkg`),
      join(directory, `${module}.report.md`), "--target-marked-module", module]);
  }
  async function generate(module) {
    const result = generateResult(module);
    assert.equal(result.status, 0, `${result.stderr}\n${result.stdout}`);
    return readFile(join(directory, `${module}.irpkg`));
  }
} finally {
  await rm(directory, { recursive: true, force: true });
}

function pad(id) { return String(id).padStart(3, "0"); }
function moduleSource(module, entries) {
  return ["module", "meta import Vir.Attributes", "public import Vir.Js", "public section",
    `namespace ${module}`, "open Lean.Vir", ...entries.flatMap((entry, id) => {
      const args = Array.from({ length: entry.args }, (_, i) => `a${i}`);
      const params = args.length ? `(${args.join(" ")} : Js ${entry.erased ? "α" : "String"})` : "";
      const prefix = entry.erased ? "{α : Type} (_proof : True)" : "";
      const result = `${entry.io ? "RuntimeM " : ""}(Js ${entry.erased ? "α" : "String"})`;
      return [`@[vir_js "test.limits.${id}"]`, `opaque host${pad(id)} ${prefix} ${entry.borrowed ? params.replace(": Js", ": @& Js") : params} : ${result}${entry.io ? "" : " := a0"}`,
        "@[vir_export]", `def call${pad(id)} ${params.replace("α", "String")} : ${result.replace("α", "String")} :=`,
        `  host${pad(id)} ${entry.erased ? "(α := String) True.intro" : ""} ${args.join(" ")}`];
    }), `end ${module}`, ""].join("\n");
}
function u32(value) {
  const bytes = new Uint8Array(4);
  new DataView(bytes.buffer).setUint32(0, value, true);
  return bytes;
}
function string(value) {
  const bytes = new TextEncoder().encode(value);
  return [...u32(bytes.length), ...bytes];
}
function name(value) {
  let bytes = [0];
  for (const part of value.split(".")) bytes = [1, ...bytes, ...string(part)];
  return bytes;
}
function encodeHosts(entries) {
  return Uint8Array.from([...u32(entries.length), ...entries.flatMap(entry => [
    ...name(entry.name), ...string(entry.target),
    ...u32(entry.arity), ...u32(entry.erasedPrefixArgs), entry.effect === "pure" ? 0 : 1,
  ])]);
}
function replaceSection(input, kind, contents) {
  const sections = readIrPackageInfo(input).package.sections;
  const bytes = Uint8Array.from([...input, ...contents]);
  const view = new DataView(bytes.buffer);
  const declarationCountOffset = 4 + view.getUint32(0, true) + 4;
  const entry = declarationCountOffset + 8 + 12 * sections.findIndex(s => s.kind === kind);
  view.setUint32(entry + 4, input.length, true);
  view.setUint32(entry + 8, contents.length, true);
  return bytes;
}
function withHosts(bytes, manifest) {
  return replaceIrPackageManifest(replaceSection(bytes, SECTION.HOST_IMPORTS,
    encodeHosts(manifest.hostImports)), manifest);
}
