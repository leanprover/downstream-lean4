/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { interfaceSignatureKey } from "../../web/src/runtime/interface-manifest.js";
import { snapshotExpectedExports, resolveProgramExports } from "../../web/src/resources/program-exports.js";
import { readIrPackageInfo } from "../../web/src/runtime/ir-package.js";
import {
  arrayBoundary,
  immediateConstructor,
  nativeField,
  objectBoundary,
  objectConstructor,
  primitiveBoundary,
  unitBoundary,
} from "../support/interface-fixtures.mjs";

// Independent producer and cold native-precompiled consumer: a developer's
// dependency cache could conceal accidental umbrella imports. Stage under
// ignored build/ (never /tmp) and remove on success unless VIR_KEEP_EVIDENCE=1.
const root = fileURLToPath(new URL("../../", import.meta.url));
const keepEvidence = process.env.VIR_KEEP_EVIDENCE === "1";
const evidenceBase = join(root, "build");
mkdirSync(evidenceBase, { recursive: true });
const evidence = mkdtempSync(join(evidenceBase, "native-client-"));
let passed = false;
try {
const producer = join(evidence, "producer");
const client = join(evidence, "client");
mkdirSync(producer);
for (const path of ["Vir", "Vir.lean", "tools", "lakefile.lean", "lake-manifest.json",
    "lean-toolchain", "vir-resources",
    "wasm/upstream_shim/abi/resource_null_host.c"]) {
  cpSync(join(root, path), join(producer, path), { recursive: true });
}
mkdirSync(client);
for (const path of ["lakefile.lean", "NativeClient.lean", "GeneratorClient.lean", "Main.lean"]) {
  cpSync(join(root, "fixtures/native-client", path), join(client, path));
}
cpSync(join(root, "lean-toolchain"), join(client, "lean-toolchain"));
const lakefile = join(client, "lakefile.lean");
writeFileSync(lakefile, readFileSync(lakefile, "utf8").replace('"../.."', '"../producer"') +
  "\nlean_lib InterfaceReduction\nlean_lib InterfaceReductionClient\n" +
  "lean_lib JsonSafeProtocol\nlean_lib JsonSafeAdapterClient\nlean_lib JsonSafeNative\n");
// VIR's interface fixtures must not claim a client's own module names.
mkdirSync(join(client, "InterfaceReduction"));
writeFileSync(join(client, "InterfaceReduction.lean"), "module\npublic def clientRoot : Nat := 40\n");
writeFileSync(join(client, "InterfaceReduction/Basic.lean"),
  "module\npublic def clientNested : Nat := 2\n");
writeFileSync(join(client, "InterfaceReductionClient.lean"),
  "module\nimport InterfaceReduction\nimport InterfaceReduction.Basic\n" +
  "public def clientSum : Nat := clientRoot + clientNested\n");
console.log(`native client evidence: ${evidence}`);

function run(args, name, expectedStatus = 0) {
  const result = spawnSync(args[0], args.slice(1), {
    cwd: client, encoding: "utf8", timeout: 300000, maxBuffer: 8 * 1024 * 1024,
  });
  const output = (result.stdout ?? "") + (result.stderr ?? "");
  writeFileSync(join(evidence, name + ".log"), output);
  assert.ifError(result.error);
  assert.equal(result.status, expectedStatus, `${name} failed; evidence: ${evidence}\n${output.slice(-6000)}`);
  return result.stdout;
}
run(["lake", "--no-cache", "build"], "cold-build");
run(["lake", "--no-cache", "build", "InterfaceReductionClient"], "downstream-interface-reduction");
// Derive in a protocol module and in an importing module, then use those
// instances from an ordinary Lean file that also derives its own writers.
writeFileSync(join(client, "JsonSafeProtocol.lean"), `
module
public import Vir.Package.JsonSafe
meta import Vir.Compiler.Interface.JsonSafeDeriving
meta import Vir.Compiler.Interface.LibraryAdapters
public section
structure Reply where
  counts : Array Nat
  deriving Vir.ToJsonSafe

structure Secret where
  private mk ::
  private value : Nat

def Secret.amount (s : Secret) := s.value

structure AdaptedCount where
  count : Nat

private def decodeCount (wire : Array Nat) : Except String AdaptedCount :=
  match wire.toList with
  | [count] => .ok ⟨count⟩
  | _ => .error "expected exactly one count"

private def encodeCount (value : AdaptedCount) : Array Nat := #[value.count]

def decodeCountPublic : Array Nat → Except String AdaptedCount := decodeCount
def encodeCountPublic : AdaptedCount → Array Nat := encodeCount

/--
error: persistent library adapter helper \`decodeCount\` must be public and visible to importing modules; register a public definition or wrapper
-/
#guard_msgs in
run_meta do
  Vir.Interface.registerClosedLibraryAdapter (Lean.mkConst \`\`AdaptedCount)
    (Lean.mkApp (Lean.mkConst \`\`Array [.zero]) (Lean.mkConst \`\`Nat))
    \`\`decodeCount \`\`encodeCountPublic

/--
error: persistent library adapter helper \`encodeCount\` must be public and visible to importing modules; register a public definition or wrapper
-/
#guard_msgs in
run_meta do
  Vir.Interface.registerClosedLibraryAdapter (Lean.mkConst \`\`AdaptedCount)
    (Lean.mkApp (Lean.mkConst \`\`Array [.zero]) (Lean.mkConst \`\`Nat))
    \`\`decodeCountPublic \`\`encodeCount

run_meta do
  Vir.Interface.registerClosedLibraryAdapter (Lean.mkConst \`\`AdaptedCount)
    (Lean.mkApp (Lean.mkConst \`\`Array [.zero]) (Lean.mkConst \`\`Nat))
    \`\`decodeCountPublic \`\`encodeCountPublic
`);
writeFileSync(join(client, "JsonSafeAdapterClient.lean"), `
module
public import JsonSafeProtocol
public import Vir.Package.JsonSafeReader
meta import Vir.Compiler.Interface.JsonSafeReader
meta import Vir.Compiler.Interface.JsonSafeDeriving
public section
structure AdapterReply where
  payload : AdaptedCount

deriving instance Vir.ToJsonSafe for AdapterReply

run_elab Vir.Interface.JsonSafeReader.generate \`readAdapterReply (Lean.mkConst \`\`AdapterReply)
run_elab Vir.Interface.JsonSafeReader.generate \`readSecret (Lean.mkConst \`\`Secret)
`);
writeFileSync(join(client, "JsonSafeNative.lean"), `
import JsonSafeAdapterClient
import Vir.Compiler.Interface.JsonSafeDeriving

inductive State where | ready | pending
deriving instance Vir.ToJsonSafe for State

structure LocalReply where
  state : State
  deriving Vir.ToJsonSafe

def main : IO Unit := do
  let reply : Reply := ⟨#[0, 9007199254740993]⟩
  unless Vir.toJsonSafe reply == Lean.Json.mkObj [("counts", .arr #[.str "0", .str "9007199254740993"])] do
    throw (IO.userError "imported writer instance failed")
  unless Vir.toJsonSafe State.pending == .str "pending" do
    throw (IO.userError "non-module standalone writer instance failed")
  unless Vir.toJsonSafe (LocalReply.mk .ready) == Lean.Json.mkObj [("state", .str "ready")] do
    throw (IO.userError "non-module inline writer instance failed")
  let adapted : AdapterReply := ⟨⟨37⟩⟩
  let wire := Lean.Json.mkObj [("payload", .arr #[.str "37"])]
  unless Vir.toJsonSafe adapted == wire do
    throw (IO.userError "downstream writer did not use the imported adapter")
  let decoded ← IO.ofExcept (readAdapterReply wire)
  unless decoded.payload.count == 37 do throw (IO.userError "reader ignored imported adapter")
  let .error "$.payload: expected exactly one count" := readAdapterReply (Lean.Json.mkObj [("payload", .arr #[])])
    | throw (IO.userError "reader lost adapter failure or path")
  let secret ← IO.ofExcept (readSecret (Lean.Json.mkObj [("value", .str "19")]))
  unless secret.amount == 19 do throw (IO.userError "imported private constructor")
`);
run(["lake", "--no-cache", "build", "JsonSafeNative"], "json-safe-native-precompile");
run(["lake", "env", "lean", "--run", "JsonSafeNative.lean"], "json-safe-native-run");
assert.throws(() => readFileSync(join(producer, ".lake/build/lib/lean/Vir/Js/Types.olean")),
  { code: "ENOENT" }, "the pure deriving path must not build the browser types");
// The compiler API exposes interface methods, not package JSON helpers.
const visibility = join(client, "CodecVisibility.lean");
writeFileSync(visibility, "module\npublic meta import Vir.Compiler.Interface.Encode\n" +
  "#check Vir.GeneratePackage.jsonString\n");
assert.match(run(["lake", "env", "lean", visibility], "codec-private-json", 1),
  /error\(lean.unknownIdentifier\): Unknown identifier.*Vir\.GeneratePackage\.jsonString/);
writeFileSync(visibility, "module\npublic meta import Vir.Compiler.Interface.Encode\n" +
  "public meta import Vir.Package.Json\n#check Vir.GeneratePackage.jsonString\n");
run(["lake", "env", "lean", visibility], "codec-explicit-json");
// Check the public surface independently: expected failures must not mask it.
const classifierVisibility = join(client, "ClassifierVisibility.lean");
const classifierImport = "module\npublic meta import Vir.Compiler.Interface.Classify.Signature\n";
writeFileSync(classifierVisibility, classifierImport +
  "#check Vir.Interface.interfaceType\n#check Vir.Interface.analyzeExportInterface\n" +
  "#check Vir.Interface.classifyExportSignature\n#check Vir.Interface.classifyHostImportSignature\n");
run(["lake", "env", "lean", classifierVisibility], "classifier-public-api");
const privateTraversalHelpers = ["RecursiveSeen", "recursiveVisit", "functionType", "inductiveType",
  "structureType", "classifyType"];
const nonReexportedReductionHelpers = ["reduceTypeAliases", "effectResult?"];
const hiddenFromSignature = [...privateTraversalHelpers, ...nonReexportedReductionHelpers];
writeFileSync(classifierVisibility, classifierImport + hiddenFromSignature.map(
  (name) => `#check Vir.Interface.${name}\n`).join(""));
const classifierVisibilityOutput = run(["lake", "env", "lean", classifierVisibility], "classifier-hidden-helpers", 1);
for (const name of hiddenFromSignature) {
  assert.ok(classifierVisibilityOutput.includes(`Unknown identifier \`Vir.Interface.${name}\``),
    `classifier helper ${name} must not be exposed by Signature`);
}
// Reduction is a low-level module, not private declarations in Core.
writeFileSync(classifierVisibility, "module\npublic meta import Vir.Compiler.Interface.Classify.Reduce\n" +
  nonReexportedReductionHelpers.map((name) => `#check Vir.Interface.${name}\n`).join(""));
run(["lake", "env", "lean", classifierVisibility], "classifier-direct-reduction-import");
const modules = ["Vir", ...readdirSync(join(producer, "Vir"), { recursive: true })
  .filter((path) => path.endsWith(".lean"))
  .map((path) => "Vir." + path.slice(0, -5).replaceAll("/", ".").replaceAll("\\", "."))];
run(["lake", "run", "checkOwners", ...modules], "module-owners");
const output = run([join(client, ".lake/build/bin/native_client")], "native-output");
const lines = output.trim().split("\n");
assert.equal(lines.length, 9);
const [greeting, numeric, descriptorText, greetingSignature, numericSignature,
  nullarySignature, multipleSignature, effectfulSignature, nestedSignature] = lines;
assert.equal(greeting, "Hello, native 🌍");
assert.equal(numeric, "18014398509481986");
const descriptor = JSON.parse(descriptorText);
assert.equal(descriptor.logicalId, "native-client/encoder");
assert.equal(descriptor.schemaVersion, 2);
assert.ok(!Object.hasOwn(descriptor, "exports"));
assert.deepEqual(descriptor.compatibility,
  JSON.parse(readFileSync(join(producer, "vir-resources/compatibility.json"))));
const expectedExports = {
  "NativeClient.greet": JSON.parse(greetingSignature),
  "NativeClient.double": JSON.parse(numericSignature),
  "NativeClient.nullary": JSON.parse(nullarySignature),
  "NativeClient.multiple": JSON.parse(multipleSignature),
  "NativeClient.effectful": JSON.parse(effectfulSignature),
  "NativeClient.nested": JSON.parse(nestedSignature),
};
const signatures = snapshotExpectedExports(expectedExports);
for (const [declaration, expectedType] of [
  ["NativeClient.greet", primitiveBoundary("string", "string")],
  ["NativeClient.double", primitiveBoundary("nat", "bigint")],
]) {
  assert.deepEqual(expectedExports[declaration].args, [expectedType],
    "caller arguments contain types only, without parameter display names");
  assert.equal(signatures.get(declaration),
    interfaceSignatureKey({ args: [expectedType], result: expectedType, effect: "pure" }));
}

const nat = primitiveBoundary("nat", "bigint");
const string = primitiveBoundary("string", "string");
const unit = unitBoundary();
const option = objectBoundary("Option", [
  immediateConstructor("Option.none"),
  objectConstructor("Option.some", {
    objectFieldCount: 1, usizeFieldCount: 0, scalarByteSize: 0,
  }, [nativeField("val", nat.native, { tag: "object", index: 0 })]),
], { tag: "variant", cases: [
  { kind: "none", payload: "none" },
  { kind: "some", payload: "value", value: nat.value },
] });
const nested = arrayBoundary(option.native, option.value);
for (const [declaration, args, result, effect] of [
  ["NativeClient.nullary", [], unit, "pure"],
  ["NativeClient.multiple", [string, nat], nat, "pure"],
  ["NativeClient.effectful", [], unit, "runtime"],
  ["NativeClient.nested", [nested], nested, "pure"],
]) {
  assert.deepEqual(expectedExports[declaration], { args, result, effect });
}

// Use Lake's returned executable, not a reconstructed dependency build path.
run(["lake", "--no-cache", "build", "GeneratorClient"], "generator-meta-client");
const generatorSetup = JSON.parse(readFileSync(
  join(client, ".lake/build/ir/GeneratorClient.setup.json"), "utf8"));
assert.ok(generatorSetup.dynlibs.every((path) => !/VirResource(Core|Embed|Runtime)/.test(path)),
  "native generation must not load resource preparation or carriers");
const generator = run(["lake", "query", "@lean_vir/vir_irpkg"], "generator-build").trim();
run(["lake", "env", generator, join(evidence, "client.irpkg"), join(evidence, "report.md"),
  "--target-marked-module", "NativeClient"], "generator-run");
assert.ok(readFileSync(join(evidence, "client.irpkg")).length > 0);
const report = readFileSync(join(evidence, "report.md"), "utf8");
assert.ok(report.includes("NativeClient.greet") && report.includes("NativeClient.double"));
// Expectations were computed from declarations before this manifest existed.
// Check admission against the real generated root, including negative ABI cases.
const manifest = readIrPackageInfo(readFileSync(join(evidence, "client.irpkg"))).manifest;
assert.equal(manifest.metadata.leanToolchain, readFileSync(join(client, "lean-toolchain"), "utf8").trim());
assert.equal(manifest.metadata.leanGithash, run(["lean", "--githash"], "compiler-revision").trim());
assert.equal(resolveProgramExports(manifest.exports, signatures).size, 6);
for (const [declaration, changed] of [
  ["NativeClient.multiple", { ...expectedExports["NativeClient.multiple"], args: [nat, string] }],
  ["NativeClient.effectful", { ...expectedExports["NativeClient.effectful"], effect: "pure" }],
  ["NativeClient.nested", { ...expectedExports["NativeClient.nested"], result: nat }],
]) {
  assert.throws(() => resolveProgramExports(manifest.exports,
    snapshotExpectedExports({ [declaration]: changed })), /does not match expected callable signature/);
}
console.log("PASS cold native-precompiled client: markers, classifier, resource imports, native calls and generator");
passed = true;
} finally {
  if (passed && !keepEvidence) {
    rmSync(evidence, { recursive: true, force: true });
  }
}
