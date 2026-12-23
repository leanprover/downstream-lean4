/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import test, { mock } from "node:test";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const dir = await mkdtemp(join(tmpdir(), "vir-trap-diagnostics-"));
try {
  const project = await createRuntimeModuleProject(join(dir, "modules"), {
    TrapDiagnostics: `module
meta import Vir.Attributes
public section
namespace TrapDiagnostics
def go : Nat → Nat
  | 0 => 0
  | n + 1 => go n + 1
@[vir_export] def depth (n : Nat) : Nat := go n
-- Its IR body is unreachable code, which the interpreter rejects.
@[vir_export] unsafe def unreachableBody (n : Nat) : Nat := (unsafeCast n : Empty).elim
@[vir_export] unsafe def readTakenRef : IO Nat := do
  let ref ← IO.mkRef (1 : Nat)
  let _ ← ref.take
  ref.get
@[vir_export] unsafe def retakeTakenRef : IO Nat := do
  let ref ← IO.mkRef (1 : Nat)
  let _ ← ref.take
  ref.take
@[vir_export] def panicking (n : Nat) : Nat := if n == 0 then panic! "zero" else n
@[vir_export] def element (n : Nat) : Nat := #[1, 2, 3][n]!
@[vir_export] def throwKind (kind : Nat) : IO Nat := throw <| match kind with
  | 0 => .noFileOrDirectory "a.txt" 2 "missing"
  | 1 => .permissionDenied (some "a.txt") 13 "denied"
  | 2 => .invalidArgument none 22 "bad"
  | 3 => .unsupportedOperation 95 "none"
  | 4 => .otherError 4294967295 "other"
  | 5 => .unexpectedEof
  | _ => .userError "user"
@[vir_export] def errorText : String :=
  toString (IO.Error.noFileOrDirectory "a.txt" 2 "missing")
end TrapDiagnostics`,
  });
  const built = project.build();
  assert.equal(built.status, 0, `${built.stderr}\n${built.stdout}`);
  const path = join(dir, "trap-diagnostics.irpkg");
  const generated = project.runVirIrpkg([
    path, join(dir, "trap-diagnostics.report.md"), "--target-marked-module", "TrapDiagnostics",
  ]);
  assert.equal(generated.status, 0, `${generated.stderr}\n${generated.stdout}`);
  const bytes = await readFile(path);
  const wasmBytes = await readFile(process.argv[2] ?? new URL("../../web/public/vir-upstream.wasm", import.meta.url));
  const factory = createVirRuntimeFactory({ wasmBytes });
  const fresh = () => factory.createRuntime({ irPackageSet: [bytes] });

  const assertLeanFailure = (runtime, call, pattern) => {
    assert.throws(call, error => error === runtime.failure &&
      error.message.startsWith("Lean runtime error: ") && pattern.test(error.message) &&
      error.cause instanceof WebAssembly.RuntimeError, "the trap reports the Lean exception");
    assert.throws(call, /fresh runtime/);
  };

  await test("deep recursion reports exhausted stack space instead of an anonymous trap", async () => {
    const runtime = await fresh();
    try {
      assert.equal(runtime.call("TrapDiagnostics.depth", 100n), 100n);
      assertLeanFailure(runtime, () => runtime.call("TrapDiagnostics.depth", 1000000n),
        /deep recursion was detected at 'interpreter': the \d+ KiB Wasm stack is nearly exhausted/);
    } finally { runtime.dispose(); }
  });

  await test("an upstream interpreter exception reports its text", async () => {
    const runtime = await fresh();
    try {
      assertLeanFailure(runtime, () => runtime.call("TrapDiagnostics.unreachableBody", 1n),
        /^Lean runtime error: unreachable code$/);
    } finally { runtime.dispose(); }
  });

  for (const fn of ["TrapDiagnostics.readTakenRef", "TrapDiagnostics.retakeTakenRef"]) {
    await test(`${fn} panics instead of reading a null ST.Ref`, async () => {
      const runtime = await fresh();
      try {
        assert.throws(() => runtime.call(fn), error => error === runtime.failure &&
          error.message === "Lean runtime error: null reference read" &&
          error.cause.message === "WASI proc_exit(1)");
        assert.throws(() => runtime.call(fn), /fresh runtime/);
      } finally { runtime.dispose(); }
    });
  }

  await test("a Lean panic is reported and execution continues with the default value", async () => {
    const runtime = await fresh();
    const printed = mock.method(console, "error", () => {});
    try {
      assert.equal(runtime.call("TrapDiagnostics.panicking", 0), 0n);
      assert.equal(runtime.call("TrapDiagnostics.element", 9), 0n);
      assert.equal(runtime.call("TrapDiagnostics.element", 1), 2n);
      assert.equal(runtime.failure, null);
      const lines = printed.mock.calls.map((call) => call.arguments[0]);
      assert.equal(lines.length, 2);
      assert.match(lines[0], /PANIC at TrapDiagnostics\.panicking .*: zero$/);
      assert.match(lines[1], /index out of bounds/);
    } finally {
      printed.mock.restore();
      runtime.dispose();
    }
  });

  await test("every IO.Error reports its text and leaves the runtime usable", async () => {
    const runtime = await fresh();
    try {
      for (const [kind, message] of [
        "no such file or directory (error code: 2)\n  file: a.txt",
        "denied (error code: 13)\n  file: a.txt",
        "invalid argument (error code: 22, bad)",
        "unsupported operation (error code: 95, none)",
        "other (error code: 4294967295)",
        "end of file",
        "user",
      ].entries()) {
        assert.throws(() => runtime.call("TrapDiagnostics.throwKind", kind),
          { message: `IO action failed: ${message}` });
        assert.equal(runtime.failure, null);
      }
      // Native formatting agrees with Lean code interpreted from the package.
      assert.equal(runtime.call("TrapDiagnostics.errorText"),
        "no such file or directory (error code: 2)\n  file: a.txt");
    } finally { runtime.dispose(); }
  });

  await test("a fresh instance is unaffected by a retired one", async () => {
    const runtime = await fresh();
    try {
      assert.equal(runtime.call("TrapDiagnostics.depth", 10n), 10n);
    } finally { runtime.dispose(); }
  });
} finally {
  await rm(dir, { recursive: true, force: true });
}
