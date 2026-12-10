/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { mock } from "node:test";
import { pathToFileURL } from "node:url";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { assert, generateIrPackage, join, readFile, writeRuntimeFixture } from "./shared.mjs";

export async function buildMonoClockPackage() {
  const directory = await mkdtemp(join(tmpdir(), "vir-mono-clock-"));
  try {
    const source = join(directory, "MonoClock.lean");
    const packagePath = join(directory, "mono-clock.irpkg");
    await writeRuntimeFixture(source, "MonoClock.lean");
    await generateIrPackage("MonoClock", source, packagePath, "marked");
    return await readFile(packagePath);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

export const wasmProfiles = ["vir-upstream.wasm", "vir-upstream.dev.wasm"];

// Also evaluated in Chromium by the CDP browser smoke.
export function checkMonoClock(runtime) {
  const start = runtime.call("MonoClock.nanos", null);
  const millis = runtime.call("MonoClock.millis", null);
  const next = runtime.call("MonoClock.nanos", null);
  if ([start, millis, next].some(value => typeof value !== "bigint" || value < 0n)) {
    throw new Error("expected nonnegative Nat results for the monotonic clock");
  }
  if (next < start || millis < start / 1_000_000n || millis > next / 1_000_000n) {
    throw new Error(`inconsistent clock reads: ${start} ns, ${millis} ms, ${next} ns`);
  }

  const deadline = performance.now() + 20;
  while (performance.now() < deadline) { /* wait for the real clock to advance */ }
  const end = runtime.call("MonoClock.nanos", null);
  if (end <= next) throw new Error(`clock did not advance: ${next} to ${end} ns`);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const irPackageSet = [await buildMonoClockPackage()];
  for (const profile of wasmProfiles) {
    const wasmBytes = await readFile(new URL(`../../web/public/${profile}`, import.meta.url));
    const runtime = await createVirRuntime({ wasmBytes, irPackageSet });
    try {
      checkMonoClock(runtime);
      const now = mock.method(globalThis.performance, "now", () => 10_000_000_000.000002);
      try {
        const expected = 10_000_000_000_000_001n;
        assert.equal(runtime.call("MonoClock.nanos", null), expected, profile);
        assert.equal(runtime.call("MonoClock.millis", null), expected / 1_000_000n, profile);
        now.mock.mockImplementation(() => 1.5);
        assert.equal(runtime.call("MonoClock.nanos", null), expected, profile);

        const fresh = await createVirRuntime({ wasmBytes, irPackageSet });
        try {
          assert.equal(fresh.call("MonoClock.nanos", null), 1_500_000n, profile);
        } finally {
          fresh.dispose();
        }
      } finally {
        now.mock.restore();
      }
    } finally {
      runtime.dispose();
    }
    console.log(`Node monotonic clock smoke passed on ${profile}`);
  }
}
