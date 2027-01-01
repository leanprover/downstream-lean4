import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { WASI } from "node:wasi";

const wasm = await readFile(process.argv[2]);
const abi = await readFile(process.argv[3], "utf8");

async function run(args = [], { captureStderr = false } = {}) {
  const wasi = new WASI({
    version: "preview1",
    returnOnExit: true,
    args: ["constructor-providers.wasm", ...args],
  });
  let memory = null;
  const stderrChunks = [];
  const decoder = new TextDecoder();
  const { instance } = await WebAssembly.instantiate(wasm, {
    wasi_snapshot_preview1: {
      ...wasi.wasiImport,
      clock_time_get() { throw new Error("constructor initialization must not require a clock"); },
      fd_write(fd, iovs, iovsLen, nwritten) {
        if (captureStderr && fd === 2 && memory) {
          const view = new DataView(memory.buffer);
          let total = 0;
          for (let i = 0; i < iovsLen; i++) {
            const ptr = view.getUint32(iovs + i * 8, true);
            const len = view.getUint32(iovs + i * 8 + 4, true);
            stderrChunks.push(decoder.decode(new Uint8Array(memory.buffer, ptr, len)));
            total += len;
          }
          view.setUint32(nwritten, total, true);
          return 0;
        }
        return wasi.wasiImport.fd_write(fd, iovs, iovsLen, nwritten);
      },
    },
  });
  memory = instance.exports.memory;
  const exitCode = wasi.start(instance);
  return { exitCode, stderr: stderrChunks.join("") };
}

const { exitCode: status } = await run();
if (status !== 0) throw new Error(`constructor checks failed with exit ${status}`);

await assert.rejects(
  () => run(["--same-cell-recursion"]),
  WebAssembly.RuntimeError,
  "same-cell initialization must trap before re-entering the initializer",
);

const reads = ["get", "take", "swap"];
if (abi.includes("#define VIR_RUNTIME_INLINE_ST_REF 1")) reads.push("get-field");
for (const op of reads) {
  for (const flags of [[], ["--persistent"]]) {
    const args = [`--taken-ref-${op}`, ...flags];
    const { exitCode, stderr } = await run(args, { captureStderr: true });
    assert.notEqual(exitCode, 0, `${args.join(" ")} must panic on an empty ST.Ref`);
    assert.match(stderr, /null reference read/, args.join(" "));
  }
}
