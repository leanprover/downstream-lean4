import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { throughputMiBps } from "../lib/stats.mjs";
import { LEAN_ZIP_TIMING_PHASES, openLeanZipBackend } from "./backends/index.mjs";
import {
  makeBenchmarkInput,
  sha256Bytes,
  verifyIndependentInflate,
} from "./vectors.mjs";

const sliceDir = dirname(fileURLToPath(import.meta.url));

export function parseLeanZipCaseSpec(spec) {
  const match = spec.match(/^(repeated|random|structured)-(\d+)([bBkKmM]?)@L(\d+)$/);
  if (!match) {
    throw new Error(
      `invalid --case "${spec}"; expected "<repeated|random|structured>-<N[B|k|m]>@L<1..10>" (e.g. structured-16k@L6 or structured-256B@L1)`,
    );
  }
  const kind = match[1];
  const base = Number(match[2]);
  const unit = match[3].toLowerCase();
  const mult = unit === "k" ? 1024 : unit === "m" ? 1024 * 1024 : 1;
  const bytes = base * mult;
  const level = Number(match[4]);
  if (level < 1 || level > 10) throw new Error(`invalid level ${level} in "${spec}"`);
  return { id: spec, kind, bytes, size: bytes, level };
}

export function createLeanZipDriver() {
  return {
    id: "lean-zip",
    sizeUnit: "bytes",
    scaleUnitForKind: () => "bytes",
    singleBackendVerificationLabel: "inflate-only",
    profileOutputFilename: "verified-output.raw",
    throughputHeader: "MiB/s",
    paramHeader: "Level",
    formatParam: (p) => `L${p}`,
    defaultCase: "structured-16k@L6",
    defaultKind: "structured",
    defaultStudy: "suite",
    validKinds: ["repeated", "random", "structured"],
    supportedTimingPhases: [...LEAN_ZIP_TIMING_PHASES],
    defaultSizes: [1024, 4096, 16384, 65536],
    defaultParams: [6],
    getParams: (opts) => opts.levels,
    paramFlagName: "--levels",
    async openBackend(spec, opts, extra = {}) {
      const raw = await openLeanZipBackend(spec, opts, {
        ...extra,
        timingPhase: opts.timingPhase ?? "total",
      });
      return {
        ...raw,
        runOnceCase: (c, o) => raw.runOnce(c.inputBytes, c.level, o),
        runSteadyCase: (c, o) => raw.runSteady(c.inputBytes, c.level, o),
        prepareNativeProfileCase: (c, o) =>
          raw.prepareNativeProfileCommand(c.inputBytes, c.level, o),
      };
    },
    makeCaseFromSpec(spec) {
      const c = parseLeanZipCaseSpec(spec);
      const inputBytes = makeBenchmarkInput(c.kind, c.bytes);
      return {
        ...c,
        param: c.level,
        inputBytes,
        inputSha256: sha256Bytes(inputBytes),
      };
    },
    async buildParityCases(studyName) {
      const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
      const study = slice.studies[studyName];
      assert.ok(Array.isArray(study) && study.length > 0, `unknown lean-zip study: ${studyName}`);
      const cases = [];
      for (const s of study) {
        const inputBytes = makeBenchmarkInput(s.kind, s.bytes);
        const inputSha256 = sha256Bytes(inputBytes);
        for (const level of s.levels) {
          cases.push({
            id: `${s.id}@L${level}`,
            kind: s.kind,
            bytes: s.bytes,
            size: s.bytes,
            level,
            param: level,
            inputBytes,
            inputSha256,
          });
        }
      }
      return cases;
    },
    buildSweepCases(opts) {
      const cases = [];
      const seenCaseIds = new Set();
      for (const bytes of opts.sizes) {
        const inputBytes = makeBenchmarkInput(opts.kind, bytes);
        const inputSha256 = sha256Bytes(inputBytes);
        const labelBytes = bytes >= 1024 && bytes % 1024 === 0 ? `${bytes / 1024}k` : `${bytes}B`;
        for (const level of opts.levels) {
          const id = `${opts.kind}-${labelBytes}@L${level}`;
          if (seenCaseIds.has(id)) throw new Error(`sweep: duplicate case ID "${id}"`);
          seenCaseIds.add(id);
          cases.push({
            id,
            kind: opts.kind,
            bytes,
            size: bytes,
            level,
            param: level,
            inputBytes,
            inputSha256,
          });
        }
      }
      return cases;
    },
    verifyResult(res, c, context) {
      verifyIndependentInflate(res.bytes, c.inputBytes, context);
      return { semanticOracleChecked: true, structureChecked: true };
    },
    throughput(c, medianMs) {
      return throughputMiBps(c.bytes, medianMs);
    },
    timingBoundaryNote(crossBackend, timingPhase = "total") {
      const phaseNote =
        timingPhase === "execute"
          ? "Timing boundary note (`--timing-phase execute`): `native` (`IO.monoNanosNow`), `vir-*` (`VirRuntime.callTimed` `vir_call_resolved_objects`), and `fir-native` (`timings.executeMs`) time pure `deflateRaw` compute excluding JS<->Wasm `ByteArray` copy; `emscripten` (`fir_lean_zip_c_compress`) excludes JS `HEAPU8` copy/release but is a bridge-inclusive Wasm call that still includes C-bridge `ByteArray` allocation and `memcpy` around `deflateRaw`."
          : "Timing boundary note (`--timing-phase total`): `native` times pure `deflateRaw` in-process (`IO.monoNanosNow`), while Wasm backends (`emscripten`, `fir-native`, `vir-*`) include JS<->Wasm input/output `ByteArray` copy + call overhead. Use `--timing-phase execute` to isolate compute.";
      const oracleNote = crossBackend
        ? "All outputs passed cross-backend byte-exact parity and independent `zlib.inflateRawSync`."
        : "Single-implementation sweep; outputs passed independent `zlib.inflateRawSync` only (cross-backend byte-exact parity requires >= 2 distinct implementations).";
      return `${phaseNote} ${oracleNote}`;
    },
    correctnessLabel(c) {
      return `hillclimb compare --slice lean-zip --case ${c.id} (byte-exact + zlib.inflateRawSync)`;
    },
    caseInfoSummary(c, expectedSha256) {
      return {
        id: c.id,
        kind: c.kind,
        bytes: c.bytes,
        size: c.size,
        level: c.level,
        inputSha256: c.inputSha256,
        ...(expectedSha256 ? { expectedOutputSha256: expectedSha256 } : {}),
      };
    },
  };
}
