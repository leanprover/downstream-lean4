import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { sha256 } from "../lib/backend-common.mjs";
import { round } from "../lib/stats.mjs";
import { openPrettyMBackend, PRETTY_M_TIMING_PHASES } from "./backends/index.mjs";
import {
  canonicalTraceBytes,
  countFormatNodes,
  makePrettyMBenchmarkRequest,
  parsePrettyMCaseSpec,
  verifyPrettyMTraceStructure,
} from "./vectors.mjs";

const sliceDir = dirname(fileURLToPath(import.meta.url));

export function createPrettyMDriver() {
  return {
    id: "prettyM",
    sizeUnit: "nodes",
    scaleUnitForKind: (kind) => (kind === "deep" ? "depth" : "leaves"),
    singleBackendVerificationLabel: "structure-only-unvalidated",
    profileOutputFilename: "verified-output.json",
    throughputHeader: "Nodes/s",
    paramHeader: "Width",
    formatParam: (p) => `W${p}`,
    defaultCase: "nested-256@W80",
    defaultKind: "nested",
    defaultStudy: "quick",
    validKinds: ["nested", "fill", "deep"],
    supportedTimingPhases: [...PRETTY_M_TIMING_PHASES],
    defaultSizes: [32, 128, 512, 2048],
    defaultSizesForKind: (kind) => (kind === "deep" ? [16, 32, 64, 128] : [32, 128, 512, 2048]),
    defaultParams: [80],
    getParams: (opts) => opts.widths,
    paramFlagName: "--widths",
    async openBackend(spec, opts, extra = {}) {
      const raw = await openPrettyMBackend(spec, opts, {
        ...extra,
        timingPhase: opts.timingPhase ?? "total",
      });
      return {
        ...raw,
        prepareProfileCase: (c) =>
          typeof raw.prepareRequest === "function" ? raw.prepareRequest(c.request) : null,
        runOnceCase: (c, o) => raw.runOnce(c.request, o),
        runSteadyCase: (c, o) => raw.runSteady(c.request, o),
        prepareNativeProfileCase: (c, o) =>
          raw.prepareNativeProfileCommand(c.request, o),
      };
    },
    makeCaseFromSpec(spec) {
      const c = parsePrettyMCaseSpec(spec);
      const requestJsonBytes = Buffer.from(JSON.stringify(c.request), "utf8");
      const inputSha256 = sha256(requestJsonBytes);
      const nodeCount = countFormatNodes(c.request.format);
      return {
        ...c,
        param: c.width,
        bytes: requestJsonBytes.byteLength,
        requestBytes: requestJsonBytes.byteLength,
        nodeCount,
        inputSha256,
      };
    },
    async buildParityCases(studyName) {
      const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
      const entries = slice.studies[studyName];
      assert.ok(
        Array.isArray(entries) && entries.length > 0,
        `unknown prettyM study: ${studyName} (expected one of ${Object.keys(slice.studies).join("|")})`,
      );
      return entries.map((spec) => this.makeCaseFromSpec(spec));
    },
    buildSweepCases(opts) {
      const cases = [];
      const seenCaseIds = new Set();
      for (const scale of opts.sizes) {
        for (const width of opts.widths) {
          const id = `${opts.kind}-${scale}@W${width}`;
          if (seenCaseIds.has(id)) throw new Error(`sweep: duplicate case ID "${id}"`);
          seenCaseIds.add(id);
          const request = makePrettyMBenchmarkRequest(opts.kind, scale, width);
          const nodeCount = countFormatNodes(request.format);
          const requestJsonBytes = Buffer.from(JSON.stringify(request), "utf8");
          cases.push({
            id,
            kind: opts.kind,
            size: scale,
            bytes: requestJsonBytes.byteLength,
            requestBytes: requestJsonBytes.byteLength,
            nodeCount,
            width,
            param: width,
            request,
            expectedTrace: null,
            inputSha256: sha256(requestJsonBytes),
          });
        }
      }
      return cases;
    },
    verifyResult(res, c, context) {
      verifyPrettyMTraceStructure(res.trace, context, {
        allowBigInt: false,
        allowNumber: false,
        allowString: true,
      });
      if (c.expectedTrace) {
        assert.deepEqual(
          res.bytes,
          canonicalTraceBytes(c.expectedTrace, {
            allowBigInt: false,
            allowNumber: false,
            allowString: true,
          }),
          `${context}: trace mismatch against canonical prettyM expectedTrace`,
        );
        return { semanticOracleChecked: true, structureChecked: true };
      }
      return { semanticOracleChecked: false, structureChecked: true };
    },
    throughput(c, medianMs) {
      if (!Number.isFinite(medianMs) || medianMs <= 0) return null;
      return round(c.nodeCount / (medianMs / 1000), 1);
    },
    timingBoundaryNote(crossBackend, timingPhase = "total") {
      const phaseNote =
        timingPhase === "execute"
          ? "Timing boundary note (`--timing-phase execute`): `native` (`IO.monoNanosNow`), `vir` (`VirRuntime.callTimed` `vir_call_resolved_objects`), and `fir-native` (`adapter.execute(prepared)`) time pure `prettyFormatTraceRaw` excluding JS<->Wasm marshaling/decoding; `emscripten` (`fir_lcnf_c_pretty_render`) excludes JS wire encode/decode while still including in-Wasm Lean `renderWire` decode/encode."
          : "Timing boundary note (`--timing-phase total`): `native` parses the compact `Std.Format` request once outside the timer and measures pure `prettyFormatTraceRaw` (`IO.monoNanosNow`), while Wasm backends (`emscripten`, `fir-native`, `vir`) include JS<->Wasm `Std.Format` request marshaling and trace decoding (canonicalization and VIR event reversal excluded from timer). Use `--timing-phase execute` to isolate Wasm compute from JS marshaling.";
      const oracleNote = crossBackend
        ? "All outputs passed exact cross-backend text + ordered style-event parity."
        : "Single-implementation parametric `prettyM` sweep has NO semantic oracle; outputs passed structural carrier checks only (`validated: false`, excluded from review analysis). Use >= 2 distinct implementations (or a canonical corpus vector) for semantic validation.";
      return `${phaseNote} ${oracleNote}`;
    },
    correctnessLabel(c) {
      return `hillclimb compare --slice prettyM --case ${c.id} (exact text + ordered style events)`;
    },
    caseInfoSummary(c, expectedSha256) {
      return {
        id: c.id,
        kind: c.kind,
        size: c.size,
        nodeCount: c.nodeCount,
        requestBytes: c.requestBytes,
        bytes: c.requestBytes,
        width: c.width,
        inputSha256: c.inputSha256,
        ...(expectedSha256 ? { expectedOutputSha256: expectedSha256 } : {}),
      };
    },
  };
}
