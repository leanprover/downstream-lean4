import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { sha256Json } from "../lib/backend-common.mjs";
import { round } from "../lib/stats.mjs";
import {
  ILLUMINATE_TIMING_PHASES,
  openIlluminateBackend,
} from "./backends/index.mjs";
import {
  ILLUMINATE_SCENE_NAMES,
  parseIlluminateCaseSpec,
  verifyIlluminateSvg,
} from "./vectors.mjs";

const sliceDir = dirname(fileURLToPath(import.meta.url));

function makeCaseRecord(parsed) {
  const inputPayload = { sceneId: parsed.sceneId, kind: parsed.kind, count: parsed.count };
  const inputJsonBytes = Buffer.byteLength(JSON.stringify(inputPayload), "utf8");
  return {
    ...parsed,
    param: parsed.kind,
    bytes: inputJsonBytes,
    inputSha256: sha256Json(inputPayload),
  };
}

export function createIlluminateDriver() {
  return {
    id: "illuminate",
    sizeUnit: "elements",
    scaleUnitForKind: () => "elements",
    singleBackendVerificationLabel: "structure-only-unvalidated",
    profileOutputFilename: "verified-output.svg",
    throughputHeader: "Elem/s",
    paramHeader: "Scene",
    formatParam: (p) => String(p),
    defaultCase: "grid-48",
    defaultKind: "grid",
    defaultStudy: "suite",
    validKinds: ["grid", "ring"],
    supportedTimingPhases: [...ILLUMINATE_TIMING_PHASES],
    defaultSizes: [12, 48, 192, 768],
    defaultSizesForKind: () => [12, 48, 192, 768],
    defaultParams: null,
    getParams: (opts) => [opts.kind],
    paramFlagName: "--kind",
    async openBackend(spec, opts, extra = {}) {
      const raw = await openIlluminateBackend(spec, opts, {
        ...extra,
        timingPhase: opts.timingPhase ?? "total",
      });
      return {
        ...raw,
        runOnceCase: (c, o) => raw.runOnce(c.sceneId, c.count, o),
        runSteadyCase: (c, o) => raw.runSteady(c.sceneId, c.count, o),
        prepareNativeProfileCase: (c, o) =>
          raw.prepareNativeProfileCommand(c.sceneId, c.count, o),
      };
    },
    makeCaseFromSpec(spec) {
      return makeCaseRecord(parseIlluminateCaseSpec(spec));
    },
    async buildParityCases(studyName) {
      const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
      const entries = slice.studies[studyName];
      assert.ok(
        Array.isArray(entries) && entries.length > 0,
        `unknown illuminate study: ${studyName} (expected one of ${Object.keys(slice.studies).join("|")})`,
      );
      return entries.map((e) => {
        const kind = ILLUMINATE_SCENE_NAMES[e.sceneId];
        assert.ok(kind, `unknown illuminate sceneId ${e.sceneId} in study ${studyName}`);
        return this.makeCaseFromSpec(`${kind}-${e.count}`);
      });
    },
    buildSweepCases(opts) {
      if (opts.kind === "badge") {
        throw new Error(
          'illuminate sweep does not support --kind badge (badgeScene renders 2 fixed primitives regardless of count); use --kind grid|ring for scaling sweeps (badge-1 remains valid for parity/run/compare/profile)',
        );
      }
      const cases = [];
      const seenCaseIds = new Set();
      for (const count of opts.sizes) {
        const spec = `${opts.kind}-${count}`;
        const c = this.makeCaseFromSpec(spec);
        if (seenCaseIds.has(c.id)) throw new Error(`sweep: duplicate case ID "${c.id}"`);
        seenCaseIds.add(c.id);
        cases.push(c);
      }
      return cases;
    },
    verifyResult(res, _c, context) {
      verifyIlluminateSvg(res.svg ?? res.bytes, context);
      return { semanticOracleChecked: false, structureChecked: true };
    },
    throughput(c, medianMs) {
      if (!Number.isFinite(medianMs) || medianMs <= 0) return null;
      return round(c.count / (medianMs / 1000), 1);
    },
    timingBoundaryNote(crossBackend, timingPhase = "total") {
      const phaseNote =
        timingPhase === "execute"
          ? "Timing boundary note (`--timing-phase execute`): `native` (`IO.monoNanosNow`), `vir` (`VirRuntime.callTimed` `vir_call_resolved_objects`), `fir-native` (`callRewound` execute bracket), and `emscripten` (`timings.executeMs`) time pure SVG rendering excluding JS string decoding."
          : "Timing boundary note (`--timing-phase total`): `native` times pure `renderSceneSvg` (`IO.monoNanosNow`), while Wasm backends include JS<->Wasm Nat lowering and UTF-8 SVG String lifting. Use `--timing-phase execute` to isolate Wasm compute.";
      const oracleNote = crossBackend
        ? "All outputs passed exact cross-backend SVG byte parity."
        : "Single-implementation `illuminate` sweep has NO semantic oracle; outputs passed structural SVG checks only (`validated: false`, excluded from review analysis). Use >= 2 distinct implementations (or `--expected-sha256` on `run`/`compare`) for semantic validation.";
      return `${phaseNote} ${oracleNote}`;
    },
    correctnessLabel(c) {
      return `hillclimb compare --slice illuminate --case ${c.id} (exact UTF-8 SVG bytes)`;
    },
    caseInfoSummary(c, expectedSha256) {
      return {
        id: c.id,
        kind: c.kind,
        sceneId: c.sceneId,
        count: c.count,
        size: c.size,
        bytes: c.bytes,
        inputSha256: c.inputSha256,
        ...(expectedSha256 ? { expectedOutputSha256: expectedSha256 } : {}),
      };
    },
  };
}
