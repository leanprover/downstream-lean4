import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile, writeFile } from "node:fs/promises";
import { Session } from "node:inspector/promises";
import { join } from "node:path";
import { performance } from "node:perf_hooks";

import { round } from "./stats.mjs";

const WASM_FUNC_RE = /wasm-function\[(\d+)\]/;

function sha256(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

/**
 * Load an optional FIR `*.wasm.functions.json` sidecar mapping wasm function
 * indices to symbol names / categories.
 */
export async function loadWasmFunctionSidecar(
  sidecarPath,
  { expectedWasmSha256 = null, expectedWasmBytes = null } = {},
) {
  if (!sidecarPath) return null;
  const raw = await readFile(sidecarPath, "utf8");
  const doc = JSON.parse(raw);
  const declaredSha = doc.artifact?.sha256 ?? doc.wasmSha256 ?? null;
  const declaredBytes = doc.artifact?.byteLength ?? doc.wasmBytes ?? null;
  if (expectedWasmSha256 && declaredSha && declaredSha !== expectedWasmSha256) {
    throw new Error(
      `stale Wasm function sidecar ${sidecarPath}: sidecar targets sha256:${declaredSha}, but loaded Wasm is sha256:${expectedWasmSha256}`,
    );
  }
  if (expectedWasmBytes !== null && declaredBytes !== null && declaredBytes !== expectedWasmBytes) {
    throw new Error(
      `stale Wasm function sidecar ${sidecarPath}: sidecar targets ${declaredBytes} bytes, but loaded Wasm is ${expectedWasmBytes} bytes`,
    );
  }
  const byIndex = new Map();
  const entries = Array.isArray(doc.functions)
    ? doc.functions
    : Array.isArray(doc.entries)
      ? doc.entries
      : [];
  for (const entry of entries) {
    const idx = entry.wasmIndex ?? entry.index ?? entry.functionIndex;
    if (typeof idx === "number") {
      byIndex.set(idx, {
        name: entry.name ?? entry.symbol ?? entry.sourceName ?? `wasm-function[${idx}]`,
        category: entry.category ?? entry.origin ?? null,
      });
    }
  }
  return {
    path: sidecarPath,
    sha256: sha256(Buffer.from(raw, "utf8")),
    count: byIndex.size,
    resolve(index) {
      return byIndex.get(index) ?? null;
    },
  };
}

export function classifyFrame(name, url, sidecarCategory = null) {
  if (sidecarCategory) return sidecarCategory;
  const lower = (name || "").toLowerCase();
  if (lower === "(idle)" || lower === "(program)" || lower === "(root)") return "v8_idle";
  if (lower === "(garbage collector)") return "v8_gc";
  if (url === "node:inspector") return "v8_profiler_overhead";
  const isWasm =
    WASM_FUNC_RE.test(name) ||
    (url && url.startsWith("wasm://")) ||
    lower.startsWith("lean_") ||
    lower.startsWith("l_") ||
    lower.startsWith("fir_") ||
    lower.startsWith("vir_");
  if (!isWasm) return "js_host";
  if (
    lower.includes("ir_interpreter") ||
    lower.includes("lean::ir::interpreter") ||
    lower.includes("symbol_cache_entry") ||
    lower.includes("eval_fn") ||
    lower.includes("eval_body") ||
    lower.includes("eval_expr")
  ) {
    return "wasm_vir_interp";
  }
  if (
    lower.includes("lean_dec") ||
    lower.includes("lean_inc") ||
    lower.includes("fir_dec") ||
    lower.includes("fir_inc")
  ) {
    return "wasm_rc";
  }
  if (
    lower.includes("dlmalloc") ||
    lower.includes("dlfree") ||
    lower.includes("lean_alloc") ||
    lower.includes("fir_alloc") ||
    /\b(malloc|calloc|realloc|free)\b/.test(lower)
  ) {
    return "wasm_alloc";
  }
  if (
    lower.includes("byte_array") ||
    lower.includes("sarray") ||
    lower.includes("lean_array_") ||
    lower.includes("bytearray")
  ) {
    return "wasm_array";
  }
  if (
    lower.includes("zip") ||
    lower.includes("deflate") ||
    lower.includes("huffman") ||
    lower.startsWith("l_")
  ) {
    return "wasm_lean_code";
  }
  return "wasm_other";
}

/**
 * Summarize a raw V8 CPU profile weighted by `timeDeltas`.
 * Fails closed when `samples` or `timeDeltas` are missing or mismatched.
 */
export function summarizeV8CpuProfile(profile, { sidecar = null, topN = 25 } = {}) {
  assert.ok(profile && Array.isArray(profile.nodes), "CPU profile missing nodes array");
  assert.ok(Array.isArray(profile.samples), "CPU profile missing samples array");
  assert.ok(
    Array.isArray(profile.timeDeltas) && profile.timeDeltas.length === profile.samples.length,
    "CPU profile missing matching timeDeltas array",
  );

  const nodeById = new Map();
  const parentById = new Map();
  for (const node of profile.nodes) {
    nodeById.set(node.id, node);
    if (Array.isArray(node.children)) {
      for (const childId of node.children) {
        parentById.set(childId, node.id);
      }
    }
  }

  const resolveNode = (node) => {
    const cf = node.callFrame ?? {};
    let name = cf.functionName || "(anonymous)";
    const url = cf.url || "";
    let sidecarCategory = null;
    const match = WASM_FUNC_RE.exec(name);
    if (match && sidecar) {
      const resolved = sidecar.resolve(Number(match[1]));
      if (resolved) {
        name = resolved.name;
        sidecarCategory = resolved.category;
      }
    }
    const bucket = classifyFrame(name, url, sidecarCategory);
    const isWasm = bucket.startsWith("wasm_") || Boolean(sidecarCategory) || Boolean(match) || url.startsWith("wasm://");
    return { key: `${name}\0${url}`, name, url, bucket, isWasm };
  };

  const selfMap = new Map();
  const totalMap = new Map();
  const bucketUs = new Map();
  let totalUs = 0;
  let profilerHandshakeUs = 0;
  let profilerHandshakeSamples = 0;
  let wasmSelfSamples = 0;
  let wasmSelfUs = 0;

  for (let i = 0; i < profile.samples.length; i += 1) {
    const nodeId = profile.samples[i];
    const dt = Math.max(0, Number(profile.timeDeltas[i] ?? 0));
    const node = nodeById.get(nodeId);
    if (!node) continue;
    const info = resolveNode(node);
    if (info.bucket === "v8_profiler_overhead") {
      profilerHandshakeSamples += 1;
      profilerHandshakeUs += dt;
      continue;
    }
    totalUs += dt;

    const selfEntry = selfMap.get(info.key) ?? { ...info, samples: 0, us: 0 };
    selfEntry.samples += 1;
    selfEntry.us += dt;
    selfMap.set(info.key, selfEntry);

    bucketUs.set(info.bucket, (bucketUs.get(info.bucket) ?? 0) + dt);
    if (info.isWasm) {
      wasmSelfSamples += 1;
      wasmSelfUs += dt;
    }

    // Walk ancestors once per sample for inclusive/total time.
    const seen = new Set();
    let cur = nodeId;
    while (cur !== undefined && !seen.has(cur)) {
      seen.add(cur);
      const curNode = nodeById.get(cur);
      if (curNode) {
        const curInfo = resolveNode(curNode);
        if (curInfo.bucket !== "v8_profiler_overhead") {
          const totEntry = totalMap.get(curInfo.key) ?? { ...curInfo, samples: 0, us: 0 };
          totEntry.samples += 1;
          totEntry.us += dt;
          totalMap.set(curInfo.key, totEntry);
        }
      }
      cur = parentById.get(cur);
    }
  }

  const formatFrame = (entry) => ({
    name: entry.name,
    url: entry.url,
    bucket: entry.bucket,
    samples: entry.samples,
    us: Math.round(entry.us),
    pct: totalUs > 0 ? round((entry.us / totalUs) * 100, 2) : 0,
  });

  const topSelf = [...selfMap.values()]
    .sort((a, b) => b.us - a.us)
    .slice(0, topN)
    .map(formatFrame);

  const topTotal = [...totalMap.values()]
    .sort((a, b) => b.us - a.us)
    .slice(0, topN)
    .map(formatFrame);

  const buckets = Object.fromEntries(
    [...bucketUs.entries()]
      .sort((a, b) => b[1] - a[1])
      .map(([k, us]) => [k, { us: Math.round(us), pct: totalUs > 0 ? round((us / totalUs) * 100, 2) : 0 }]),
  );

  return {
    totalSamples: profile.samples.length - profilerHandshakeSamples,
    totalUs: Math.round(totalUs),
    profilerHandshakeSamples,
    profilerHandshakeUs: Math.round(profilerHandshakeUs),
    wasmSelfSamples,
    wasmSelfUs: Math.round(wasmSelfUs),
    wasmSelfPct: totalUs > 0 ? round((wasmSelfUs / totalUs) * 100, 2) : 0,
    quality: wasmSelfSamples >= 100 ? "checked" : "low-wasm-self-sample-count",
    buckets,
    topSelf,
    topTotal,
  };
}

/**
 * Capture an isolated steady-state V8 CPU profile using node:inspector.
 * `runSteadyLoop` must execute ONLY the steady-state workload and return a
 * verified observation object.
 */
export async function captureV8CpuProfile({
  outDir,
  samplingIntervalUs = 100,
  sidecarPath = null,
  expectedWasmSha256 = null,
  expectedWasmBytes = null,
  runSteadyLoop,
}) {
  const sidecar = await loadWasmFunctionSidecar(sidecarPath, {
    expectedWasmSha256,
    expectedWasmBytes,
  });
  const session = new Session();
  session.connect();
  try {
    await session.post("Profiler.enable");
    await session.post("Profiler.setSamplingInterval", { interval: samplingIntervalUs });
    await session.post("Profiler.start");
    const t0 = performance.now();
    const steadyObservation = await runSteadyLoop();
    const steadyElapsedMs = performance.now() - t0;
    const { profile } = await session.post("Profiler.stop");

    const rawJson = `${JSON.stringify(profile)}\n`;
    const rawPath = join(outDir, "profile.cpuprofile");
    await writeFile(rawPath, rawJson);

    const summary = summarizeV8CpuProfile(profile, { sidecar });
    return {
      profiler: "v8-inspector-cpu-profile",
      diagnosticOnly: true,
      samplingIntervalUs,
      steadyElapsedMs: round(steadyElapsedMs, 3),
      steadyObservation,
      rawProfilePath: rawPath,
      rawProfileSha256: sha256(Buffer.from(rawJson, "utf8")),
      sidecar: sidecar ? { path: sidecar.path, sha256: sidecar.sha256, count: sidecar.count } : null,
      summary,
    };
  } finally {
    session.disconnect();
  }
}
