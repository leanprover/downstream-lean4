import assert from "node:assert/strict";

export const ILLUMINATE_SCENES = Object.freeze({
  badge: 0,
  grid: 1,
  ring: 2,
});

export const ILLUMINATE_SCENE_NAMES = Object.freeze(["badge", "grid", "ring"]);

/**
 * Safe upper bound on element count per scene to avoid runaway SVG allocations
 * on accidental huge CLI flags.
 */
export const MAX_ILLUMINATE_COUNT = 2048;

const utf8Decoder = new TextDecoder("utf-8", { fatal: true });

export function parseIlluminateCaseSpec(spec) {
  const match = spec.match(/^(badge|grid|ring)-([1-9][0-9]*)$/);
  if (!match) {
    throw new Error(
      `invalid illuminate --case "${spec}"; expected "<badge|grid|ring>-<N>" (e.g. grid-48, ring-64, badge-1)`,
    );
  }
  const kind = match[1];
  const count = Number(match[2]);
  if (!Number.isSafeInteger(count) || count < 1) {
    throw new Error(`invalid illuminate element count in "${spec}"`);
  }
  if (count > MAX_ILLUMINATE_COUNT) {
    throw new Error(
      `illuminate count ${count} exceeds safe limit ${MAX_ILLUMINATE_COUNT} in "${spec}"`,
    );
  }
  return {
    id: `${kind}-${count}`,
    kind,
    sceneId: ILLUMINATE_SCENES[kind],
    count,
    size: count,
  };
}

/**
 * Validate structural SVG invariants and return canonical UTF-8 bytes.
 * Note: structural SVG validation is NOT a semantic oracle; cross-backend
 * parity or an explicit expected SHA-256 is required for semantic validation.
 */
export function verifyIlluminateSvg(svgOrBytes, context = "illuminate") {
  let text;
  let bytes;
  if (typeof svgOrBytes === "string") {
    assert.ok(
      svgOrBytes.isWellFormed(),
      `${context}: SVG output contains unpaired UTF-16 surrogates`,
    );
    text = svgOrBytes;
    bytes = Buffer.from(svgOrBytes, "utf8");
  } else if (svgOrBytes instanceof Uint8Array) {
    bytes = svgOrBytes;
    try {
      text = utf8Decoder.decode(svgOrBytes);
    } catch (error) {
      throw new Error(`${context}: SVG output is not valid UTF-8: ${error}`);
    }
  } else {
    throw new Error(`${context}: expected SVG string or Uint8Array`);
  }
  assert.ok(text.length > 0, `${context}: SVG output is empty`);
  assert.ok(!text.includes("\u0000"), `${context}: SVG output contains NUL byte`);
  assert.ok(text.startsWith("<svg "), `${context}: expected SVG root starting with "<svg "`);
  assert.ok(text.endsWith("</svg>"), `${context}: expected closing "</svg>"`);
  return { svg: text, bytes: new Uint8Array(bytes) };
}
