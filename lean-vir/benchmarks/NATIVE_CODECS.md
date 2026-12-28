# Native codec comparison

Focused mechanism screen comparing native program, Wasm, and JS representations
through public `runtime.call` (no JSON data serialization; JSON is used only
for config and reports). Not an application performance target or release gate.

## Workload & boundaries

The fixture exercises records with mixed scalar/object fields, nested `Option`s,
`Tree` via `List`/`Option`/`Prod`/`Sum`, enums, Unicode/NUL strings, and
`ByteArray` across sizes `0/16/128/1024` (Tree size = base binary leaves; `0` is
the single-leaf inhabitant) and small/large integer corpora.

| Direction | Boundary |
| --- | --- |
| `roundtrip` | Structural input → native identity → structural output |
| `input` | Structural input → constant-work inspection → small scalar output |
| `output` | Retained `JSL` input (prepared outside timing) → owned native value → structural output |

Fresh-runtime trials record factory construction, runtime creation,
retained-value preparation, and first-call (including lazy planning) separately;
do not sum independently aggregated phase medians.

## Running

Provide immutable extracted SDK roots and independently generated fixture
packages in a JSON config (paths relative to config file; optional `cases`
subset from `records`, `nested`, `tree`, `modes`, `text`, `bytes`):

```json
{
  "control": { "label": "control", "sourceRoot": "./control-checkout", "sdk": "./control-sdk", "package": "./control.irpkg" },
  "candidate": { "label": "candidate", "sourceRoot": "./candidate-checkout", "sdk": "./candidate-sdk", "package": "./candidate.irpkg" },
  "profile": "release",
  "wasm": "./shared-vir-upstream.wasm",
  "output": "./release-comparison.json",
  "sizes": [0, 16, 128, 1024],
  "warmups": 10,
  "rounds": 12,
  "calls": 10,
  "coldRounds": 2
}
```

```sh
node benchmarks/harness/bench-native-codecs.mjs prepare comparison.json
node benchmarks/harness/bench-native-codecs.mjs run comparison.json
```

`prepare` runs the prebuilt generator with `--no-build` to pack the fixture (it
does not build SDKs or run timings). `run` performs no builds, verifies all SDK
payload hashes, shared Wasm hash, matching Lean toolchains, and identical
non-manifest native package sections before timing, checks outputs/carrier
cleanup outside timing, and writes exclusively to a fresh `output` path.

## Performance and slow paths

```text
JS value checks → lower fields → allocate Lean objects → execute Lean
  → acquire/inspect fields → lift primitives → construct JS values
```

| Cost | Why it remains | What the bound plan removes |
| --- | --- | --- |
| Value checks | Constructor choice, payloads, keys, and ranges vary per call. | Repeated interpretation of admitted descriptor structure. |
| Native allocation | Materializing a constructor graph allocates nontrivial nodes. | Storage selection and field-location branches for common layouts. |
| Bridge calls & buffers | Construction, inspection, and `vir_obj_dec` cross JS/Wasm. | Repeated scratch allocation inside one lowering operation. |
| `Nat`/`Int` transport | Heap `Nat`/`Int` and string inputs use decimal UTF-8. | Small wasm32 `Nat` (≤ 2³¹−1) uses native scalar construction/inspection. |
| Strings & bytes | UTF-16/UTF-8 conversion and copying into JS-owned buffers. | No zero-copy or binary-integer claim. |
| Output materialization | Creating JS objects/arrays and releasing children. | Per-field property-descriptor allocation via own-property templates. |
| Binding / startup | Admission, freezing, slot lookup, and codec compilation. | Cached per manifest owner; excluded from warmed calls. |

Use `JSL` when substantial Lean state stays on the Lean side; use explicit wire
codecs when an application owns JSON serialization.
