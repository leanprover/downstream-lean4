# Lean-zip package tooling

Repository tooling for external `lean-zip` acceptance and browser benchmark
export (authored Lean sources stay in `fixtures/lean-zip/`):

- `acceptance.mjs` / `acceptance-manifest.mjs`: runs `npm run accept:lean-zip`
  against a local `lean-zip` checkout, validating the native oracle's
  `manifest.tsv` before execution.
- `module-project.mjs`: builds a temporary Lake project using VIR's pinned
  toolchain (leaving the `lean-zip` checkout unmodified; removed automatically
  unless `--keep` is passed to `accept:lean-zip`).
- `export-browser-package.mjs` / `browser-package-smoke.mjs`: implements the
  browser benchmark catalog's `package-command` exporter (records both client
  and effective VIR toolchains in `BUILD.json` and verifies a raw-DEFLATE round
  trip).

## Acceptance boundary

```bash
npm run accept:lean-zip -- /path/to/lean-zip
npm run accept:lean-zip -- /path/to/lean-zip --passes 1   # quick diagnostic; skips memory-stabilization check
```

1. Builds `VirLeanZipAcceptance.NativeOracle` (writes deterministic inputs,
   expected results, and `manifest.tsv`) and `VirLeanZipAcceptance.Exports`
   (`--target-marked-module`, exercising `vir_extern_fallback`).
2. Requires native and VIR compression bytes and prescan decisions to match,
   independently inflates every compressed output, and (for ≥2 passes) verifies
   Wasm memory stabilizes after pass 1.
3. Optional `--profile` runs semantic + diagnostic timing checks for
   `large-heterogeneous` (levels 9/10 `large-compress`, `profile-match`,
   `profile-base`, and `profile-optimal` fast/exact pairs; single samples are
   not performance evidence).

Run after interpreter, package-generation, ABI, value-conversion, native-lookup,
or `lean-zip` integration changes (not routine docs/layout edits). Note:
`lean-zip-module-project` runtime smoke tests module linking only, not
compression parity or browser export.
