# VIR Quickstart

This minimal standalone Lake project packages a Lean greeting for the browser
and invokes it from a small bootstrap script. Lean-authored browser and React
apps build on the same three-part Lake setup; see the guides below for their
host bindings and lifecycle setup:

1. [Program.lean](QuickstartApp/Program.lean) marks the entry point with `@[vir_export]`.
2. [Resources.lean](QuickstartApp/Resources.lean) includes that program's assets
   in a resource library with `include_vir_assets`.
3. [lakefile.lean](lakefile.lean) registers both libraries and adds `needs` so
   Lake prepares the program before compiling the resource module.

See the [application setup guide](../../../docs/guides/APPLICATION_SETUP.md)
for how these three pieces work, and the experimental
[Browser](../../../docs/guides/BROWSER.md) and
[React](../../../docs/guides/REACT.md) guides for authoring UIs in Lean.

## Run it

With Lean/Elan, Git, and `curl` installed, run from this directory:

```bash
lake exe publish _site
python3 -m http.server --directory _site 8000
```

Open <http://localhost:8000/> to see **Hello, world** computed by
`QuickstartApp.Program.greet`. Any static HTTP server serving JavaScript, JSON,
and Wasm content types works.

No npm installation, WASI SDK, local runtime pack, or VIR website build is
needed. `lakefile.lean` pins a published VIR commit for Lean 4.37.1
(`f40862f2cfb6352280bdbee272dadaeb213c310f`, compatibility 26) and its matching
`lean-toolchain`, so Lake downloads the matching prebuilt runtime
automatically. You can copy this directory out of the repository and run the
same command unchanged.

## Publish and call

[Main.lean](Main.lean) calls `forSite`, writes the returned runtime directory
and `.virres` program file, and derives every browser URL from those paths. It
also writes the page and script embedded via Lean's `include_str` (tracked by
Lake's `webSources` input). [main.js](web/main.js) initializes once, calls
`QuickstartApp.Program.greet`, displays the result or failure diagnostic (the
console retains the full error object), and disposes the program.

Edit the Lean greeting or web files, rerun `lake exe publish _site`, and reload
the page. The `_site` directory is self-contained and relocatable (including
under a nested URL). Note that this example publisher is non-transactional and
does not prune stale files.

Only `greet` is marked `@[vir_export]`; the other declarations in `Program.lean`
are extra fixtures reused by VIR's repository tests.
