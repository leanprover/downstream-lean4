# Lean VIR

Lean VIR runs selected [Lean 4](https://github.com/leanprover/lean4)
declarations in the browser through Lean's IR interpreter compiled to
`wasm32-wasip1`. It packages compiled module IR; it is not a general
Lean-to-Wasm compiler.

VIR's primary goal is a **Lean-first application experience**—Lean-only
application code built with Lake, where the only hand-written JavaScript is the
bootstrap. Calling VIR from JS/TS hosts remains in scope for minimal interop,
bootstrap glue, and custom hosts, though it is not the primary surface VIR
expands.

Today, VIR officially supports the runtime, Lake package/asset workflow,
low-level object API, and minimal two-way JS/Lean interop. The
[browser/DOM](docs/guides/BROWSER.md), [React/JSX](docs/guides/REACT.md),
[ProofWidgets/Infoview](docs/guides/INFOVIEW.md), and
[JSON-safe codec](docs/guides/JSON_SAFE_CODECS.md) layers remain experimental:
`import Vir` includes the browser, React, and ProofWidgets helpers, while
Infoview widgets and JSON-safe codecs have separate entry modules. See
[support scope](docs/SUPPORT.md) and
[data boundaries](docs/guides/DATA_BOUNDARIES.md). Release notes live in
[CHANGES.md](CHANGES.md).

## Try it

Open the [hosted demos](https://leanprover.github.io/lean-vir/), including
[experimental React Tamagotchi](https://leanprover.github.io/lean-vir/react.html) and
[`Format.pretty`](https://leanprover.github.io/lean-vir/format.html).
No local Lean or Wasm build is needed.

## Use VIR in an application

After pinning `lean_vir` and its matching `lean-toolchain` in your Lake project,
make three changes:

1. Mark the Lean entry points your browser bootstrap calls with `@[vir_export]`.

   ```lean
   module
   meta import Vir.Attributes

   @[vir_export]
   public def QuickstartApp.Program.greet (name : String) : String :=
     "Hello, " ++ name
   ```

2. In a separate resource library, include the program's assets:

   ```lean
   module
   public import Vir.Resources.Assets

   public def QuickstartApp.Resources.resources : Vir.Resources.ResourceSet :=
     include_vir_assets (modules := #[QuickstartApp.Program])
   ```

3. In `lakefile.lean`, register both libraries and add `needs` on the resource library:

   ```lean
   lean_lib QuickstartProgram where
     roots := #[`QuickstartApp.Program]

   lean_lib QuickstartResources where
     roots := #[`QuickstartApp.Resources]
     needs := #[`+QuickstartApp.Program:virResourcePack]
   ```

Lake prepares the program before compiling the resource module and downloads the
matching prebuilt interpreter (`curl` required for HTTPS acquisition; local or
unreleased VIR checkouts use an explicit `VIR_RUNTIME_PACK` candidate). Your app
writes `resources.forSite`'s files with its normal asset writer, and JavaScript
calls `program.call("QuickstartApp.Program.greet", "world")`.

Run the complete [Quickstart](examples/tutorials/quickstart/README.md):

```bash
cd examples/tutorials/quickstart
lake exe publish _site
python3 -m http.server --directory _site 8000
```

Open <http://localhost:8000/> to see Lean's greeting. Continue with the
[application setup guide](docs/guides/APPLICATION_SETUP.md) for Lake pinning,
export/startup markers, publishing, and browser initialization—and the
experimental [Browser](docs/guides/BROWSER.md), [React](docs/guides/REACT.md),
and [Infoview](docs/guides/INFOVIEW.md) guides for authoring full UIs in Lean.
For Node.js or custom JS/TS hosts that drive VIR directly through the
lower-level SDK loader, see [JS_RUNTIME_API.md](docs/reference/JS_RUNTIME_API.md)
and [PACKAGE_TOOLING.md](docs/reference/PACKAGE_TOOLING.md#install-the-browser-sdk-virsdk).

## Experimental

[Browser / DOM helpers](docs/guides/BROWSER.md),
[React and JSX](docs/guides/REACT.md),
[Infoview widgets and RPC](docs/guides/INFOVIEW.md),
[JSON-safe codecs](docs/guides/JSON_SAFE_CODECS.md), and
[native-precompiled clients](docs/guides/NATIVE_CLIENTS.md) are outside the
official support scope. Shipping or testing them does not extend the support
commitment in [SUPPORT.md](docs/SUPPORT.md).

## Develop VIR

`lake build` builds the Lean library. To work on VIR itself (ordinary client
applications should not run this):

```bash
npm install
npm run setup
npm run doctor
```

See [CONTRIBUTING.md](CONTRIBUTING.md), [DEVELOPER_GUIDE.md](docs/DEVELOPER_GUIDE.md),
and [HARNESS.md](docs/HARNESS.md) before running broader builds or tests.

See [docs/README.md](docs/README.md) for the full documentation map.

## License

Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
Generated Wasm can contain Lean 4 object code and retains its upstream notices.
