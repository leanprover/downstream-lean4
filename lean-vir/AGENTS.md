# Repository instructions

Lean VIR runs Lean 4's IR interpreter in `wasm32-wasip1`. Keep the workflow
small. Use ordinary Git and the existing Node and shell harness. Keep branch
registries and additional coordination machinery out unless requested.

## Start here

- Read the primary checkout's private `WORKBOARD.md` and relevant handoffs
  before choosing or resuming work. Find the primary checkout in the first
  entry of `git worktree list --porcelain`. Check actual branch, base, dirty
  files and `lean-toolchain`. In a clone without a board, use the task or PR.
- Start from `main`, preferably in a linked `.worktrees/<slug>` per task.
  Keep the primary checkout stable. See [branches and worktrees](CONTRIBUTING.md#branches)
  and [selected backports](docs/HARNESS.md#backports).
- Use the pinned Lean toolchain and local WASI SDK. Follow
  [setup and validation](docs/HARNESS.md#setup) and choose the
  [smallest useful check](docs/HARNESS.md#smallest-useful-check).
- Use simple, direct commands with predictable prefixes. Prefer separate
  commands to nested shells, substitutions and compound pipelines. Capture
  [noisy checks](docs/HARNESS.md#quiet-command-capture) in ignored logs.

## Agent coordination

Coordinators can divide responsibility for clients and releases, performance,
builds and integration. Keep names, session IDs and assignments on the private
board. Hand off explicitly when responsibility changes.

- Choose one coordinator per task to resolve overlaps, order integration,
  verify the result and report to the maintainer. Before changing shared
  runtime files or compatibility versions, record integration order on the
  board and name the writer for the version and its mirrors.
- Choose specialists by expertise and availability for implementation and
  review, including UI, client APIs, Lean, Wasm and tooling. Keep reviewer
  and author distinct.
- Assign one writer per task. Record their address and give them the primary
  board path, base commit, worktree, write scope, checks and publication limit.
  Parallelize disjoint tasks. Serialize overlapping edits. Completed tasks
  reserve no files.
- Keep one private queue in the primary checkout. Owners update their rows
  with state and next action or blocker. Link evidence. Defer work with an
  owner and revisit trigger, or decline it. Never copy the queue into worktrees.
- Use the [canonical mailbox](docs/development/MAILBOX_PROTOCOL.md) for
  decisions and handoffs. Check `npm run mailbox:list` if ownership is unclear.
  Never resume a live interactive session. Verify the actual base, head, diff,
  worktree state, checks and outstanding work before accepting a handoff.
- Continue authorized work. Contact a named recipient only when action is
  needed. Escalate decisions, requested reviews and material blockers once,
  with a proposed next action.

## Publication

Follow [landing and completion](CONTRIBUTING.md#landing-and-completion)
and [PR metadata](CONTRIBUTING.md#pr-metadata), including
`scripts/pr-message.sh`. Assigned writers may push feature branches and open
or update draft PRs for review and CI without per-PR maintainer approval.
One executor handles each authorized landing or release operation. Obtain the
maintainer's explicit final approval for every merge, direct push to `main`,
release or published asset. Worktree removal and branch deletion require
maintainer approval (or standing housekeeping approval for clean merged work).

## Development boundaries

- VIR's primary goal is a Lean-first application experience (Lean-only
  application code built with Lake, with minimal JS bootstrap glue; see
  [support scope](docs/SUPPORT.md)). Calling VIR from JS/TS hosts stays in
  scope for minimal interop, bootstrap glue, and custom hosts, but prefer
  simplicity and Lean-side ergonomics over expanding JS/TS-SDK boundary
  ergonomics. This limits new JS/TS-facing surface, not fixes: defects in the
  shipped SDK, its `.d.ts` files, generated bindings, and documented interop
  behavior remain ordinary bugs.
- Follow the [API change policy](CONTRIBUTING.md#api-changes). Remove retired
  interfaces and update callers, docs and tests together. Reproduce inferred
  defects under the [review assumptions](docs/development/REVIEW_ASSUMPTIONS.md)
  (including cooperative JavaScript host code).
- Pair JS modules with Wasm from the [same build](docs/reference/JS_RUNTIME_API.md#matching-runtime-assets).
  Keep [generated artifacts](docs/HARNESS.md#generated-artifacts) out of Git.
- Keep `third_party/lean4-src/src/library/ir_interpreter.cpp` unmodified.
  Put demo WASI stubs and fixture providers in `wasm/upstream_shim/`. Keep
  declaration loading behind `wasm/upstream_shim/package/decl_provider.h`.
  Restrict native lookup to the extern table and generated registries.
- The [documentation map](docs/README.md) points to the owning guides.
  See [upstream boundaries](docs/reference/UPSTREAM_BOUNDARY.md) for the
  interpreter and [data boundaries](docs/guides/DATA_BOUNDARIES.md) for JS.
