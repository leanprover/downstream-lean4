# Contributing

Lean VIR is a proof of concept with a defined [support scope](docs/SUPPORT.md)
and experimental integrations. Keep reviews predictable: small branches, clear
PR descriptions, and the [smallest useful local check](docs/HARNESS.md#smallest-useful-check)
before asking CI to do the rest.

Review against [supported-input assumptions](docs/development/REVIEW_ASSUMPTIONS.md)
and [support scope](docs/SUPPORT.md): cooperative users and JavaScript host
code following documented workflows, trusted generated artifacts, and explicit
producer/consumer contracts. Prefer simplicity and Lean-side ergonomics over
expanding JS/TS-SDK surface (while fixing bugs in the shipped SDK and its
declarations), and do not infer protection against adversarial JavaScript or
artifacts, or Lean kernel-soundness guarantees, from runtime or artifact checks.

## API changes

Maintain current API and artifact contracts without legacy or backward
compatibility layers. When replacing an interface, remove retired code, aliases,
and fallback paths; update repository callers, documentation, and tests
together. A previously documented API alone is not a reason to retain it.
Applications must refresh their build and deployed assets together; see
[matching runtime assets](docs/reference/JS_RUNTIME_API.md#matching-runtime-assets).

Keep public names traceable to their upstream APIs. `Vir.React` and
`Vir.Browser` expose React, React DOM and browser bindings, including Lean
adapters for native values, callbacks and overloads. Put VIR-specific UI
behavior in `Vir.UI` or, for hooks built on React, `Vir.UI.React`. For example,
`React.Hooks.useEffect` invokes React's hook, while
`UI.React.useBrowserLayoutEffect` chooses a hook based on the host environment.
Keep both UI modules opt-in and avoid re-exporting their helpers as bindings.

Follow three rules for Lean↔JavaScript conversions in `Vir`:

1. **No implicit O(n) conversions.** Do not add coercions (`Coe*`) whose cost
   grows with the value, such as from `String`, `ByteArray`, `Array`, or `List`.
   Coercions that only wrap an existing JavaScript handle (such as `BodyInit`,
   `BlobPart`, `RequestTarget`, or `Js.Any`) are fine. Callers write conversions
   explicitly (`← text.toJs`, `← js#[foo, bar]`, `← Js.Uint8Array.ofBytes`).
2. **Ordinary constructors and operations stay close to native JS.** Functions
   such as `Headers.create`, `URLSearchParams.create`, `FormData.create`,
   `Blob.create`, and `fetch` take JavaScript types (or zero arguments paired
   with `.append`/`.set`), never Lean `String`, `ByteArray`, or `Array`
   containers. Helpers that copy or iterate Lean data must state the conversion
   in their name (`Blob.ofString`, `Blob.ofBytes`, `Js.Array.ofArray`,
   `Js.Uint8Array.ofBytes`) and must not allocate nested throwaway `Js.Array`s
   when direct `.append` or `js#[...]` avoids them. Auxiliary options on
   explicit converters still take JavaScript types (such as `Blob.ofString`'s
   optional MIME `type : Option Js.String`).
3. **Bounded constant keys and enum tags are separate from caller conversions.**
   Small O(1) internal key/enum string conversions in wrappers such as
   `addEventListener`, and of choices such as `.post` in option objects, are kept simple for now and tracked separately as a
   future runtime/codegen optimization once core infrastructure stabilizes.

`BindingApi.lean` carries targeted regression tripwires scanning imported
`Vir` coercions (Rule 1) and public effectful `Vir.Js`/`Vir.Browser`/`Vir.React`/`Vir.UI`
parameters (Rule 2) for costly Lean source heads (these are targeted regression
checks, not a general cost analyzer, and do not scan separate Infoview or
resource libraries). Element, selector and event names still take a Lean
`String` because a literal selects the result type (computed `String` selectors
and event names remain a known gap under that exception).

For each new required input, explain who produces it, how a public caller
obtains it, and where ownership transfers. Examples should work through that
producer's ordinary workflow. Derive test expectations from the documented
contract or an independent oracle (a round trip against the same implementation
only checks internal consistency), and distinguish modeled boundaries from real
execution.

## Branches

- `feat/<slug>` — user-facing or architectural changes.
- `fix/<slug>` — bug fixes.
- `docs/<slug>` — documentation-only work.
- `chore/<slug>` — maintenance and cleanup.
- `wip/<slug>` — local exploratory branches not ready for review.

Prefer short, descriptive slugs. The repository has no tracked branch-policy
registry; see [backports](docs/HARNESS.md#backports) for maintenance-branch
rules.

## Worktrees

For multi-step work, use one linked worktree per task:

```bash
git worktree add -b feat/browser-events .worktrees/browser-events main
```

Keep the primary checkout stable for syncing branches, seeding worktrees, and
inspecting shared artifacts. Local worktrees live under `.worktrees/` (ignored
by Git).

Worktree removal and branch deletion require explicit maintainer approval.
“Merge and clean up #N” covers that PR's worktree and branch once merged;
“Merge #N” leaves both in place. Before cleanup, verify there is no dirty work,
unreachable commits, or open remote/PR work.

## Agent Coordination

Agent workflows, workboard rules, and multi-agent handoffs are owned by
[AGENTS.md](AGENTS.md#agent-coordination) and the
[mailbox protocol](docs/development/MAILBOX_PROTOCOL.md).

## Commits

Record user-visible changes under `unreleased` in [CHANGES.md](CHANGES.md)
with a component and PR reference, and update the owning guide. At release time,
reconcile entries under the matching Lean version heading (the
[release script](scripts/publish-sdk-release.sh) also requests generated notes).

Use concise imperative subjects in the form `type: summary` without a `(scope)`
parenthetical:

- `feat: add host callback fixture package`
- `fix: preserve callback cleanup on package reload`
- `docs: document browser smoke setup`

Keep the first line tight enough for `git log --oneline` (target `<= 72`
characters) and avoid generic subjects like `update files` or `misc cleanup`.

## Pull Requests

Development targets `main` (see [backports](docs/HARNESS.md#backports) for
selected maintenance fixes).

### Landing and completion

Every repository change—including documentation and maintenance fixes—uses a PR.
Direct pushes to `main` or a maintenance branch require an explicit maintainer
exception.

1. Assigned writers may push feature branches and open or update draft PRs
   for review and CI without per-PR approval; keep merges, direct pushes to
   `main`, releases, and asset publications gated on explicit maintainer
   approval.
2. Verify the current base, head, selected review, and applicable CI checks on
   that head; recheck after any rebase or integration-order change.
3. Wait for explicit maintainer approval in conversation or on the PR before
   merging or publishing any release or asset. Green CI, review sign-off, or
   account access do not confer merge or release authority.
4. Before reporting a change as landed, verify GitHub's merged PR state and
   record the PR URL, validated head, and merge commit (or remote ref for an
   explicitly approved direct push).

Maintainers enforce these rules with
[repository protection](docs/HARNESS.md#repository-protection).

### PR metadata

Run `scripts/pr-message.sh` before opening or editing a PR and use its emitted
scaffold:

- Title: `<type>: <summary>` (no `(scope)` parenthetical, no tool or generator
  prefixes, target `<= 72` characters).
- Body: pass only the text after `## PR Body` as the GitHub PR body, starting
  with a short paragraph beginning `This PR ...` that summarizes the problem
  and outcome without relying on issue links.
- Add brief bullets only for behavior, compatibility, review risk, or
  maintainer-visible workflow changes (avoid module-by-module implementation or
  test inventories).
- Keep local worktree names, write-scope notes, command transcripts, and routine
  validation logs out of the public body. Treat CI as the validation record,
  noting local checks only when they cover something CI cannot or when skipped
  checks change review risk.
- Put questions and extra coordination in PR comments rather than the body.

## Documentation

Write for someone using or changing the system, not following its development
diary. Developer-facing guides are documentation too.

- Describe current behavior, contracts, workflows, and limitations. Label
  planned work and historical measurements explicitly; never present them as
  guarantees.
- Use [docs/README.md](docs/README.md) to find a contract's owning guide. Link
  to it rather than duplicating explanations; prefer updating an existing guide
  over adding a PR-specific document.
- Prefer one main file per topic, with sections for usage, contracts, and gaps.
  Split only for an independent reading task or useful dated evidence; avoid
  both sprawl and enormous monoliths.
- Keep concise rationale and reproducible evidence that inform future decisions,
  including relevant versions and provenance. Omit trial-and-error history.
- Leave routine checkpoints, transcripts, and logs in commit/PR history or CI;
  promote durable decisions into the owning guide.
- When behavior changes, update the owning guide and links, and remove obsolete
  explanations. Shortening must not erase safety constraints or known
  limitations.

## Local Validation

Start with the [smallest useful check](docs/HARNESS.md#smallest-useful-check),
run `npm run check:docs` after documentation edits, and use
[browser checks](docs/HARNESS.md#browser-smoke) for UI changes. Keep
[generated outputs](docs/HARNESS.md#generated-artifacts) out of commits unless
explicitly requested.
