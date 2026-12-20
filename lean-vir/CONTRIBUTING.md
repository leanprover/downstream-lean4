# Contributing

Lean VIR is a proof of concept with a defined [support scope](docs/SUPPORT.md)
and experimental integrations. The review workflow should stay predictable:
small branches, clear public PR text, and the smallest relevant local check
before asking CI to do the rest.

Review against the [supported-input assumptions](docs/development/REVIEW_ASSUMPTIONS.md):
cooperative users following documented workflows, trusted generated artifacts,
and explicit producer/consumer contracts. Do not infer an adversarial admission
or Lean kernel-soundness guarantee from artifact validation.

## API changes

Maintain the current API and artifact contracts without legacy or backward
compatibility layers. When replacing an interface, remove the retired code,
aliases and fallback paths; update repository callers, documentation and tests
together. A previously documented API alone is not a reason to retain it.
Keep checks that enforce the current contract and implementations required by
current supported hosts. Applications must refresh their build and deployed
assets together; see [matching runtime assets](docs/guides/JS_API.md#matching-runtime-assets).

For each new required input, explain who produces it, how a public caller obtains
it, and where ownership transfers. Examples should work through that producer's
ordinary workflow. Derive test expectations from the documented contract or an
independent oracle; a round trip or agreement with the same implementation only
checks internal consistency. Distinguish modeled boundaries from real execution.

## Branches

- Use `feat/<slug>` for user-facing or architectural changes.
- Use `fix/<slug>` for bug fixes.
- Use `docs/<slug>` for documentation-only work.
- Use `chore/<slug>` for maintenance and cleanup.
- Use `wip/<slug>` only for local exploratory branches that are not ready for
  review.

Prefer short, descriptive slugs. The repository has no tracked branch-policy
registry; see [backports](docs/HARNESS.md#backports) for the maintenance target
and workflow.

## Worktrees

For multi-step implementation work, prefer one linked worktree per task.
For example, start a browser events feature from `main` with

```bash
git worktree add -b feat/browser-events .worktrees/browser-events main
```

Use the root checkout as a stable base for syncing branches, seeding
worktrees, and inspecting shared generated artifacts. Keep local worktree state
under `.worktrees/`; it is ignored by Git.

Worktree removal and branch deletion require explicit maintainer approval.
“Merge and clean up #N” covers that PR's worktree and branch once merged.
“Merge #N” leaves both in place. Before cleanup, check for dirty work,
commit reachability and outstanding remote or PR work.

## Agent Coordination

Use the [coordination rules](AGENTS.md#agent-coordination) and the primary
checkout's private workboard when present. Follow the
[mailbox protocol](docs/development/MAILBOX_PROTOCOL.md) for cross-project
requests, ownership transfers and decisions. A reviewer can inspect any
lane without taking over its files.

## Commits

Describe user-visible changes in the PR and update the owning guide.
Record user-visible changes under `unreleased` in [CHANGES.md](CHANGES.md)
with a component and PR reference. At release time, reconcile entries with
the changes shipping under the matching Lean version heading.
The [release script](scripts/publish-sdk-release.sh)
requests generated notes when creating a release.

Prefer concise imperative subjects in the form:

```text
type: summary
```

Examples:

- `feat: add host callback fixture package`
- `fix: preserve callback cleanup on package reload`
- `docs: document browser smoke setup`

Keep the first line tight enough for `git log --oneline`. Avoid generic
subjects such as `update files` or `misc cleanup`.

## Pull Requests

Development targets `main`. Selected fixes may also target the single
maintenance line; see [backports](docs/HARNESS.md#backports) for the current
target, provenance, PR links and validation workflow.

### Landing and completion

Use a PR for every repository change, including documentation and
maintenance fixes. A direct push to `main` or a maintenance branch requires
an explicit maintainer exception for that change.

1. Keep implementation and review local until the maintainer requests a PR,
   publication or landing. A PR request covers the branch push and PR creation.
   A request to prepare changes or continue toward landing alone grants no
   publication or merge authority.
2. Assign one executor per operation. Complete the selected review, verify
   the current base and head, and verify the applicable CI checks pass on
   that head. Recheck after a rebase or a change to the integration order.
3. Present the PR and head or exact release and asset scope, validation
   and remaining risks. Wait for the maintainer's explicit final approval
   in conversation or on the PR before merging or publishing a release or
   asset. Record its source and ask again after material changes. Green CI,
   agent review, mailbox completion and access to a maintainer account
   confer no approval.

Before reporting source changes as landed, verify GitHub's merged PR state and
record the PR URL, validated head and merge commit in the task's completion
evidence. A local review checkpoint or green CI establishes readiness while the
PR is still open. For an explicitly requested direct push, record the maintainer
instruction, target branch and landed commit instead, and verify the remote ref.
Investigation and local preparation tasks can finish without claiming a landing.

Maintainers configure [repository protection](docs/HARNESS.md#repository-protection)
separately to enforce this workflow on GitHub.

### PR metadata

Before opening or editing a PR, run:

```bash
scripts/pr-message.sh
```

Use the emitted title/body scaffold as the public PR metadata.

Guidelines:

- Use the commit convention for the PR title: `<type>: <subject>`.
- Start the PR body with a short paragraph beginning `This PR ...`.
- Summarize the problem and useful outcome in the body itself; issue links are
  not a substitute.
- Add a few bullets only for behavior, compatibility, review risk, or
  maintainer-visible workflow changes.
- Keep local worktree names, write-scope notes, command transcripts, and
  routine validation logs out of the public body.
- Do not add generator or tool prefixes such as `[codex]` to the title.
- Treat CI as the validation record. Mention local checks only when they cover
  something CI cannot show or when skipped checks change review risk.
- Put questions and extra coordination in PR comments rather than the PR
  description.

## Documentation

Write for someone using or changing the system, not following its development
diary. Developer-facing guides are documentation too.

- Describe current behavior, contracts, workflows and limitations. Label planned
  work and historical measurements explicitly; do not present them as guarantees.
- Use the [documentation map](docs/README.md) to find a contract's owning guide.
  Link to that guide elsewhere rather than duplicating its explanation; prefer
  updating it to adding a PR-specific document.
- Prefer one main file per topic, with sections for usage, contracts and gaps.
  An audit, implementation note or roadmap is not by itself a separate topic.
  Split only for an independent reading task or useful dated evidence; do not
  turn consolidation into an enormous manual.
- Keep concise rationale and reproducible evidence that inform future decisions,
  including relevant versions and provenance. Omit the sequence of attempts when
  it adds no lasting explanation.
- Leave routine checkpoints, command transcripts and test logs in commit/PR
  history or CI; use the local mailbox for agent coordination. Promote durable
  decisions into the owning guide rather than leaving them only in local notes.
- When behavior changes, update that guide and its links, and remove obsolete
  explanations. Shortening must not erase safety constraints or known limitations.

## Local Validation

Start with the [smallest useful check](docs/HARNESS.md#smallest-useful-check).
Use [browser checks](docs/HARNESS.md#browser-smoke) for UI changes.
Keep [generated outputs](docs/HARNESS.md#generated-artifacts) out of commits
unless the maintainer explicitly requests a tracked artifact.
