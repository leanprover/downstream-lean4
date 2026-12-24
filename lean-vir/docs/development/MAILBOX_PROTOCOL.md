# Agent Mailbox Protocol

Use the mailbox for cross-agent requests, decisions, and handoffs. Keep routine
status on the private board and public history in Git, issues, and PRs
([AGENTS.md](../../AGENTS.md#agent-coordination)).

## Canonical mailbox and addressing

- **Home:** The primary checkout (first entry in `git worktree list --porcelain`)
  owns `.agents/mailbox/`. Commands locate it automatically from linked
  worktrees; never create a mailbox inside a worktree (`--mailbox PATH` is for
  tests/overrides only).
- **Thread home:** Keep each thread in the project owning the requested work;
  link cross-project threads on the opener with `parent-thread` or
  `depends-on`.
- **Addresses:** Lowercase `project/agent` (each part starts with a letter and
  uses letters, digits, or hyphens). Only `to` may use `project/*`.

## Message files and header

Write a Markdown draft outside the mailbox and deliver it with
`npm run mailbox:deliver -- /path/to/draft.md` (validates thread/IDs, stages
under `tmp/`, and atomically publishes `<message-id>.md`). IDs are 1–128 ASCII
`[A-Za-z0-9._-]` starting with a letter or digit. The opener sets
`thread-id == message-id` and empty `in-reply-to`; replies set `in-reply-to` to
their immediate parent. Never edit a delivered message in place—reply instead.

Example with all eight required fields plus optional `kind`, `state`, and
`requires-claim`:

```markdown
---
protocol: agent-mailbox/v1
message-id: ROOT-VIR-20260813-001
thread-id: ROOT-VIR-20260813-001
in-reply-to:
time: 2026-08-13T14:30:00+02:00
from: lean-zip/root
to: vir/*
kind: request
state: open
requires-claim: true
subject: persist interpreted constants across calls
---

Reproduce the repeated-call failure with the attached fixture.
Verify both calls return the same value and keep the result local.
```

`time` requires `YYYY-MM-DDTHH:MM:SS[.frac](Z|±HH:MM)`. Malformed envelopes,
duplicate IDs, missing/cross-thread parents, and unreachable messages fail
delivery. Use `x-` for extension fields (unknown unprefixed fields warn).

## Kinds and states

| Kind | State | Action |
| --- | --- | --- |
| `request` | `open` | Set `requires-claim: true\|false`. |
| `claim` | `claimed` | Addressed worker sets `owner`. |
| `update` | `claimed`, `in-progress`, `blocked` | Record a decision or blocker. |
| `handoff` | `claimed`, `in-progress`, `blocked` | Current owner names new `owner`. |
| `completion` | `completed` | Owner records durable result (direct if no claim required). |
| `closure` | `closed` | Requester accepts completion. |
| `cancellation` | `cancelled` | Requester or owner ends unfinished work. |

Do not move `in-progress`/`blocked` back to `claimed`. On terminal messages,
set `disposition` (`ready-for-review`, `implemented`, `decided`, `rejected`,
`no-action`, `landed`, `superseded`, `archived`, or `discarded`).

## Ownership, handoffs, and archival

- **Checkpoints:** Optionally record `owner`, `worktree` (`.worktrees/<slug>`
  or `none`), `worktree-state` (`clean`|`dirty`), `branch`, `base`/`head`
  (7–64 hex), and `publication` (`local-only`|`pushed`|`draft-pr`|`published`).
  Verify actual Git state before resuming or accepting a handoff.
  Follow [approval rules](../../CONTRIBUTING.md#landing-and-completion) and
  [worktree/branch cleanup rules](../../CONTRIBUTING.md#worktrees).
- **Handoffs:** Send one handoff when action is needed (outcome, exact head/PR,
  decision needed, one evidence link). For cross-project landings, include the
  next owner, landed commit, Lean toolchain, compatibility/API changes, pin
  order, and published vs pending assets/hashes.
- **Wake-ups:** Point wake-ups to the durable handoff using the owner's latest
  `x-runtime`, `x-session-uuid`, and `x-session-cwd`. Never guess, fork, or
  interrupt a live interactive session—check session state or ask for a relay.
- **Archival:** Archive a thread under `archive/<thread-id>/` once every branch
  is `closed` or `cancelled` (`--completed` for recorded historical
  completions). Keep unresolved reviews active; archival preserves messages and
  worktrees.

## Commands and recovery

```bash
npm run mailbox:list -- --brief          # --details, --all, --json, --archive
npm run mailbox:check                    # --archive
npm run mailbox:deliver -- /path/to/draft.md
npm run mailbox:archive -- ROOT-VIR-20260813-001
npm run test:mailbox
```

Delivery and archival share `tmp/operation.lock` (both `tmp/` and `archive/`
must be real directories). After an interrupted run, remove a stale lock only
after confirming no operation is active, inspect both active and archived
stores before redelivering `tmp/deliver-*`, and move complete messages back
from `tmp/archive-<thread-id>/` without overwriting existing files before
retrying archival.
