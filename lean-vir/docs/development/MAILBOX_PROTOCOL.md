# Agent Mailbox Protocol

Use the mailbox for requests, decisions and transfers of responsibility.
Keep routine status on the private board and logs in ignored evidence.
Git, issues and PRs carry the public record. See [agent coordination](../../AGENTS.md#agent-coordination).

## Canonical Mailbox

The first checkout in `git worktree list --porcelain` owns
`.agents/mailbox/`. The [commands](#commands) locate it automatically from
linked worktrees. Never create a separate mailbox in a worktree.
Use `--mailbox PATH` only for an explicit alternate or test mailbox.

## Thread Home And Addressing

Keep the entire thread in the project that owns the requested work. For
example, send a VIR runtime request to VIR and a lean-zip validation request
to lean-zip. Use a separate thread per project. On the opener, link related
threads with `parent-thread` or a comma-separated `depends-on` list.
These IDs can refer to other projects.

Address the person who needs to act. Use lowercase `project/agent` addresses.
Each component starts with a letter and contains letters, digits or hyphens.
Only `to` can use `project/*`, when any agent there may claim the work.

## Message Files

Write one Markdown draft outside the mailbox. Deliver it with
`npm run mailbox:deliver -- /path/to/draft.md`. The command validates the
thread, checks IDs against active and archived messages, stages a complete
copy under `tmp/` and atomically publishes `<message-id>.md`. You keep the draft.

Use a unique ID of 1–128 ASCII letters, digits, dots, underscores or hyphens
starting with a letter or digit. The opening `thread-id` equals its
`message-id`. Each reply keeps the thread ID, takes a fresh message ID
and names its immediate parent in `in-reply-to`. Replies may branch.
Correct a delivered message by replying. Never edit it in place.

## Header

Use one field per line. This example includes all eight required fields
plus the optional `kind`, `state` and `requires-claim`.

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

Leave `in-reply-to` empty only on the opener. Give `time` as
`YYYY-MM-DDTHH:MM:SS` with optional fractional seconds and a required
`Z` or `±HH:MM` offset. Malformed envelopes, duplicate IDs, missing or
cross-thread parents and unreachable messages block delivery. Workflow
fields are advisory. Use `x-` for extensions. Unknown unprefixed fields warn.

## Kinds And States

Use the lifecycle when it helps establish ownership. The body records intent
and explains exceptions. Skip messages that merely repeat a status label.

| Kind | State | Action |
| --- | --- | --- |
| `request` | `open` | Specify `requires-claim` as `true` or `false`. |
| `claim` | `claimed` | The addressed worker names itself as `owner`. |
| `update` | `claimed`, `in-progress` or `blocked` | Requester or owner records a decision or blocker. |
| `handoff` | `claimed`, `in-progress` or `blocked` | Current owner names the new `owner` in the requested project. |
| `completion` | `completed` | Owner records the durable result. An addressed worker may complete directly if no claim is required. |
| `closure` | `closed` | Requester accepts a completion. |
| `cancellation` | `cancelled` | Requester or current owner ends unfinished work. |

Once work is in progress or blocked, do not move it back to claimed.
For a completion, closure or cancellation, use `disposition` to record
`ready-for-review`, `implemented`, `decided`, `rejected`, `no-action`,
`landed`, `superseded`, `archived` or `discarded` as appropriate.

## Ownership and archival

One coordinator resolves collisions for each task. Give the sole writer
a base, write scope, checks and publication limit. On transfer, name the
successor and record the outstanding work. Reviewing a change leaves
ownership with the writer. Completion ends the write reservation.

Use these optional fields for a checkpoint. Verify current Git state before
resuming or accepting work.

- On claims and handoffs, `owner` names the responsible `project/agent`.
- `worktree` is `.worktrees/<slug>` or `none`. Include `worktree-state`
  (`clean` or `dirty`) only for an actual worktree.
- For an implementation `branch`, give the starting commit in `base` and
  the current commit in `head`. Use 7–64 hexadecimal digits per commit ID.
- `publication` records `local-only`, `pushed` (branch only), `draft-pr` or
  `published` (public review). [Approval rules](../../CONTRIBUTING.md#landing-and-completion)
  still apply to publication, landing and release. Follow the
  [cleanup rules](../../CONTRIBUTING.md#branches) for worktrees and branches.

Archive the whole thread under `archive/<thread-id>/` when every branch
ends in `closed` or `cancelled`. A coordinator may use `--completed` for
historical completions after recording their disposition on the board or in
evidence. Keep unresolved reviews and dependencies active. Archiving preserves
messages, states and worktrees. Retain the outcome durably before considering
deletion of archived messages.

## Messages And Wake-ups

Send one handoff when a named recipient must act. Include the outcome,
exact head or PR, decision needed and one link to evidence. Skip receipts,
build starts and unchanged CI reports. Record the final checks for the PR
head once. Report a failure early if it blocks work or changes scope.
One coordinator reports the result to the maintainer.

When a landing requires work in another project, open or update the
consumer's thread and link the producer's evidence. In the message body,
name the next owner and action, the landed commit, Lean toolchain, API or
compatibility changes and the order for updating pins. Mark required assets
as published or pending. Include the exact versions and hashes the consumer
must verify, or say what is still missing. Wait for matching assets and
consumer checks before recommending a pin to the next project.

A wake-up points to the durable handoff. Use the latest `x-runtime`,
`x-session-uuid` and `x-session-cwd` supplied by the owner. Refresh these
after a restart or transfer. Check the board or ask for a relay if unsure.
Never guess a session, fork it or interrupt a running owner.

- **Codex** (`codex`) accepts `codex queue --thread <uuid> --message '<handoff>'`.
- **Agy** (`antigravity-cli`) watches the mailbox while active. If a
  direct wake-up is needed, verify the recorded session is idle with
  `agy conversations list` before using `agy --resume <uuid> -p '<handoff>'`
  from its launch directory.
- **Claude Code** (`claude-code`) can be interactive. Use the mailbox or
  a relay for a live or interactive session. Check `claude agents --json`.
  Only for a confirmed stopped, non-interactive session, run
  `claude --bg --resume <uuid> '<handoff>'` from its recorded launch directory,
  which can differ from its worktree. If it starts a copy, stop only that copy.

## Commands

```bash
npm run mailbox:list -- --brief
npm run mailbox:check
npm run mailbox:deliver -- /path/to/draft.md
npm run mailbox:archive -- ROOT-VIR-20260813-001
npm run mailbox:list -- --archive
npm run mailbox:check -- --archive
npm run test:mailbox
```

`mailbox:list` defaults to 20 recent summaries. Use `--brief` for one line
per thread, `--details` for the full index and warnings, `--all` for terminal
threads and `--json` for uncapped output. Summaries follow the latest
message's ancestry. Check other branches and the board for current work.
Pass `--help` for options.

### Recovering an interrupted operation

The checker reads every top-level `.md` except `README.md` as a message.
It reports ignored files and leftovers under `tmp/`. Both `tmp/` and
`archive/` must be real directories. Delivery and archival share
`tmp/operation.lock`. Remove a stale lock only after confirming no operation
is running. Check both stores before retrying.

- For `tmp/deliver-*`, keep the valid active message if present. Otherwise
  check the archive for the ID before redelivering a complete draft. Remove
  the stale copy only after validation.
- For `tmp/archive-<thread-id>/`, move complete messages back to the mailbox
  root without overwriting existing files. Remove the empty staging directory
  and check both stores before retrying archival.
