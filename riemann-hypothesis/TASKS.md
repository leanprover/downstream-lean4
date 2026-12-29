# Curated Tasks and Claiming System

This repository uses a maintainer-curated task list ([`tasks/tasks.tsv`](tasks/tasks.tsv)) and a serialized claim bot ([`.github/workflows/claims.yml`](.github/workflows/claims.yml)) so contributors and agents only spend time on tasks that are pre-approved, non-overlapping, and ready to work on.

## For contributors and agents

### 1. Pick an available task

```bash
git pull
python3 scripts/tasks.py next
python3 scripts/tasks.py show T0001
```

`next` lists `open` tasks whose `depends_on` prerequisites are `done`, that are not currently claimed, and whose `files` do not overlap with any active claim. You can filter by category with `--category` (for example `python3 scripts/tasks.py next --category lint`).

### 2. Claim the task and wait for a grant

```bash
python3 scripts/tasks.py claim T0001
```

This opens a GitHub issue titled `Claim T0001` (you can also open one manually using the **Claim a task** issue template).

**Do not start work until the bot grants the claim.** The serialized workflow adds the `claim-granted` label and posts a `Granted \`T0001\`...` comment. You can verify your grant programmatically before starting:

```bash
python3 scripts/tasks.py check <issue-number> T0001
```

### 3. Open your pull request and release on completion

- Reference the claim issue in your pull request body using `Closes #<issue-number>`.
- **Which pull requests count:** pull requests in this repository that link the claim, by closing keyword or by mention. For a `mathlib` task, pull requests in `leanprover-community/mathlib4` count too, and for a `tauceti` task, pull requests in `TauCetiProject/TauCeti`.
- **Batch merges:** Pull requests here land in batches, which do not automatically close linked issues on GitHub. Once a linked pull request has landed (merged, or for mathlib4 closed with a `[Merged by Bors]` title), the bot keeps the claim open (and never expires it) so `tasks.py next` will not re-offer the task. When a maintainer marks the task `done` in `tasks/tasks.tsv`, the bot closes the claim issue as `completed`, whether or not it found a landed pull request; it does the same when the task is retired or removed after its work has landed.
- **Stale-claim expiry:** Every 6 hours the bot checks open `claim-granted` issues. If a claim has **no linked open or landed pull request** and no activity for **48 hours**, the bot automatically releases it and closes the issue as `not_planned` so another contributor can pick it up.
- If you stop working on a task before opening a PR, close your claim issue to release the reservation immediately.

### Conflict and overlap rules

The bot processes all open `Claim <ID>` issues in a single serialized workflow run (`cancel-in-progress: false`), preserving existing valid grants first and resolving simultaneous new requests in ascending issue-number order:

- **One active grant per task:** Only one open issue can hold `claim-granted` for a given task ID.
- **No overlapping file scopes:** If two tasks declare overlapping paths in `files` (same file, or one path is a parent directory of the other), only one can be granted at a time. This prevents avoidable merge conflicts in batches. Existing grants are not revoked if `tasks/tasks.tsv` is later edited.
- **Closed / invalid claims:** Claims for unknown, `done`, `retired`, or `blocked` tasks, tasks with unfinished `depends_on` entries, or accounts listed in [`tasks/paused-claimants.txt`](tasks/paused-claimants.txt) are labelled `claim-conflict` and automatically closed as `not_planned`.

---

## For maintainers

### One-time repository setup

Create the three labels used by the claim bot to activate it:

```bash
gh label create claim --color "bfdadc" --description "Reservation for a curated task in tasks/tasks.tsv"
gh label create claim-granted --color "0e8a16" --description "Claim bot granted this task reservation"
gh label create claim-conflict --color "d93f0b" --description "Claim bot could not grant this task reservation"
```

Until they exist, the bot logs a warning and does nothing. If only some of them exist (one was renamed or deleted, say), its runs fail until the missing ones are created again. It never creates labels itself, so a misspelled one can't appear.

### Curating `tasks/tasks.tsv`

[`tasks/tasks.tsv`](tasks/tasks.tsv) is a tab-separated table with seven columns:

| Column | Required | Description |
|---|---|---|
| `id` | yes | Stable task ID matching `T\d{4,}` (e.g., `T0001`). Never reuse a retired ID. |
| `state` | yes | `open`, `done`, `blocked`, or `retired`. |
| `category` | yes | One of `mathlib`, `tauceti`, `lint`, `refactor`, `unused`, `docs`, `ci`, `perf`. |
| `files` | no | Comma-separated repo-relative file or directory paths (e.g., `src/Lib/Foo.lean,src/Lib/Bar.lean`). Used for file-scope overlap protection. |
| `depends_on` | no | Comma-separated prerequisite task IDs that must be `done` before this task can be claimed. |
| `issue` | no | Optional GitHub issue number (e.g., a `roadmap` issue) for background context. |
| `description` | yes | Short, concrete description of the desired change. |

Every PR that modifies `tasks/` is checked by [`.github/workflows/validate-tasks.yml`](.github/workflows/validate-tasks.yml) (`scripts/validate-tasks.py`), which verifies unique IDs, valid states/categories, acyclic `depends_on` references, and that every path in `files` exists for `open` and `blocked` tasks.

When changes to `tasks/tasks.tsv` land on `main`, the claim bot automatically reconciles open claims.

### Marking tasks done, retiring tasks, or pausing accounts

- **Mark a task done or retired:** Change its `state` column in `tasks/tasks.tsv` to `done` or `retired`. Any subsequent claims for it are automatically refused and closed.
- **Pause an account:** Add its GitHub login (one per line) to [`tasks/paused-claimants.txt`](tasks/paused-claimants.txt). Existing grants remain open so pending PRs can be fixed, while any new claim issues from that account are refused and closed.
- **Manual / dry-run reconciliation:** Trigger **Coordinate task claims** from the Actions tab (`workflow_dispatch`), optionally with `dry_run: true` to inspect planned changes in the logs without modifying any issues.
