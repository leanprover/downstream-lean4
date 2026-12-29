#!/usr/bin/env python3
"""Reconcile mutually exclusive task claims from trusted main-branch code.

Features:
- Preserves existing valid grants first, then resolves new claims in ascending issue-number order.
- Enforces file-scope overlap protection: two tasks whose declared `files` overlap cannot be
  granted simultaneously.
- Enforces task dependency gating (`depends_on` must all be `done`).
- Keeps a claim open once a linked PR has landed, and closes it as completed when `tasks.tsv`
  marks the task done (or retires or removes it after the work landed).
- Automatically expires stale `claim-granted` issues that have no linked open or landed PR and no
  activity for `--stale-hours` (default: 48 hours), releasing the task back to the pool.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
import importlib.util
from pathlib import Path
import re

SCRIPTS = Path(__file__).resolve().parent
DEFAULT_STALE_HOURS = 48

GRANT_RE = re.compile(r"^Granted `(T\d{4,})`\.")
RELEASE_RE = re.compile(r"^Released `(T\d{4,})`\.")
# A pull request in one of these repositories counts only for a task of the matching category.
CATEGORY_REPOS = {
    "mathlib": "leanprover-community/mathlib4",
    "tauceti": "TauCetiProject/TauCeti",
}


def _load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


tasks_mod = _load("rh_tasks_grants", "tasks.py")


def parse_timestamp(raw: str | None) -> datetime | None:
    if not raw:
        return None
    return datetime.fromisoformat(raw.replace("Z", "+00:00"))


def relevant_prs(refs: list[str], task: dict | None) -> list[str]:
    """The pull requests that count for a task: those in this repository (`#N`), and those in the
    upstream repository of a `mathlib` or `tauceti` task. All count for a task no longer listed."""
    if task is None:
        return list(refs)
    upstream = CATEGORY_REPOS.get(task["category"], "").casefold()
    return [ref for ref in refs if ref.startswith("#") or (upstream and ref.casefold().startswith(upstream + "#"))]


def prior_decisions(issues: list[dict], comments_by_issue: dict[int, list[dict]]):
    """Extract existing bot grants, conflict notifications, and activity timestamps."""
    labels_by_num = {
        issue["number"]: {label["name"] for label in issue["labels"]}
        for issue in issues
    }
    prior: dict[int, str] = {}
    grant_times: dict[int, datetime] = {}
    last_human_times: dict[int, datetime] = {}
    conflicts: set[int] = set()

    for issue in issues:
        number = issue["number"]
        comments = sorted(comments_by_issue.get(number, ()), key=lambda c: c["id"])
        for comment in comments:
            ts = parse_timestamp(comment.get("created_at"))
            if comment.get("is_bot"):
                body = comment["body"]
                grant = GRANT_RE.match(body)
                if grant:
                    if "claim-granted" in labels_by_num[number]:
                        prior[number] = grant[1]
                        if ts is not None:
                            grant_times[number] = ts
                    conflicts.discard(number)
                elif body.startswith("No grant."):
                    conflicts.add(number)
                elif RELEASE_RE.match(body):
                    prior.pop(number, None)
                    conflicts.discard(number)
            else:
                if ts is not None:
                    prev = last_human_times.get(number)
                    if prev is None or ts > prev:
                        last_human_times[number] = ts

    return prior, grant_times, last_human_times, conflicts


def reconcile(
    tasks: list[dict],
    issues: list[dict],
    comments_by_issue: dict[int, list[dict]],
    paused: set[str],
    mutate,
    *,
    now: datetime | None = None,
    stale_hours: int | None = DEFAULT_STALE_HOURS,
) -> None:
    """Plan and emit mutations for all open claim issues."""
    now = now or datetime.now(timezone.utc)
    by_id = {task["id"]: task for task in tasks}
    prior, grant_times, last_human_times, conflicts = prior_decisions(issues, comments_by_issue)

    # Step 1: Close granted claims whose work is finished, and expire stale granted claims that
    # have no linked open or landed PR and no recent activity.
    closed_in_step1: set[int] = set()
    cutoff = timedelta(hours=stale_hours) if (stale_hours is not None and stale_hours > 0) else None
    for issue in sorted(issues, key=lambda z: z["number"]):
        number = issue["number"]
        labels = {label["name"] for label in issue["labels"]}
        match = tasks_mod.CLAIM_TITLE_RE.fullmatch(issue["title"])
        target = match[1] if match else ""
        if prior.get(number) != target or "claim-granted" not in labels:
            continue

        task = by_id.get(target)
        state = task["state"] if task is not None else None
        landed = relevant_prs(issue.get("landed_prs") or [], task)
        # A PR here lands in a batch, which does not close the claim issue. The claim stays open,
        # so that tasks.py next does not offer the task again, until tasks.tsv marks the task
        # done, or retires or removes it after its work has landed.
        if state == "done" or (landed and state in ("retired", None)):
            closed_in_step1.add(number)
            listed = "no longer lists it" if task is None else f"marks it `{state}`"
            note = f" (landed: {', '.join(landed)})" if landed else ""
            mutate(
                f"/issues/{number}/comments",
                "POST",
                {"body": f"Completed `{target}`{note}. Closing this claim now that `tasks/tasks.tsv` {listed}."},
            )
            mutate(f"/issues/{number}", "PATCH", {"state": "closed", "state_reason": "completed"})
            continue

        if landed or relevant_prs(issue.get("open_prs") or [], task) or cutoff is None:
            continue

        candidates = [
            ts for ts in (
                grant_times.get(number),
                last_human_times.get(number),
                parse_timestamp(issue.get("created_at")),
            )
            if ts is not None
        ]
        if not candidates:
            continue
        if now - max(candidates) >= cutoff:
            closed_in_step1.add(number)
            mutate(f"/issues/{number}/labels/claim-granted", "DELETE")
            if "claim" not in labels:
                mutate(f"/issues/{number}/labels", "POST", {"labels": ["claim"]})
            mutate(
                f"/issues/{number}/comments",
                "POST",
                {
                    "body": (
                        f"Released `{target}`. This claim had no linked open pull request or "
                        f"activity for {stale_hours} hours, so it has been closed to make the "
                        "task available again."
                    )
                },
            )
            mutate(f"/issues/{number}", "PATCH", {"state": "closed", "state_reason": "not_planned"})

    # Step 2: Resolve remaining claim issues, preserving existing valid grants first,
    # then breaking ties deterministically by ascending issue number.
    remaining = [issue for issue in issues if issue["number"] not in closed_in_step1]
    ordered = sorted(
        remaining,
        key=lambda z: (
            prior.get(z["number"]) != z["title"].removeprefix("Claim "),
            z["number"],
        ),
    )

    taken_tasks: set[str] = set()
    taken_files: list[tuple[str, int, list[str]]] = []
    planned: list[tuple[int, set[str], str, str, str, bool]] = []

    for issue in ordered:
        number = issue["number"]
        labels = {label["name"] for label in issue["labels"]}
        match = tasks_mod.CLAIM_TITLE_RE.fullmatch(issue["title"])
        if not match and not labels.intersection({"claim", "claim-granted", "claim-conflict"}):
            continue

        target = match[1] if match else ""
        task = by_id.get(target)
        existing_grant = bool(target) and prior.get(number) == target
        login = ((issue.get("user") or {}).get("login") or "").lower()

        conflict_reason = ""
        should_close = False

        if not match or (task is None and not existing_grant):
            conflict_reason = (
                "No grant. The title must match `Claim T0001` for a task listed in `tasks/tasks.tsv`. "
                "This issue is closed. Run `python3 scripts/tasks.py next` to pick an open task."
            )
            should_close = True
        elif not existing_grant and login in paused:
            conflict_reason = (
                "No grant. New claims from this account are paused in `tasks/paused-claimants.txt`. "
                "Existing grants remain open so pending pull requests can be finished. This issue is closed."
            )
            should_close = True
        elif not existing_grant and task["state"] in ("done", "retired"):
            conflict_reason = (
                f"No grant. Task `{target}` is already `{task['state']}` in `tasks/tasks.tsv`. "
                "This issue is closed. Run `git pull` before `python3 scripts/tasks.py next`."
            )
            should_close = True
        elif not existing_grant and task["state"] == "blocked":
            conflict_reason = (
                f"No grant. Task `{target}` is currently `blocked` in `tasks/tasks.tsv`. "
                "This issue is closed. Choose another task with `python3 scripts/tasks.py next`."
            )
            should_close = True
        elif not existing_grant and (unmet := tasks_mod.unmet_dependencies(task, by_id)):
            dep_list = ", ".join(f"`{dep}`" for dep in unmet)
            conflict_reason = (
                f"No grant. Task `{target}` depends on unfinished task(s): {dep_list}. "
                "This issue is closed. Choose a ready task with `python3 scripts/tasks.py next`."
            )
            should_close = True
        elif target in taken_tasks:
            conflict_reason = (
                f"No grant. Task `{target}` is already claimed by another open reservation. "
                "Close this issue and choose another open task with `python3 scripts/tasks.py next`."
            )
        elif not existing_grant and task is not None and task["files"]:
            file_clash = None
            for other_id, other_num, other_files in taken_files:
                overlap = tasks_mod.files_overlap(task["files"], other_files)
                if overlap is not None:
                    file_clash = (other_id, other_num, overlap[0], overlap[1])
                    break
            if file_clash is not None:
                other_id, other_num, path_a, path_b = file_clash
                conflict_reason = (
                    f"No grant. Task `{target}` overlaps file scope with active claim `{other_id}` "
                    f"(#{other_num}: `{path_a}` overlaps `{path_b}`). "
                    "Close this issue or wait until that claim finishes, or pick a non-overlapping task "
                    "with `python3 scripts/tasks.py next`."
                )

        if not conflict_reason:
            taken_tasks.add(target)
            if task is not None and task["files"]:
                taken_files.append((target, number, task["files"]))
            planned.append((number, labels, target, "claim-granted", "", False))
        else:
            planned.append((number, labels, target, "claim-conflict", conflict_reason, should_close))

    # Remove superseded labels before adding new ones so an issue never carries both.
    for number, labels, target, desired, reason, should_close in planned:
        other = "claim-conflict" if desired == "claim-granted" else "claim-granted"
        if other in labels:
            mutate(f"/issues/{number}/labels/{other}", "DELETE")

    for number, labels, target, desired, reason, should_close in planned:
        if desired not in labels or "claim" not in labels:
            mutate(f"/issues/{number}/labels", "POST", {"labels": ["claim", desired]})
        if desired == "claim-granted" and (desired not in labels or prior.get(number) != target):
            mutate(
                f"/issues/{number}/comments",
                "POST",
                {
                    "body": (
                        f"Granted `{target}`. Begin this task and link your pull request with "
                        f"`Closes #{number}` (or close this issue to release the reservation). "
                        f"Claims without a linked open pull request expire after {stale_hours} hours of inactivity."
                        if stale_hours
                        else f"Granted `{target}`. Begin this task and link your pull request with "
                        f"`Closes #{number}` (or close this issue to release the reservation)."
                    )
                },
            )
        elif desired == "claim-conflict" and (desired not in labels or number not in conflicts):
            mutate(f"/issues/{number}/comments", "POST", {"body": reason})
        if should_close and desired == "claim-conflict":
            mutate(f"/issues/{number}", "PATCH", {"state": "closed", "state_reason": "not_planned"})


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=Path, default=tasks_mod.DEFAULT_TASKS_PATH)
    parser.add_argument("--paused", type=Path, default=tasks_mod.DEFAULT_PAUSED_PATH)
    parser.add_argument("--stale-hours", type=int, default=DEFAULT_STALE_HOURS)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    graphql = _load("rh_claims_graphql", "claims-graphql.py")
    tasks = tasks_mod.load_tasks(args.tasks)
    paused = tasks_mod.load_paused(args.paused)

    def planner(*, issues, comments_by_issue, mutate):
        reconcile(
            tasks=tasks,
            issues=issues,
            comments_by_issue=comments_by_issue,
            paused=paused,
            mutate=mutate,
            stale_hours=args.stale_hours,
        )

    graphql.run_reconcile(planner, dry_run=args.dry_run)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
