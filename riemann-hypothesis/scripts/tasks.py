#!/usr/bin/env python3
"""Inspect, filter, claim, and verify curated tasks in tasks/tasks.tsv.

Usage:
  python3 scripts/tasks.py next [--category CAT] [--limit N]
  python3 scripts/tasks.py show T0001
  python3 scripts/tasks.py claim T0001
  python3 scripts/tasks.py check <issue-number> [T0001]
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path, PurePosixPath
import re
from shutil import which
import subprocess
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_TASKS_PATH = ROOT / "tasks" / "tasks.tsv"
DEFAULT_PAUSED_PATH = ROOT / "tasks" / "paused-claimants.txt"
DEFAULT_REPO = "leanprover-community/riemann-hypothesis"

COLUMNS = ("id", "state", "category", "files", "depends_on", "issue", "description")
VALID_STATES = ("open", "done", "blocked", "retired")
VALID_CATEGORIES = ("mathlib", "tauceti", "lint", "refactor", "unused", "docs", "ci", "perf")

TASK_ID_RE = re.compile(r"^T\d{4,}$")
CLAIM_TITLE_RE = re.compile(r"^Claim (T\d{4,})$")


def normalize_path(raw: str) -> str:
    """Normalize a repository-relative POSIX path without resolving symlinks."""
    cleaned = raw.strip().replace("\\", "/")
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    cleaned = cleaned.rstrip("/")
    if not cleaned:
        return ""
    return str(PurePosixPath(cleaned))


def split_csv_field(raw: str) -> list[str]:
    if not raw or not raw.strip():
        return []
    return [part.strip() for part in raw.split(",") if part.strip()]


def paths_overlap(path_a: str, path_b: str) -> bool:
    """Return True if two repo-relative paths are identical or one contains the other."""
    a = normalize_path(path_a)
    b = normalize_path(path_b)
    if not a or not b:
        return False
    return a == b or b.startswith(a + "/") or a.startswith(b + "/")


def files_overlap(files_a: list[str], files_b: list[str]) -> tuple[str, str] | None:
    """Return the first overlapping (path_a, path_b) pair, or None if disjoint."""
    for a in files_a:
        for b in files_b:
            if paths_overlap(a, b):
                return (normalize_path(a), normalize_path(b))
    return None


def load_tasks(path: Path | None = None) -> list[dict]:
    """Load curated tasks from tasks/tasks.tsv."""
    path = Path(path) if path is not None else DEFAULT_TASKS_PATH
    if not path.is_file():
        return []
    tasks = []
    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        for row in reader:
            if not row or not (row.get("id") or "").strip():
                continue
            tasks.append({
                "id": row["id"].strip(),
                "state": (row.get("state") or "").strip(),
                "category": (row.get("category") or "").strip(),
                "files": [normalize_path(p) for p in split_csv_field(row.get("files") or "")],
                "depends_on": split_csv_field(row.get("depends_on") or ""),
                "issue": (row.get("issue") or "").strip(),
                "description": (row.get("description") or "").strip(),
            })
    return tasks


def load_paused(path: Path | None = None) -> set[str]:
    """GitHub logins (lowercased) whose new claims receive no grant; '#' starts a comment."""
    path = Path(path) if path is not None else DEFAULT_PAUSED_PATH
    if not path.is_file():
        return set()
    return {
        line.split("#", 1)[0].strip().lower()
        for line in path.read_text(encoding="utf-8").splitlines()
    } - {""}


def unmet_dependencies(task: dict, by_id: dict[str, dict]) -> list[str]:
    """Return prerequisite task IDs that are not yet in state 'done'."""
    unmet = []
    for dep in task["depends_on"]:
        target = by_id.get(dep)
        if target is None or target["state"] != "done":
            unmet.append(dep)
    return unmet


def dependencies_satisfied(task: dict, by_id: dict[str, dict]) -> bool:
    return not unmet_dependencies(task, by_id)


def authenticated_gh() -> str | None:
    cli = which("gh")
    if cli and subprocess.run(
        [cli, "auth", "token", "--hostname", "github.com"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    ).returncode == 0:
        return cli
    return None


def open_claim_issues(repo: str = DEFAULT_REPO) -> list[dict]:
    """Return open Claim issues as [{'number': int, 'task_id': str, 'labels': list[str]}]."""
    cli = authenticated_gh()
    issues = []
    if cli:
        owner, name = repo.split("/", 1)
        query = """
        query($owner: String!, $name: String!, $endCursor: String) {
          repository(owner: $owner, name: $name) {
            issues(states: OPEN, first: 100, after: $endCursor) {
              nodes { number title labels(first: 20) { nodes { name } } }
              pageInfo { hasNextPage endCursor }
            }
          }
        }
        """
        raw = subprocess.check_output(
            [
                cli, "api", "graphql", "--hostname", "github.com", "--paginate", "--slurp",
                "-f", f"owner={owner}", "-f", f"name={name}", "-f", f"query={query}",
            ],
            text=True,
        )
        for page in json.loads(raw):
            for node in page["data"]["repository"]["issues"]["nodes"]:
                match = CLAIM_TITLE_RE.fullmatch(node["title"])
                if match:
                    issues.append({
                        "number": node["number"],
                        "task_id": match[1],
                        "labels": [label["name"] for label in node["labels"]["nodes"]],
                    })
        return issues

    url = f"https://api.github.com/repos/{repo}/issues?state=open&per_page=100"
    while url:
        request = urllib.request.Request(url, headers={"User-Agent": "rh-task-claims"})
        with urllib.request.urlopen(request, timeout=25) as response:
            for item in json.load(response):
                if "pull_request" in item:
                    continue
                match = CLAIM_TITLE_RE.fullmatch(item["title"])
                if match:
                    issues.append({
                        "number": item["number"],
                        "task_id": match[1],
                        "labels": [label["name"] for label in item.get("labels", [])],
                    })
            link = response.headers.get("Link", "")
            nxt = re.search(r'<([^>]+)>; rel="next"', link)
            url = nxt[1] if nxt else None
    return issues


def active_claim_map(claim_issues: list[dict]) -> dict[str, list[int]]:
    """Map task IDs to open claim issue numbers (excluding already-conflicted claims)."""
    active: dict[str, list[int]] = {}
    for issue in claim_issues:
        if "claim-conflict" in issue["labels"]:
            continue
        active.setdefault(issue["task_id"], []).append(issue["number"])
    return active


def available_tasks(
    tasks: list[dict],
    active_claims: dict[str, list[int]],
    *,
    category: str | None = None,
) -> list[dict]:
    """Filter to open tasks whose dependencies are done and whose ID/files are unclaimed."""
    by_id = {task["id"]: task for task in tasks}
    busy_files: list[str] = []
    for task_id in active_claims:
        claimed = by_id.get(task_id)
        if claimed:
            busy_files.extend(claimed["files"])

    ready = []
    for task in tasks:
        if task["state"] != "open":
            continue
        if category and task["category"] != category:
            continue
        if task["id"] in active_claims:
            continue
        if not dependencies_satisfied(task, by_id):
            continue
        if task["files"] and files_overlap(task["files"], busy_files):
            continue
        ready.append(task)
    return ready


def check_grant(issue_number: int, expected_task: str | None = None, repo: str = DEFAULT_REPO) -> tuple[str, str]:
    """Verify via gh that issue_number is an open claim-granted reservation for the current user."""
    cli = authenticated_gh()
    if not cli:
        raise ValueError("An authenticated `gh` CLI is required to verify a grant.")
    owner = json.loads(subprocess.check_output([cli, "api", "user"], text=True))["login"]
    route = f"repos/{repo}/issues/{issue_number}"
    issue = json.loads(subprocess.check_output([cli, "api", route], text=True))
    match = CLAIM_TITLE_RE.fullmatch(issue["title"])
    if (
        "pull_request" in issue
        or issue["state"] != "open"
        or not match
        or issue["user"]["login"].casefold() != owner.casefold()
        or not any(label["name"] == "claim-granted" for label in issue["labels"])
    ):
        raise ValueError(f"Issue #{issue_number} is not an open `claim-granted` reservation for @{owner}.")

    task_id = match[1]
    if expected_task and task_id != expected_task:
        raise ValueError(f"Issue #{issue_number} is for {task_id}, not {expected_task}.")

    pages = json.loads(subprocess.check_output(
        [cli, "api", "--paginate", "--slurp", f"{route}/comments?per_page=100"],
        text=True,
    ))
    prefix = f"Granted `{task_id}`."
    comments = [c for page in pages for c in page]
    if not any(
        c["user"]["login"] == "github-actions[bot]" and c["body"].startswith(prefix)
        for c in comments
    ):
        raise ValueError(f"Issue #{issue_number} is missing the bot grant comment for {task_id}.")
    return task_id, owner


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", default=DEFAULT_REPO, help="GitHub repository (owner/name)")
    parser.add_argument("--tasks", type=Path, default=DEFAULT_TASKS_PATH, help="Path to tasks.tsv")
    sub = parser.add_subparsers(dest="command", required=True)

    nxt = sub.add_parser("next", help="List available open tasks")
    nxt.add_argument("--category", choices=VALID_CATEGORIES)
    nxt.add_argument("--limit", type=int, default=20)
    nxt.add_argument("--offline", action="store_true", help="Skip live GitHub claim lookup")

    show = sub.add_parser("show", help="Show details for one task")
    show.add_argument("task_id")
    show.add_argument("--offline", action="store_true", help="Skip live GitHub claim lookup")

    claim = sub.add_parser("claim", help="Open a Claim issue for a task")
    claim.add_argument("task_id")

    chk = sub.add_parser("check", help="Verify an open claim-granted issue before starting work")
    chk.add_argument("issue", type=int)
    chk.add_argument("task_id", nargs="?")

    args = parser.parse_args(argv)
    tasks = load_tasks(args.tasks)
    by_id = {task["id"]: task for task in tasks}

    if args.command == "next":
        active = {} if args.offline else active_claim_map(open_claim_issues(args.repo))
        ready = available_tasks(tasks, active, category=args.category)
        if not ready:
            print("No available open tasks.")
            return 0
        for task in ready[: args.limit]:
            files = ",".join(task["files"]) if task["files"] else "-"
            print(f"{task['id']}\t{task['category']}\t{files}\t{task['description']}")
        return 0

    if args.command == "show":
        task = by_id.get(args.task_id)
        if task is None:
            raise SystemExit(f"Unknown task ID: {args.task_id}")
        active = {} if args.offline else active_claim_map(open_claim_issues(args.repo))
        print(f"ID:          {task['id']}")
        print(f"State:       {task['state']}")
        print(f"Category:    {task['category']}")
        print(f"Files:       {', '.join(task['files']) or '(none)'}")
        print(f"Depends on:  {', '.join(task['depends_on']) or '(none)'}")
        unmet = unmet_dependencies(task, by_id)
        if unmet:
            print(f"Unmet deps:  {', '.join(unmet)}")
        print(f"Issue:       {'#' + task['issue'] if task['issue'] else '(none)'}")
        print(f"Description: {task['description']}")
        if not args.offline:
            claims = active.get(task["id"], [])
            print(f"Claims:      {', '.join(f'#{n}' for n in claims) if claims else '(none)'}")
        return 0

    if args.command == "claim":
        task = by_id.get(args.task_id)
        if task is None:
            raise SystemExit(f"Unknown task ID: {args.task_id}")
        if task["state"] != "open":
            raise SystemExit(f"Task {task['id']} is not open (state: {task['state']}).")
        unmet = unmet_dependencies(task, by_id)
        if unmet:
            raise SystemExit(f"Task {task['id']} has unfinished dependencies: {', '.join(unmet)}.")
        cli = authenticated_gh()
        if not cli:
            raise SystemExit("An authenticated `gh` CLI is required to open a claim issue.")
        active = active_claim_map(open_claim_issues(args.repo))
        if task["id"] in active:
            nums = ", ".join(f"#{n}" for n in active[task["id"]])
            raise SystemExit(f"Task {task['id']} already has an open claim ({nums}).")
        for other_id, nums in active.items():
            other = by_id.get(other_id)
            if other and task["files"] and (overlap := files_overlap(task["files"], other["files"])):
                raise SystemExit(
                    f"Task {task['id']} overlaps file scope with active claim {other_id} "
                    f"(#{nums[0]}): {overlap[0]} <-> {overlap[1]}."
                )
        body = (
            f"Claiming `{task['id']}` ({task['category']}): {task['description']}\n\n"
            "Waiting for `claim-granted` before starting work. "
            "Will link the pull request with `Closes #<this-issue>`."
        )
        subprocess.run(
            [
                cli, "issue", "create", "--repo", args.repo,
                "--title", f"Claim {task['id']}", "--label", "claim", "--body", body,
            ],
            check=True,
        )
        return 0

    if args.command == "check":
        try:
            task_id, owner = check_grant(args.issue, args.task_id, repo=args.repo)
        except ValueError as error:
            raise SystemExit(str(error)) from None
        print(f"Confirmed open grant for {task_id} on issue #{args.issue} (@{owner}).")
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
