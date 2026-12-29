#!/usr/bin/env python3
"""Validate tasks/tasks.tsv and tasks/paused-claimants.txt.

Checks:
- Exact TSV header columns and well-formed rows.
- Unique task IDs matching T\\d{4,}.
- Valid state and category values and non-empty descriptions.
- Optional issue column is a positive integer.
- All depends_on references exist and form an acyclic graph.
- All files entries are clean repo-relative paths, with no duplicates per task,
  and exist in the repository for open and blocked tasks.
- paused-claimants.txt contains only valid GitHub logins and comments.
"""
from __future__ import annotations

import argparse
import csv
import importlib.util
from pathlib import Path
import re
import sys

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent
GITHUB_LOGIN_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$")


def _load_tasks_module():
    spec = importlib.util.spec_from_file_location("rh_tasks", SCRIPTS / "tasks.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


tasks_mod = _load_tasks_module()


def validate_tasks_file(tasks_path: Path, repo_root: Path) -> list[str]:
    """Return a list of validation error strings for tasks.tsv."""
    errors: list[str] = []
    if not tasks_path.is_file():
        return [f"Missing task file: {tasks_path}"]

    rows: list[tuple[int, dict]] = []
    with tasks_path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if tuple(reader.fieldnames or ()) != tasks_mod.COLUMNS:
            return [
                f"{tasks_path}: expected header {list(tasks_mod.COLUMNS)}, "
                f"got {reader.fieldnames}"
            ]
        for line_no, raw in enumerate(reader, start=2):
            if None in raw:
                errors.append(f"line {line_no}: too many tab-separated columns")
                continue
            if any(v is None for v in raw.values()):
                errors.append(f"line {line_no}: missing tab-separated columns")
                continue
            rows.append((line_no, raw))

    seen_ids: dict[str, int] = {}
    deps_by_id: dict[str, list[tuple[int, str]]] = {}

    for line_no, raw in rows:
        task_id = raw["id"].strip()
        if not tasks_mod.TASK_ID_RE.fullmatch(task_id):
            errors.append(f"line {line_no}: invalid task ID {task_id!r} (expected T0001, ...)")
        elif task_id in seen_ids:
            errors.append(f"line {line_no}: duplicate task ID {task_id} (first seen on line {seen_ids[task_id]})")
        else:
            seen_ids[task_id] = line_no

        state = raw["state"].strip()
        if state not in tasks_mod.VALID_STATES:
            errors.append(f"line {line_no} ({task_id}): invalid state {state!r}")

        category = raw["category"].strip()
        if category not in tasks_mod.VALID_CATEGORIES:
            errors.append(f"line {line_no} ({task_id}): invalid category {category!r}")

        if not raw["description"].strip():
            errors.append(f"line {line_no} ({task_id}): description must not be empty")

        issue = raw["issue"].strip()
        if issue and (not issue.isdigit() or int(issue) < 1):
            errors.append(f"line {line_no} ({task_id}): issue must be a positive integer, got {issue!r}")

        seen_files: set[str] = set()
        for entry in tasks_mod.split_csv_field(raw["files"]):
            if entry.startswith("/") or "\\" in entry:
                errors.append(f"line {line_no} ({task_id}): file path must be repo-relative POSIX path: {entry!r}")
                continue
            parts = entry.split("/")
            if ".." in parts:
                errors.append(f"line {line_no} ({task_id}): file path must not contain '..': {entry!r}")
                continue
            norm = tasks_mod.normalize_path(entry)
            if not norm or norm == ".":
                errors.append(f"line {line_no} ({task_id}): invalid file path: {entry!r}")
                continue
            if norm in seen_files:
                errors.append(f"line {line_no} ({task_id}): duplicate file path {norm!r}")
                continue
            seen_files.add(norm)
            if state in ("open", "blocked") and not (repo_root / norm).exists():
                errors.append(f"line {line_no} ({task_id}): file path does not exist in repo: {norm}")

        deps = tasks_mod.split_csv_field(raw["depends_on"])
        if task_id:
            deps_by_id.setdefault(task_id, [])
            for dep in deps:
                deps_by_id[task_id].append((line_no, dep))

    for task_id, dep_entries in deps_by_id.items():
        seen_deps: set[str] = set()
        for line_no, dep in dep_entries:
            if dep == task_id:
                errors.append(f"line {line_no} ({task_id}): task cannot depend on itself")
            elif dep not in seen_ids:
                errors.append(f"line {line_no} ({task_id}): unknown dependency {dep!r}")
            elif dep in seen_deps:
                errors.append(f"line {line_no} ({task_id}): duplicate dependency {dep!r}")
            seen_deps.add(dep)

    # Detect cycles with 3-color DFS (0 = unvisited, 1 = visiting, 2 = visited).
    color: dict[str, int] = {}

    def dfs(node: str, stack: list[str]) -> None:
        color[node] = 1
        for _, dep in deps_by_id.get(node, ()):
            if dep not in seen_ids or dep == node:
                continue
            state = color.get(dep, 0)
            if state == 1:
                cycle = " -> ".join(stack[stack.index(dep):] + [dep])
                errors.append(f"dependency cycle detected: {cycle}")
            elif state == 0:
                dfs(dep, stack + [dep])
        color[node] = 2

    for task_id in seen_ids:
        if color.get(task_id, 0) == 0:
            dfs(task_id, [task_id])

    return errors


def validate_paused_file(paused_path: Path) -> list[str]:
    """Return a list of validation error strings for paused-claimants.txt."""
    if not paused_path.is_file():
        return []
    errors: list[str] = []
    seen: set[str] = set()
    for line_no, line in enumerate(paused_path.read_text(encoding="utf-8").splitlines(), start=1):
        login = line.split("#", 1)[0].strip()
        if not login:
            continue
        if not GITHUB_LOGIN_RE.fullmatch(login):
            errors.append(f"{paused_path}:{line_no}: invalid GitHub login {login!r}")
        elif login.lower() in seen:
            errors.append(f"{paused_path}:{line_no}: duplicate login {login!r}")
        else:
            seen.add(login.lower())
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=Path, default=tasks_mod.DEFAULT_TASKS_PATH)
    parser.add_argument("--paused", type=Path, default=tasks_mod.DEFAULT_PAUSED_PATH)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args(argv)

    errors = validate_tasks_file(args.tasks, args.root) + validate_paused_file(args.paused)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    task_count = len(tasks_mod.load_tasks(args.tasks))
    print(f"Validated {task_count} task(s) in {args.tasks} with no errors.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
