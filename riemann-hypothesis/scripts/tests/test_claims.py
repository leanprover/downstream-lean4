#!/usr/bin/env python3
"""Unit tests for the curated task registry, validator, GraphQL transport, and claim bot."""
from __future__ import annotations

from datetime import datetime, timedelta, timezone
import importlib.util
from pathlib import Path
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


def load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


tasks_mod = load("rh_test_tasks", "tasks.py")
validate_mod = load("rh_test_validate_tasks", "validate-tasks.py")
grants_mod = load("rh_test_claim_grants", "claim-grants.py")
graphql_mod = load("rh_test_claims_graphql", "claims-graphql.py")


def make_task(
    task_id: str,
    *,
    state: str = "open",
    category: str = "lint",
    files: list[str] | None = None,
    depends_on: list[str] | None = None,
    issue: str = "",
    description: str = "Test task",
) -> dict:
    return {
        "id": task_id,
        "state": state,
        "category": category,
        "files": files or [],
        "depends_on": depends_on or [],
        "issue": issue,
        "description": description,
    }


def make_issue(
    number: int,
    title: str,
    *,
    login: str = "alice",
    labels: list[str] | None = None,
    created_at: str = "2026-12-01T00:00:00Z",
    open_prs: list[str] | None = None,
    landed_prs: list[str] | None = None,
) -> dict:
    return {
        "id": f"ISSUE_{number}",
        "number": number,
        "title": title,
        "created_at": created_at,
        "updated_at": created_at,
        "labels": [{"name": name} for name in (labels or [])],
        "user": {"login": login},
        "open_prs": open_prs or [],
        "landed_prs": landed_prs or [],
    }


def make_comment(
    cid: int,
    body: str,
    *,
    is_bot: bool = False,
    created_at: str = "2026-12-01T00:01:00Z",
    author: str = "alice",
) -> dict:
    return {
        "id": cid,
        "body": body,
        "created_at": created_at,
        "is_bot": is_bot,
        "author": "github-actions[bot]" if is_bot else author,
    }


class FileOverlapTests(unittest.TestCase):
    def test_exact_and_parent_directory_overlap(self):
        self.assertTrue(tasks_mod.paths_overlap("src/Lib/Foo.lean", "src/Lib/Foo.lean"))
        self.assertTrue(tasks_mod.paths_overlap("src/Lib", "src/Lib/Foo.lean"))
        self.assertTrue(tasks_mod.paths_overlap("src/Lib/Foo.lean", "src/Lib/"))
        self.assertTrue(tasks_mod.paths_overlap("./src/Lib/Foo.lean", "src/Lib/Foo.lean"))

    def test_sibling_prefix_does_not_overlap(self):
        self.assertFalse(tasks_mod.paths_overlap("src/Lib", "src/Lib2/Foo.lean"))
        self.assertFalse(tasks_mod.paths_overlap("src/Lib/Foo.lean", "src/Lib/Foo2.lean"))
        self.assertIsNone(tasks_mod.files_overlap(["src/Lib/A.lean"], ["src/Lib/B.lean"]))


class ValidatorTests(unittest.TestCase):
    def _write_repo(self, tmp: Path, tsv_text: str, *, files: list[str] = (), paused: str = "") -> tuple[Path, Path]:
        for rel in files:
            target = tmp / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("-- lean\n", encoding="utf-8")
        tasks_path = tmp / "tasks" / "tasks.tsv"
        tasks_path.parent.mkdir(parents=True, exist_ok=True)
        tasks_path.write_text(tsv_text, encoding="utf-8")
        paused_path = tmp / "tasks" / "paused-claimants.txt"
        paused_path.write_text(paused, encoding="utf-8")
        return tasks_path, paused_path

    def test_valid_tasks_and_done_deleted_file(self):
        header = "\t".join(tasks_mod.COLUMNS)
        content = "\n".join([
            header,
            "T0001\tdone\tunused\tsrc/Lib/Deleted.lean\t\t11857\tDelete unused lemma",
            "T0002\topen\tlint\tsrc/Lib/Keep.lean\tT0001\t137\tFix linter warning",
        ]) + "\n"
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            tasks_path, paused_path = self._write_repo(tmp, content, files=["src/Lib/Keep.lean"], paused="# ok\nalice\n")
            self.assertEqual(validate_mod.validate_tasks_file(tasks_path, tmp), [])
            self.assertEqual(validate_mod.validate_paused_file(paused_path), [])

    def test_detects_duplicates_cycles_and_missing_files(self):
        header = "\t".join(tasks_mod.COLUMNS)
        content = "\n".join([
            header,
            "T0001\topen\tlint\tsrc/Lib/Missing.lean\tT0002\t\tCycle A",
            "T0002\topen\tlint\t../escape.lean\tT0001\tabc\tCycle B",
            "T0002\tinvalid\tbadcat\t\tT9999\t\t",
        ]) + "\n"
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            tasks_path, paused_path = self._write_repo(tmp, content, paused="bad login!\n")
            errors = validate_mod.validate_tasks_file(tasks_path, tmp)
            joined = "\n".join(errors)
            self.assertIn("does not exist", joined)
            self.assertIn("must not contain '..'", joined)
            self.assertIn("positive integer", joined)
            self.assertIn("duplicate task ID T0002", joined)
            self.assertIn("invalid state", joined)
            self.assertIn("invalid category", joined)
            self.assertIn("description must not be empty", joined)
            self.assertIn("unknown dependency 'T9999'", joined)
            self.assertIn("dependency cycle detected", joined)
            paused_errors = validate_mod.validate_paused_file(paused_path)
            self.assertEqual(len(paused_errors), 1)


class ReconcileTests(unittest.TestCase):
    def test_grant_and_idempotency(self):
        tasks = [make_task("T0001", files=["src/Lib/A.lean"])]
        issues = [make_issue(10, "Claim T0001")]
        writes = []
        grants_mod.reconcile(
            tasks, issues, {}, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 1, 1, 0, tzinfo=timezone.utc),
        )
        self.assertEqual(
            [(m, r) for m, r, _ in writes],
            [("POST", "/issues/10/labels"), ("POST", "/issues/10/comments")],
        )
        self.assertEqual(writes[0][2], {"labels": ["claim", "claim-granted"]})
        self.assertTrue(writes[1][2]["body"].startswith("Granted `T0001`."))

        # Second run with the granted label and bot comment should make zero writes.
        issues_after = [make_issue(10, "Claim T0001", labels=["claim", "claim-granted"])]
        comments_after = {10: [make_comment(1, writes[1][2]["body"], is_bot=True)]}
        writes2 = []
        grants_mod.reconcile(
            tasks, issues_after, comments_after, set(),
            lambda route, method, body=None: writes2.append((method, route, body)),
            now=datetime(2026, 12, 1, 2, 0, tzinfo=timezone.utc),
        )
        self.assertEqual(writes2, [])

    def test_existing_grant_beats_lower_issue_number(self):
        tasks = [make_task("T0001")]
        issues = [
            make_issue(5, "Claim T0001", login="bob"),
            make_issue(10, "Claim T0001", login="alice", labels=["claim", "claim-granted"]),
        ]
        comments = {10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True)]}
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 1, 2, 0, tzinfo=timezone.utc),
        )
        self.assertEqual(
            [(m, r, b) for m, r, b in writes if r.endswith("/labels")],
            [("POST", "/issues/5/labels", {"labels": ["claim", "claim-conflict"]})],
        )

    def test_file_scope_overlap_blocks_second_task_until_first_closes(self):
        tasks = [
            make_task("T0001", files=["src/Lib/Foo.lean"]),
            make_task("T0002", files=["src/Lib"]),
            make_task("T0003", files=["src/New/Bar.lean"]),
        ]
        issues = [
            make_issue(10, "Claim T0001", login="alice"),
            make_issue(11, "Claim T0002", login="bob"),
            make_issue(12, "Claim T0003", login="carol"),
        ]
        writes = []
        grants_mod.reconcile(
            tasks, issues, {}, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 1, 2, 0, tzinfo=timezone.utc),
        )
        label_posts = {r: b["labels"] for m, r, b in writes if m == "POST" and r.endswith("/labels")}
        self.assertEqual(label_posts["/issues/10/labels"], ["claim", "claim-granted"])
        self.assertEqual(label_posts["/issues/11/labels"], ["claim", "claim-conflict"])
        self.assertEqual(label_posts["/issues/12/labels"], ["claim", "claim-granted"])

        conflict_comment = next(b["body"] for m, r, b in writes if r == "/issues/11/comments")
        self.assertIn("overlaps file scope with active claim `T0001`", conflict_comment)

        # Once #10 closes, #11 is promoted to claim-granted.
        issues_after = [
            make_issue(11, "Claim T0002", login="bob", labels=["claim", "claim-conflict"]),
            make_issue(12, "Claim T0003", login="carol", labels=["claim", "claim-granted"]),
        ]
        comments_after = {
            11: [make_comment(2, conflict_comment, is_bot=True)],
            12: [make_comment(3, "Granted `T0003`. Begin.", is_bot=True)],
        }
        writes2 = []
        grants_mod.reconcile(
            tasks, issues_after, comments_after, set(),
            lambda route, method, body=None: writes2.append((method, route, body)),
            now=datetime(2026, 12, 1, 3, 0, tzinfo=timezone.utc),
        )
        self.assertIn(("DELETE", "/issues/11/labels/claim-conflict", None), writes2)
        self.assertIn(("POST", "/issues/11/labels", {"labels": ["claim", "claim-granted"]}), writes2)

    def test_dependency_gating_and_done_and_paused_close_issue(self):
        tasks = [
            make_task("T0001", state="done"),
            make_task("T0002", state="open", depends_on=["T0003"]),
            make_task("T0003", state="open"),
        ]
        issues = [
            make_issue(20, "Claim T0001", login="alice"),
            make_issue(21, "Claim T0002", login="bob"),
            make_issue(22, "Claim T0003", login="pauseduser"),
            make_issue(23, "Claim T9999", login="carol"),
        ]
        writes = []
        grants_mod.reconcile(
            tasks, issues, {}, {"pauseduser"},
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 1, 2, 0, tzinfo=timezone.utc),
        )
        closed = {r for m, r, b in writes if m == "PATCH" and b == {"state": "closed", "state_reason": "not_planned"}}
        self.assertEqual(closed, {"/issues/20", "/issues/21", "/issues/22", "/issues/23"})

    def test_stale_claim_expires_and_unblocks_waiting_claim(self):
        tasks = [make_task("T0001")]
        grant_time = datetime(2026, 12, 1, 0, 0, tzinfo=timezone.utc)
        now = grant_time + timedelta(hours=49)
        issues = [
            make_issue(
                10, "Claim T0001", login="alice", labels=["claim", "claim-granted"],
                created_at="2026-11-30T23:55:00Z", open_prs=[],
            ),
            make_issue(
                11, "Claim T0001", login="bob", labels=["claim", "claim-conflict"],
                created_at="2026-12-01T10:00:00Z",
            ),
        ]
        comments = {
            10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True, created_at="2026-12-01T00:00:00Z")],
            11: [make_comment(2, "No grant. Already claimed.", is_bot=True, created_at="2026-12-01T10:01:00Z")],
        }
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=now,
            stale_hours=48,
        )
        # #10 is expired and closed; #11 is promoted to claim-granted in the same run.
        self.assertIn(("DELETE", "/issues/10/labels/claim-granted", None), writes)
        self.assertIn(("PATCH", "/issues/10", {"state": "closed", "state_reason": "not_planned"}), writes)
        release_comment = next(b["body"] for m, r, b in writes if r == "/issues/10/comments")
        self.assertTrue(release_comment.startswith("Released `T0001`."))
        self.assertIn(("DELETE", "/issues/11/labels/claim-conflict", None), writes)
        self.assertIn(("POST", "/issues/11/labels", {"labels": ["claim", "claim-granted"]}), writes)

    def test_stale_claim_kept_when_open_pr_or_recent_comment_exists(self):
        tasks = [make_task("T0001"), make_task("T0002")]
        now = datetime(2026, 12, 3, 12, 0, tzinfo=timezone.utc)
        issues = [
            make_issue(
                10, "Claim T0001", login="alice", labels=["claim", "claim-granted"],
                created_at="2026-12-01T00:00:00Z", open_prs=["#500"],
            ),
            make_issue(
                11, "Claim T0002", login="bob", labels=["claim", "claim-granted"],
                created_at="2026-12-01T00:00:00Z", open_prs=[],
            ),
        ]
        comments = {
            10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True, created_at="2026-12-01T00:00:00Z")],
            11: [
                make_comment(2, "Granted `T0002`. Begin.", is_bot=True, created_at="2026-12-01T00:00:00Z"),
                make_comment(3, "Still working on this.", is_bot=False, created_at="2026-12-03T00:00:00Z"),
            ],
        }
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=now,
            stale_hours=48,
        )
        self.assertEqual(writes, [])

    def test_batch_merged_pr_prevents_expiry_until_done_then_closes_completed(self):
        tasks_open = [make_task("T0001", state="open")]
        now = datetime(2026, 12, 10, 0, 0, tzinfo=timezone.utc)
        issues = [
            make_issue(
                10, "Claim T0001", login="alice", labels=["claim", "claim-granted"],
                created_at="2026-12-01T00:00:00Z", open_prs=[], landed_prs=["#8863"],
            ),
            make_issue(
                11, "Claim T0001", login="bob",
                created_at="2026-12-09T00:00:00Z",
            ),
        ]
        comments = {
            10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True, created_at="2026-12-01T00:00:00Z")],
        }
        writes = []
        grants_mod.reconcile(
            tasks_open, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=now,
            stale_hours=48,
        )
        # #10 is NOT expired despite >48h without open_prs; #11 gets claim-conflict.
        self.assertFalse(any(r.startswith("/issues/10") for _, r, _ in writes))
        self.assertIn(("POST", "/issues/11/labels", {"labels": ["claim", "claim-conflict"]}), writes)

        # Once tasks.tsv marks T0001 done, #10 closes as completed.
        tasks_done = [make_task("T0001", state="done")]
        writes_done = []
        grants_mod.reconcile(
            tasks_done, [issues[0]], comments, set(),
            lambda route, method, body=None: writes_done.append((method, route, body)),
            now=now,
            stale_hours=48,
        )
        self.assertIn(("PATCH", "/issues/10", {"state": "closed", "state_reason": "completed"}), writes_done)
        done_comment = next(b["body"] for m, r, b in writes_done if r == "/issues/10/comments")
        self.assertIn("#8863", done_comment)

    def test_tasks_tsv_edits_do_not_revoke_existing_grants(self):
        # T0001 was removed from tasks.tsv; T0002 and T0003 were edited to overlap files.
        tasks = [
            make_task("T0002", files=["src/Lib/Foo.lean"]),
            make_task("T0003", files=["src/Lib/Foo.lean"]),
            make_task("T0004", files=["src/Lib/Foo.lean"]),
        ]
        issues = [
            make_issue(10, "Claim T0001", login="alice", labels=["claim", "claim-granted"], open_prs=["#100"]),
            make_issue(11, "Claim T0002", login="bob", labels=["claim", "claim-granted"], open_prs=["#101"]),
            make_issue(12, "Claim T0003", login="carol", labels=["claim", "claim-granted"], open_prs=["#102"]),
            make_issue(13, "Claim T0004", login="dave"),
        ]
        comments = {
            10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True)],
            11: [make_comment(2, "Granted `T0002`. Begin.", is_bot=True)],
            12: [make_comment(3, "Granted `T0003`. Begin.", is_bot=True)],
        }
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 1, 2, 0, tzinfo=timezone.utc),
        )
        # Existing grants #10, #11, #12 are untouched; new claim #13 still conflicts on files.
        self.assertFalse(any(r.startswith(("/issues/10", "/issues/11", "/issues/12")) for _, r, _ in writes))
        self.assertIn(("POST", "/issues/13/labels", {"labels": ["claim", "claim-conflict"]}), writes)

    def test_done_task_closes_completed_without_landed_pr(self):
        # A recent grant with no PR at all: marking the task done still closes it as completed.
        tasks = [make_task("T0001", state="done")]
        issues = [make_issue(10, "Claim T0001", labels=["claim", "claim-granted"])]
        comments = {10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True)]}
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 1, 2, 0, tzinfo=timezone.utc),
        )
        self.assertIn(("PATCH", "/issues/10", {"state": "closed", "state_reason": "completed"}), writes)
        comment = next(b["body"] for m, r, b in writes if r == "/issues/10/comments")
        self.assertTrue(comment.startswith("Completed `T0001`. "))
        self.assertNotIn("Released", comment)

    def test_removed_or_retired_task_closes_only_after_work_lands(self):
        tasks = [make_task("T0002", state="retired"), make_task("T0003", state="retired")]
        issues = [
            # T0001 is no longer listed and its PR has landed: closes as completed.
            make_issue(10, "Claim T0001", labels=["claim", "claim-granted"], landed_prs=["#900"]),
            # T0002 is retired and its PR has landed: closes as completed.
            make_issue(11, "Claim T0002", labels=["claim", "claim-granted"], landed_prs=["#901"]),
            # T0003 is retired but its PR is still open: the grant stays.
            make_issue(12, "Claim T0003", labels=["claim", "claim-granted"], open_prs=["#902"]),
        ]
        comments = {
            10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True)],
            11: [make_comment(2, "Granted `T0002`. Begin.", is_bot=True)],
            12: [make_comment(3, "Granted `T0003`. Begin.", is_bot=True)],
        }
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 10, 0, 0, tzinfo=timezone.utc),
            stale_hours=48,
        )
        closed = {r for m, r, b in writes if m == "PATCH" and b == {"state": "closed", "state_reason": "completed"}}
        self.assertEqual(closed, {"/issues/10", "/issues/11"})
        removed_comment = next(b["body"] for m, r, b in writes if r == "/issues/10/comments")
        self.assertIn("no longer lists it", removed_comment)
        self.assertFalse(any(r.startswith("/issues/12") for _, r, _ in writes))

    def test_upstream_prs_count_only_for_their_category(self):
        tasks = [
            make_task("T0001", category="mathlib"),
            make_task("T0002", category="lint"),
            make_task("T0003", category="mathlib"),
        ]
        issues = [
            # A landed mathlib4 PR keeps a mathlib claim open long after the last comment.
            make_issue(10, "Claim T0001", labels=["claim", "claim-granted"],
                       landed_prs=["leanprover-community/mathlib4#42"]),
            # A mathlib4 PR does nothing for a lint task, which expires.
            make_issue(11, "Claim T0002", labels=["claim", "claim-granted"],
                       open_prs=["leanprover-community/mathlib4#43"]),
            # A TauCeti PR does nothing for a mathlib task, which expires.
            make_issue(12, "Claim T0003", labels=["claim", "claim-granted"],
                       landed_prs=["TauCetiProject/TauCeti#44"]),
        ]
        comments = {
            10: [make_comment(1, "Granted `T0001`. Begin.", is_bot=True)],
            11: [make_comment(2, "Granted `T0002`. Begin.", is_bot=True)],
            12: [make_comment(3, "Granted `T0003`. Begin.", is_bot=True)],
        }
        writes = []
        grants_mod.reconcile(
            tasks, issues, comments, set(),
            lambda route, method, body=None: writes.append((method, route, body)),
            now=datetime(2026, 12, 10, 0, 0, tzinfo=timezone.utc),
            stale_hours=48,
        )
        self.assertFalse(any(r.startswith("/issues/10") for _, r, _ in writes))
        closed = {r for m, r, b in writes if m == "PATCH" and b == {"state": "closed", "state_reason": "not_planned"}}
        self.assertEqual(closed, {"/issues/11", "/issues/12"})


class GraphQLTransportTests(unittest.TestCase):
    def test_label_pagination_beyond_20_labels(self):
        transport = graphql_mod.ClaimsGraphQL("leanprover-community/riemann-hypothesis", "tok")
        extra_calls = []

        def fake_read(query, **variables):
            extra_calls.append(variables)
            return {
                "node": {
                    "labels": {
                        "pageInfo": {"endCursor": None, "hasNextPage": False},
                        "nodes": [{"name": "claim-granted"}],
                    }
                }
            }

        transport.read_query = fake_read
        issue = {
            "id": "I_1",
            "labels": {
                "pageInfo": {"endCursor": "CUR1", "hasNextPage": True},
                "nodes": [{"name": f"extra-{i}"} for i in range(20)],
            },
        }
        labels = transport._all_labels(issue)
        self.assertEqual(len(labels), 21)
        self.assertEqual(labels[-1]["name"], "claim-granted")
        self.assertEqual(len(extra_calls), 1)

    @staticmethod
    def labels_only(claim, granted, conflict):
        return lambda query, **variables: {
            "repository": {
                "claim": claim,
                "granted": granted,
                "conflict": conflict,
                "issues": {"pageInfo": {"endCursor": None, "hasNextPage": False}, "nodes": []},
            }
        }

    def test_no_claim_labels_yet_returns_false_noop(self):
        transport = graphql_mod.ClaimsGraphQL("leanprover-community/riemann-hypothesis", "tok")
        transport.read_query = self.labels_only(None, None, None)
        self.assertFalse(transport.snapshot())

    def test_some_claim_labels_missing_fails(self):
        transport = graphql_mod.ClaimsGraphQL("leanprover-community/riemann-hypothesis", "tok")
        transport.read_query = self.labels_only({"id": "L1"}, None, {"id": "L3"})
        with self.assertRaises(RuntimeError) as ctx:
            transport.snapshot()
        self.assertIn("claim-granted", str(ctx.exception))

    def test_trusted_cross_repo_open_and_landed_prs(self):
        transport = graphql_mod.ClaimsGraphQL("leanprover-community/riemann-hypothesis", "tok")
        issue = {
            "timelineItems": {
                "nodes": [
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 42,
                            "state": "OPEN",
                            "repository": {"nameWithOwner": "leanprover-community/mathlib4"},
                        }
                    },
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 77,
                            "state": "OPEN",
                            "repository": {"nameWithOwner": "TauCetiProject/TauCeti"},
                        }
                    },
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 99,
                            "state": "OPEN",
                            "repository": {"nameWithOwner": "random/untrusted-fork"},
                        }
                    },
                ]
            },
            "closedByPullRequestsReferences": {
                "nodes": [
                    {
                        "number": 8863,
                        "state": "MERGED",
                        "title": "fix: something",
                        "repository": {"nameWithOwner": "leanprover-community/riemann-hypothesis"},
                    }
                ]
            },
        }
        # Landed: a PR here that only mentions the issue, a Bors-merged mathlib4 PR, and the
        # merged closing PR. Not landed: a mathlib4 PR closed without Bors, an untrusted PR.
        issue["timelineItems"]["nodes"] += [
            {"source": {"__typename": "PullRequest", "number": 8900, "state": "MERGED",
                        "title": "chore: tidy", "repository": {"nameWithOwner": "leanprover-community/riemann-hypothesis"}}},
            {"source": {"__typename": "PullRequest", "number": 50, "state": "CLOSED",
                        "title": "[Merged by Bors] - feat: a lemma", "repository": {"nameWithOwner": "leanprover-community/mathlib4"}}},
            {"source": {"__typename": "PullRequest", "number": 51, "state": "CLOSED",
                        "title": "feat: abandoned", "repository": {"nameWithOwner": "leanprover-community/mathlib4"}}},
            {"source": {"__typename": "PullRequest", "number": 52, "state": "MERGED",
                        "title": "feat: elsewhere", "repository": {"nameWithOwner": "random/untrusted-fork"}}},
        ]
        self.assertEqual(
            transport._open_linked_prs(issue),
            ["TauCetiProject/TauCeti#77", "leanprover-community/mathlib4#42"],
        )
        self.assertEqual(
            transport._landed_prs(issue),
            ["#8863", "#8900", "leanprover-community/mathlib4#50"],
        )

    def test_close_completed_and_dry_run_sends_no_mutations(self):
        transport = graphql_mod.ClaimsGraphQL("leanprover-community/riemann-hypothesis", "tok", dry_run=True)
        transport.issues = {10: {"id": "I_10"}}
        transport.labels = {"claim": "L1", "claim-granted": "L2", "claim-conflict": "L3"}
        transport.queue("/issues/10/labels", "POST", {"labels": ["claim", "claim-granted"]})
        transport.queue("/issues/10", "PATCH", {"state": "closed", "state_reason": "completed"})
        called = []
        transport.query = lambda *a, **kw: called.append((a, kw))
        transport.apply()
        self.assertEqual(called, [])
        self.assertEqual(len(transport.writes), 2)
        self.assertIn("stateReason:COMPLETED", transport.writes[1])


if __name__ == "__main__":
    unittest.main()
