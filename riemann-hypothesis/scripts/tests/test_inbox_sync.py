#!/usr/bin/env python3
"""Inbox label checks against an in-memory stand-in for GitHub; no network calls."""
import contextlib
import datetime
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
import urllib.parse
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "inbox-sync.py"
spec = importlib.util.spec_from_file_location("inbox_sync", SCRIPT)
inbox = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inbox)

INBOX = inbox.INBOX
T0 = datetime.datetime(2026, 11, 23, 3, 0, 0, tzinfo=datetime.timezone.utc)


def at(minutes):
    """A GraphQL time stamp, `minutes` after T0."""
    return (T0 + datetime.timedelta(minutes=minutes)).strftime("%Y-%m-%dT%H:%M:%SZ")


def user(login):
    return {"__typename": "User", "login": login}


BOT = {"__typename": "Bot", "login": "github-actions"}


def actor(who):
    return who if isinstance(who, dict) else user(who)


def node(number, *, author="alice", draft=False, ref=None, home="o/r", labels=(), created=0, comments=(),
         reviews=(), events=(), state="OPEN", base="main"):
    """A pull request as GraphQL describes it. `home` is the repository its branch is in.

    `comments` holds (login, minutes), and `reviews` (login, minutes), optionally followed by the
    review's text and then its state. `events` holds ("on" or "off", label, minutes, actor) for
    label changes, where actor is a login or BOT, and ("ready", minutes) or ("reopened", minutes),
    optionally followed by who did it, for the pull request entering review again.
    """
    timeline = []
    for event in events:
        if event[0] in ("ready", "reopened"):
            kind = "ReadyForReviewEvent" if event[0] == "ready" else "ReopenedEvent"
            timeline.append({"__typename": kind, "createdAt": at(event[1])})
            if event[2:]:
                timeline[-1]["actor"] = actor(event[2])
        else:
            kind, name, minutes, who = event
            timeline.append({"__typename": "LabeledEvent" if kind == "on" else "UnlabeledEvent",
                             "createdAt": at(minutes), "label": {"name": name}, "actor": actor(who)})
    return {
        "number": number, "state": state, "isDraft": draft, "baseRefName": base,
        "headRefName": ref or f"topic-{number}",
        "createdAt": at(created), "headRepository": {"nameWithOwner": home}, "author": {"login": author},
        "labels": {"nodes": [{"name": name} for name in labels]},
        "comments": {"nodes": [{"createdAt": at(minutes), "author": actor(who)}
                               for who, minutes in comments]},
        "reviews": {"nodes": [{"state": (review[3:] or ("COMMENTED",))[0], "submittedAt": at(review[1]),
                               "body": (review[2:] or ("",))[0], "author": actor(review[0])}
                              for review in reviews]},
        "timelineItems": {"nodes": timeline},
    }


def waiting(number, **more):
    """A pull request the workflow put in the inbox a minute after it was opened."""
    events = [("on", INBOX, 1, BOT)] + list(more.pop("events", ()))
    return node(number, labels=[INBOX] + list(more.pop("labels", ())), events=events, **more)


class Fake(inbox.GitHub):
    """Just enough of GitHub's REST and GraphQL APIs."""

    def __init__(self, nodes=(), roles=None, label=True, dry_run=False):
        super().__init__("o/r", dry_run)
        self.nodes = {n["number"]: n for n in nodes}
        self.roles = roles or {}
        self.has_label, self.writes, self.lookups = label, [], []
        # Labels that do not exist, when the others do.
        self.missing = set()
        # What a later read of one pull request finds, when it changed after the sweep's read.
        self.later = {}
        self.broken = set()
        self.label_reads = 0

    def call(self, method, path, payload=None):
        self.calls += 1
        if method == "GET" and path.startswith("labels/"):
            self.label_reads += 1
            name = urllib.parse.unquote(path.split("/", 1)[1])
            return (200, {"name": name}) if self.has_label and name not in self.missing else (404, None)
        if method == "GET" and path.startswith("collaborators/"):
            login = path.split("/")[1]
            self.lookups.append(login)
            if login in self.broken:
                return 502, None
            if login not in self.roles:
                return 404, None
            role = self.roles[login]
            permission = {"maintain": "write", "triage": "read"}.get(role, role)
            return 200, {"permission": permission, "role_name": role}
        if method in ("POST", "DELETE"):
            # The inbox label of `main` is left out, so that most tests read more easily.
            parts = path.split("/")
            name = payload["labels"][0] if method == "POST" else urllib.parse.unquote(parts[3])
            write = ("add" if method == "POST" else "remove", int(parts[1]))
            self.writes.append(write if name == INBOX else write + (name,))
            return 200, []
        raise AssertionError(f"unexpected {method} {path}")

    def graphql(self, query, **variables):
        self.calls += 1
        if "q" in variables:
            name = variables["q"].split('label:"')[1].rstrip('"')
            closed = [n for n in self.nodes.values()
                      if n["state"] != "OPEN" and {"name": name} in n["labels"]["nodes"]]
            return {"search": {"nodes": [{"number": n["number"]} for n in closed]}}
        if "number" in variables:
            number = variables["number"]
            return {"repository": {"pullRequest": self.later.get(number, self.nodes.get(number))}}
        # Two to a page, so that the pages are followed.
        open_ = [n for n in self.nodes.values() if n["state"] == "OPEN"]
        start = int(variables["after"] or 0)
        more = start + 2 < len(open_)
        return {"repository": {"pullRequests": {
            "nodes": open_[start:start + 2], "pageInfo": {"hasNextPage": more, "endCursor": str(start + 2)}}}}


MAINT = {"maint": "triage"}


def sweep(gh):
    return inbox.sync(gh)


class Normalising(unittest.TestCase):
    def test_reads_entry_label_changes_and_responses(self):
        found = node(1, labels=[INBOX, "small"], created=0, comments=[("maint", 9)], events=[
            ("on", INBOX, 1, BOT), ("off", INBOX, 2, "maint"), ("ready", 3), ("on", INBOX, 4, "maint"),
            ("on", "small", 5, BOT), ("on", "perf", 6, "maint"), ("reopened", 7), ("off", INBOX, 8, BOT)])
        found["reviews"]["nodes"] += [
            {"state": "PENDING", "submittedAt": None, "author": user("maint")},
            {"state": "COMMENTED", "submittedAt": at(10), "author": {"__typename": "Bot", "login": "copilot"}},
            {"state": "APPROVED", "submittedAt": at(11), "author": None}]
        pr = inbox.pull(found, "o/r")
        self.assertEqual(pr["entered"], T0 + datetime.timedelta(minutes=7))
        self.assertEqual((pr["added"], pr["added_by"]), (T0 + datetime.timedelta(minutes=4), "maint"))
        # The latest removal was the workflow's own.
        self.assertIsNone(pr["removed_by"])
        # Size labels the workflow adds are not responses; a maintainer's `perf` and comment are.
        self.assertEqual([(r["login"], r["did"]) for r in pr["responses"]],
                         [("maint", "changed its labels"), ("maint", "commented")])


class AwaitingAuthor(unittest.TestCase):
    def test_taking_the_label_off_enters_review_and_is_not_a_response(self):
        pr = inbox.pull(node(1, events=[("on", "awaiting-author", 3, "maint"),
                                        ("off", "awaiting-author", 10, "maint"), ("ready", 6)]), "o/r")
        self.assertEqual(pr["entered"], T0 + datetime.timedelta(minutes=10))
        self.assertEqual([r["at"] for r in pr["responses"]], [T0 + datetime.timedelta(minutes=3)])

    def test_putting_the_label_on_is_a_response_not_an_entry(self):
        pr = inbox.pull(node(1, created=0, events=[("on", "awaiting-author", 3, "maint")]), "o/r")
        self.assertEqual(pr["entered"], T0)
        self.assertEqual([r["did"] for r in pr["responses"]], ["changed its labels"])


class Sweep(unittest.TestCase):
    def test_new_pull_request_goes_in(self):
        gh = Fake([node(1)])
        log = sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])
        self.assertIn("1 of the 1 open pull requests based on `main` are in the inbox", log)

    def test_drafts_batches_and_decided_pull_requests_stay_out(self):
        gh = Fake([node(1, draft=True), node(2, ref="batch/citations"),
                   node(3, labels=["batch queue"]), node(4, labels=["building"]),
                   node(5, labels=["awaiting-author"]), node(6, state="CLOSED"),
                   node(7, labels=["batch-building"])])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_a_batch_branch_of_a_fork_is_not_a_batch(self):
        gh = Fake([node(1, ref="batch/mine", home="fork/r"), node(2, ref="batch/ours", home="O/R"),
                   node(3, ref="batch/gone", home=None)])
        log = inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("add", 1)])
        self.assertIn("#1: put in the inbox, because it is waiting for a response", log)
        # The repository's name is compared ignoring letter case, as GitHub does.
        self.assertEqual(inbox.sync(gh, 2), ["#2: left as it was, because it is a batch"])
        # A branch whose fork was deleted is not this repository's either.
        inbox.sync(gh, 3)
        self.assertEqual(gh.writes, [("add", 1), ("add", 3)])

    def test_pull_requests_on_alpoge_have_an_inbox_of_their_own(self):
        gh = Fake([node(1, base="alpoge"), node(2), node(3, base="alpoge", labels=["alpoge"])])
        log = sweep(gh)
        # The pull requests on `main` come first.
        self.assertEqual(gh.writes, [("add", 2), ("add", 1, "alpoge-inbox"), ("add", 1, "alpoge"),
                                     ("add", 3, "alpoge-inbox")])
        self.assertIn("#1: put in the `alpoge-inbox` inbox, because it is waiting for a response", log)
        self.assertIn("#1: labelled `alpoge`, because it is based on `alpoge`", log)
        self.assertIn("1 of the 1 open pull requests based on `main` are in the inbox", log)
        self.assertIn("2 of the 2 open pull requests based on `alpoge` are in the `alpoge-inbox` inbox",
                      log)

    def test_the_alpoge_inbox_follows_the_same_rules(self):
        gh = Fake([node(1, base="alpoge", labels=["alpoge"], comments=[("maint", 5)]),
                   node(2, base="alpoge", labels=["alpoge", "alpoge-inbox"], draft=True),
                   node(3, base="alpoge", labels=["alpoge"], events=[("on", "alpoge", 1, "maint")])],
                  roles=MAINT)
        sweep(gh)
        # A maintainer's comment is a response; putting `alpoge` on by hand is not.
        self.assertEqual(gh.writes, [("remove", 2, "alpoge-inbox"), ("add", 3, "alpoge-inbox")])

    def test_the_inbox_of_another_branch_comes_off(self):
        # Put in the inbox of `main` before the switch, and based on `alpoge` since.
        gh = Fake([waiting(1, base="alpoge")])
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1, "alpoge-inbox"), ("remove", 1), ("add", 1, "alpoge")])
        # Moved back to `main`.
        gh = Fake([node(2, labels=["alpoge", "alpoge-inbox"])])
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 2), ("remove", 2, "alpoge-inbox"), ("remove", 2, "alpoge")])

    def test_pull_requests_on_other_branches_are_in_no_inbox(self):
        gh = Fake([waiting(1, base="feature"), node(2, base="feature", labels=["alpoge-inbox"])])
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1), ("remove", 2, "alpoge-inbox")])
        self.assertEqual(inbox.sync(Fake([node(3, base="feature")]), 3),
                         ["#3: left as it was, because it is based on `feature`, which has no inbox"])

    def test_a_sweep_changes_a_limited_number_of_pull_requests_those_on_main_first(self):
        gh = Fake([node(1, base="alpoge"), node(2, base="alpoge"), node(3), node(4)])
        with mock.patch.object(inbox, "CHANGES", 3):
            log = sweep(gh)
        # #1 needs two changes, which take the sweep past its limit; #2 waits for the next sweep.
        self.assertEqual(gh.writes, [("add", 3), ("add", 4), ("add", 1, "alpoge-inbox"), ("add", 1, "alpoge")])
        self.assertIn("1 more pull requests need their labels changed: the next sweep carries on", log)
        # A run for one pull request has no limit.
        with mock.patch.object(inbox, "CHANGES", 0):
            inbox.sync(gh, 2)
        self.assertEqual(gh.writes[-2:], [("add", 2, "alpoge-inbox"), ("add", 2, "alpoge")])

    def test_closed_pull_requests_leave_every_inbox_but_keep_alpoge(self):
        gh = Fake([node(1, base="alpoge", labels=["alpoge", "alpoge-inbox"], state="CLOSED")])
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1, "alpoge-inbox")])

    def test_a_stale_closed_search_keeps_the_label_after_reopening(self):
        for name in [*inbox.INBOXES.values(), inbox.NEED]:
            with self.subTest(label=name):
                gh = Fake([node(1, state="CLOSED", labels=[name])])
                gh.later[1] = node(1, labels=[name], events=[("reopened", 3)])
                sweep(gh)
                self.assertEqual(gh.writes, [])

    def test_closed_search_skips_a_pull_request_whose_label_is_already_gone(self):
        for name in [*inbox.INBOXES.values(), inbox.NEED]:
            with self.subTest(label=name):
                gh = Fake([node(1, state="CLOSED", labels=[name])])
                gh.later[1] = node(1, state="CLOSED")
                sweep(gh)
                self.assertEqual(gh.writes, [])

    def test_drafts_batches_and_decided_pull_requests_come_out(self):
        gh = Fake([waiting(1, draft=True), waiting(2, ref="batch/x"),
                   waiting(3, labels=["batch queue"]), waiting(4, labels=["batch-building"])])
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1), ("remove", 2), ("remove", 3), ("remove", 4)])

    def test_a_comment_takes_it_out(self):
        gh = Fake([waiting(1, comments=[("maint", 2)])], roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])
        self.assertIn("#1: taken out of the inbox, because maint commented", log)

    def test_a_review_takes_it_out(self):
        gh = Fake([waiting(1, reviews=[("maint", 2)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])

    def test_a_label_change_by_a_maintainer_takes_it_out(self):
        gh = Fake([waiting(1, events=[("off", "perf", 2, "maint")])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])

    def test_size_and_path_labels_put_on_by_hand_do_not_count(self):
        gh = Fake([waiting(1, events=[("on", "extra small", 2, "maint"), ("off", "CI", 3, "maint")])],
                  roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])
        self.assertEqual(gh.lookups, [])

    def test_a_comment_before_the_workflow_labelled_it_counts(self):
        # The first sweep labelled pull requests that a maintainer had already answered.
        gh = Fake([node(1, labels=[INBOX], comments=[("maint", 2)], events=[("on", INBOX, 5, BOT)])],
                  roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])

    def test_a_comment_before_it_was_marked_ready_does_not(self):
        gh = Fake([waiting(1, comments=[("maint", 2)], events=[("ready", 3)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_a_comment_before_a_maintainer_put_it_back_does_not(self):
        # Answered, taken out, then put back by hand to ask for another look.
        gh = Fake([waiting(1, comments=[("maint", 2)], events=[("off", INBOX, 3, BOT),
                                                               ("on", INBOX, 4, "maint")])],
                  roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_the_maintainer_who_put_it_back_can_say_why(self):
        gh = Fake([waiting(1, comments=[("maint", 2), ("maint", 13)],
                           events=[("off", INBOX, 3, BOT), ("on", INBOX, 4, "maint")])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_their_later_response_still_counts(self):
        gh = Fake([waiting(1, comments=[("maint", 2), ("maint", 15)],
                           events=[("off", INBOX, 3, BOT), ("on", INBOX, 4, "maint")])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])

    def test_someone_else_responding_straight_after_counts(self):
        gh = Fake([waiting(1, comments=[("maint", 2), ("other", 5)],
                           events=[("off", INBOX, 3, BOT), ("on", INBOX, 4, "maint")])],
                  roles={"maint": "triage", "other": "write"})
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])

    def test_responses_at_the_same_moment_as_entering_or_putting_back_do_not_count(self):
        gh = Fake([waiting(1, comments=[("maint", 3)], events=[("ready", 3)]),
                   waiting(2, comments=[("other", 4)], events=[("off", INBOX, 2, BOT), ("on", INBOX, 4, "maint")])],
                  roles={"maint": "triage", "other": "write"})
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_responses_by_the_author_bots_or_people_without_triage_access_do_not_count(self):
        gh = Fake([waiting(1, author="alice", comments=[("alice", 2), (BOT, 3), ("reader", 4)],
                           reviews=[("stranger", 5)])],
                  roles={"alice": "write", "reader": "read"})
        sweep(gh)
        self.assertEqual(gh.writes, [])
        # Alice wrote the pull request, so her access is never looked up.
        self.assertEqual(gh.lookups, ["reader", "stranger"])

    def test_every_role_from_triage_up_counts(self):
        roles = ["triage", "write", "maintain", "admin"]
        gh = Fake([waiting(i, comments=[(role, 2)]) for i, role in enumerate(roles, 1)],
                  roles={role: role for role in roles})
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", i) for i in range(1, 5)])

    def test_access_is_looked_up_once_a_run(self):
        gh = Fake([waiting(i, comments=[("maint", 2)]) for i in range(1, 4)], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.lookups, ["maint"])

    def test_answered_pull_request_without_the_label_is_not_put_back(self):
        gh = Fake([node(1, comments=[("maint", 2)], events=[("on", INBOX, 1, BOT), ("off", INBOX, 3, BOT)])],
                  roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_label_a_person_took_off_stays_off(self):
        gh = Fake([node(1, events=[("on", INBOX, 1, BOT), ("off", INBOX, 2, "maint")])])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_label_a_person_took_off_comes_back_when_the_pull_request_is_reopened(self):
        gh = Fake([node(1, events=[("on", INBOX, 1, BOT), ("off", INBOX, 2, "maint"), ("reopened", 3)])])
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])

    def test_answered_draft_goes_back_in_when_marked_ready(self):
        gh = Fake([node(1, comments=[("maint", 2)],
                        events=[("on", INBOX, 1, BOT), ("off", INBOX, 3, BOT), ("ready", 4)])],
                  roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])

    def handed_back(self, off_by, *, comments=()):
        """Answered at 2, `awaiting-author` on at 3 and off again at 10."""
        return node(1, comments=[("maint", 2)] + list(comments), events=[
            ("on", INBOX, 1, BOT), ("on", "awaiting-author", 3, "maint"), ("off", INBOX, 4, BOT),
            ("off", "awaiting-author", 10, off_by)])

    def test_answered_pull_request_goes_back_in_when_the_author_says_ready(self):
        # `ready` takes the label off with the review commands workflow's token.
        gh = Fake([self.handed_back(BOT)], roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])
        self.assertIn("#1: put in the inbox, because it is waiting for a response", log)

    def test_answered_pull_request_goes_back_in_when_a_maintainer_takes_the_label_off(self):
        gh = Fake([self.handed_back("maint")], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])

    def test_a_response_after_the_label_came_off_keeps_it_out(self):
        gh = Fake([self.handed_back(BOT, comments=[("maint", 11)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_still_out_while_labelled_awaiting_author(self):
        handed = self.handed_back(BOT)
        handed["labels"]["nodes"].append({"name": "awaiting-author"})
        handed["timelineItems"]["nodes"].append(
            {"__typename": "LabeledEvent", "createdAt": at(12), "label": {"name": "awaiting-author"},
             "actor": user("maint")})
        gh = Fake([handed], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_back_in_when_batch_building_comes_off_without_a_response(self):
        # The batch workflow put `batch-building` on, the inbox took itself off, and the batch
        # stopped being built. All three label changes were a bot's.
        events = [("on", INBOX, 1, BOT), ("on", "batch-building", 2, BOT), ("off", INBOX, 3, BOT),
                  ("off", "batch-building", 4, BOT)]
        gh = Fake([node(1, events=events)], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])
        # A response meanwhile keeps it out.
        gh = Fake([node(1, events=events, comments=[("maint", 3)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_label_a_person_took_off_comes_back_when_awaiting_author_comes_off(self):
        gh = Fake([node(1, events=[("on", INBOX, 1, BOT), ("off", INBOX, 2, "maint"),
                                   ("on", "awaiting-author", 3, "maint"),
                                   ("off", "awaiting-author", 5, BOT)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])

    def test_response_that_lands_during_the_sweep_keeps_it_out(self):
        gh = Fake([node(1)], roles=MAINT)
        gh.later[1] = node(1, comments=[("maint", 1)])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_label_put_back_during_the_sweep_stays(self):
        gh = Fake([waiting(1, comments=[("maint", 2)])], roles=MAINT)
        gh.later[1] = waiting(1, comments=[("maint", 2)],
                              events=[("off", INBOX, 3, BOT), ("on", INBOX, 4, "maint")])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_marked_ready_during_the_sweep_stays(self):
        gh = Fake([waiting(1, draft=True)])
        gh.later[1] = waiting(1, events=[("ready", 2)])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_close_during_the_sweep_keeps_it_out(self):
        gh = Fake([node(1)])
        gh.later[1] = node(1, state="MERGED")
        log = sweep(gh)
        self.assertEqual(gh.writes, [])
        self.assertIn("0 of the 1 open pull requests based on `main` are in the inbox", log)

    def test_one_failed_lookup_does_not_stop_the_sweep(self):
        gh = Fake([waiting(1, comments=[("flaky", 2)]), node(2)])
        gh.broken.add("flaky")
        log = sweep(gh)
        self.assertEqual(gh.writes, [("add", 2)])
        self.assertTrue(gh.failed)
        self.assertTrue(any(line.startswith("#1: skipped") for line in log))

    def test_closed_pull_requests_that_kept_the_label_lose_it(self):
        gh = Fake([waiting(1, state="MERGED"), node(2, state="CLOSED"), waiting(3)])
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])
        self.assertIn("#1: taken out of the inbox, because it is closed", log)

    def test_the_label_is_only_looked_up_before_adding(self):
        gh = Fake([waiting(1, comments=[("maint", 2)]), waiting(2)], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.label_reads, 0)
        gh = Fake([node(1), node(2)])
        sweep(gh)
        self.assertEqual(gh.label_reads, 1)

    def test_every_page_is_read(self):
        gh = Fake([node(i) for i in range(1, 6)])
        log = sweep(gh)
        self.assertEqual(gh.writes, [("add", i) for i in range(1, 6)])
        self.assertIn("5 of the 5 open pull requests based on `main` are in the inbox", log)


class OnePullRequest(unittest.TestCase):
    def test_batch_comment_takes_it_out_at_once(self):
        gh = Fake([waiting(1, comments=[("maint", 2)])], roles=MAINT)
        log = inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1)])
        self.assertEqual(log, ["#1: taken out of the inbox, because maint commented"])

    def test_opened_pull_request_goes_in(self):
        gh = Fake([node(1)])
        self.assertEqual(inbox.sync(gh, 1), ["#1: put in the inbox, because it is waiting for a response"])
        self.assertEqual(gh.writes, [("add", 1)])

    def test_opening_a_draft_does_nothing(self):
        gh = Fake([node(1, draft=True)])
        self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because it is a draft"])
        self.assertEqual(gh.writes, [])

    def test_turning_into_a_draft_takes_it_out(self):
        gh = Fake([waiting(1, draft=True)])
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1)])

    def test_a_removal_does_not_need_the_label_to_be_looked_up(self):
        gh = Fake([waiting(1, comments=[("maint", 2)])], roles=MAINT, label=False)
        inbox.sync(gh, 1)
        self.assertEqual((gh.writes, gh.label_reads), ([("remove", 1)], 0))

    def test_closed_pull_request_comes_out(self):
        gh = Fake([waiting(1, state="MERGED"), node(2, state="CLOSED")])
        inbox.sync(gh, 1)
        inbox.sync(gh, 2)
        self.assertEqual(gh.writes, [("remove", 1)])


NEED = inbox.NEED
ASK = "**Review of `0123abcd4567`: needs maintainer decision**\n\n**Reasons**\n1. A judgement call."
READY = "**Follow-up on `89ab0123cdef`: ready**\n\nThe fix is in."


def asked(number, minutes=5, **more):
    """A pull request a maintainer's review at `minutes` asked a decision about, and that left the
    inbox with that review."""
    reviews = [("maint", minutes, ASK)] + list(more.pop("reviews", ()))
    return node(number, reviews=reviews, **more)


def flagged(number, minutes=5, **more):
    """As `asked`, and the workflow put `need human` on a minute after the review."""
    events = [("on", NEED, minutes + 1, BOT)] + list(more.pop("events", ()))
    return asked(number, minutes, labels=[NEED] + list(more.pop("labels", ())), events=events, **more)


class Verdicts(unittest.TestCase):
    def test_reads_the_verdict_line(self):
        for body, said in [
                (ASK, "needs maintainer decision"),
                (READY, "ready"),
                ("\n  **Review of 0123abc: ready after small fix**  \nMore.", "ready after small fix"),
                ("**review of `0123abcd`: Needs Maintainer Decision.**", "needs maintainer decision")]:
            with self.subTest(body=body):
                self.assertEqual(inbox.verdict({"state": "COMMENTED", "body": body}), said)

    def test_text_elsewhere_or_without_a_commit_is_no_verdict(self):
        for body in ["Looks fine.\n**Review of `0123abcd`: needs maintainer decision**",
                     "**Review of the proof: needs maintainer decision**",
                     "This needs maintainer decision.", "", None]:
            with self.subTest(body=body):
                self.assertIsNone(inbox.verdict({"state": "COMMENTED", "body": body}))

    def test_an_empty_verdict_falls_back_to_the_review_state(self):
        self.assertEqual(inbox.verdict({"state": "APPROVED", "body": "**Review of `abcdef1`:** ready"}),
                         "approved")
        self.assertIsNone(inbox.verdict({"state": "COMMENTED", "body": "**Review of `abcdef1`:** ready"}))

    def test_approving_and_requesting_changes_are_verdicts_without_the_line(self):
        self.assertEqual(inbox.verdict({"state": "APPROVED", "body": ""}), "approved")
        self.assertEqual(inbox.verdict({"state": "CHANGES_REQUESTED", "body": "Two fixes."}),
                         "changes requested")
        # The line wins when there is one.
        self.assertEqual(inbox.verdict({"state": "APPROVED", "body": READY}), "ready")

    def test_the_authors_own_reviews_and_bots_give_no_verdict(self):
        found = asked(1, reviews=[("alice", 6, READY), (BOT, 7, READY)])
        pr = inbox.pull(found, "o/r")
        self.assertEqual([(v["login"], v["said"]) for v in pr["verdicts"]],
                         [("maint", "needs maintainer decision")])


class NeedHuman(unittest.TestCase):
    def test_a_review_that_asks_for_a_decision_puts_it_on(self):
        gh = Fake([asked(1)], roles=MAINT)
        log = inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("add", 1, NEED)])
        self.assertIn("#1: labelled `need human`, because the latest verdict, maint's, asks for a "
                      "maintainer's decision", log)

    def test_the_same_review_also_takes_it_out_of_the_inbox(self):
        gh = Fake([waiting(1, reviews=[("maint", 5, ASK)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1), ("add", 1, NEED)])

    def test_a_verdict_by_someone_without_triage_access_or_by_the_author_does_not(self):
        gh = Fake([asked(1), node(2, reviews=[("alice", 5, ASK)])], roles={"alice": "triage"})
        sweep(gh)
        self.assertNotIn(("add", 1, NEED), gh.writes)
        self.assertNotIn(("add", 2, NEED), gh.writes)

    def test_a_later_verdict_takes_it_off(self):
        gh = Fake([flagged(1, reviews=[("maint", 20, READY)]),
                   flagged(2, reviews=[("other", 20, "", "APPROVED")]),
                   flagged(3, reviews=[("maint", 20, "", "CHANGES_REQUESTED")])],
                  roles={"maint": "triage", "other": "maintain"})
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1, NEED), ("remove", 2, NEED), ("remove", 3, NEED)])
        self.assertIn('#1: no longer labelled `need human`, because the latest verdict, maint\'s, is "ready"',
                      log)

    def test_a_review_or_comment_without_a_verdict_leaves_it(self):
        gh = Fake([flagged(1, reviews=[("maint", 20, "One more thought.")], comments=[("maint", 21)])],
                  roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_a_later_verdict_that_asks_again_keeps_it(self):
        gh = Fake([flagged(1, reviews=[("maint", 20, READY), ("maint", 30, ASK)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_a_verdict_by_someone_who_lost_access_does_not_count(self):
        gh = Fake([flagged(1, reviews=[("left", 20, READY)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_labels_that_set_it_aside_take_it_off_while_they_are_on(self):
        answered = ["approved", "deferred", "awaiting-author", "batch queue", "building", "batch-building"]
        gh = Fake([flagged(i, labels=[name]) for i, name in enumerate(answered, 1)]
                  + [asked(9, labels=["approved"])], roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", i, NEED) for i in range(1, 7)])
        self.assertIn("#1: no longer labelled `need human`, because it is labelled `approved`", log)

    def test_it_comes_back_when_such_a_label_comes_off_whoever_put_it_on(self):
        # `building` goes on at 20, the workflow takes `need human` off at 21, and `building` comes
        # off at 40. As on the 347 labelled by hand on 29 Nov, a person may have put it on.
        for by in (BOT, "maint"):
            for name in ("building", "approved", "deferred", "batch queue"):
                with self.subTest(by=by, label=name):
                    events = [("on", NEED, 6, by), ("on", name, 20, "maint"), ("off", NEED, 21, BOT),
                              ("off", name, 40, "maint")]
                    gh = Fake([asked(1, events=events)], roles=MAINT)
                    inbox.sync(gh, 1)
                    self.assertEqual(gh.writes, [("add", 1, NEED)])

    def test_entering_review_again_takes_it_off_until_the_next_verdict(self):
        # `aa` at 20, the author's `ready` at 40: the pull request is back in the inbox.
        for by in (BOT, "maint"):
            with self.subTest(by=by):
                events = [("on", NEED, 6, by), ("on", "awaiting-author", 20, BOT), ("off", NEED, 21, BOT),
                          ("off", "awaiting-author", 40, BOT)]
                gh = Fake([asked(1, events=events)], roles=MAINT)
                log = inbox.sync(gh, 1)
                self.assertEqual(gh.writes, [("add", 1)])
                # Had the label stayed on, it would come off.
                stayed = asked(1, labels=[NEED], events=[("on", NEED, 6, by), ("ready", 40)])
                gh = Fake([stayed], roles=MAINT)
                log = inbox.sync(gh, 1)
                self.assertIn(("remove", 1, NEED), gh.writes)
                self.assertIn("#1: no longer labelled `need human`, because it entered review again, so it "
                              "is in the inbox", log)
                again = asked(1, events=[("on", NEED, 6, by), ("ready", 40)], reviews=[("maint", 50, ASK)])
                gh = Fake([again], roles=MAINT)
                inbox.sync(gh, 1)
                self.assertIn(("add", 1, NEED), gh.writes)

    def test_a_hand_removal_outlasts_such_a_label(self):
        events = [("on", NEED, 6, BOT), ("off", NEED, 10, "maint"), ("on", "approved", 20, "maint"),
                  ("off", "approved", 40, "maint")]
        gh = Fake([asked(1, events=events)], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [])

    def test_such_a_label_takes_off_one_put_on_by_hand_while_it_is_on(self):
        gh = Fake([asked(1, labels=[NEED, "approved"], events=[("on", "approved", 3, "maint"),
                                                               ("on", NEED, 8, "maint")])], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1, NEED)])

    def test_a_hand_change_wins_a_tie_with_a_verdict(self):
        gh = Fake([asked(1, events=[("on", NEED, 6, BOT), ("off", NEED, 5, "maint")])], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [])

    def test_drafts_batches_and_closed_pull_requests_lose_it(self):
        gh = Fake([flagged(1, draft=True), flagged(2, ref="batch/m1"), flagged(3, state="MERGED")],
                  roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1, NEED), ("remove", 2, NEED), ("remove", 3, NEED)])
        self.assertIn("#3: no longer labelled `need human`, because it is closed", log)

    def test_a_closed_pull_request_loses_it_in_its_own_run(self):
        gh = Fake([flagged(1, state="CLOSED")], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1, NEED)])

    def test_taken_off_by_hand_it_stays_off_until_the_next_verdict(self):
        took_off = asked(1, events=[("on", NEED, 6, BOT), ("off", NEED, 30, "maint")])
        gh = Fake([took_off], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [])
        self.assertEqual(inbox.need(gh, inbox.pull(took_off, "o/r")),
                         (None, "maint took it off by hand"))
        again = asked(1, events=[("on", NEED, 6, BOT), ("off", NEED, 30, "maint")],
                      reviews=[("maint", 40, ASK)])
        gh = Fake([again], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("add", 1, NEED)])

    def test_put_on_by_hand_it_stays_until_the_next_verdict(self):
        put_on = node(1, labels=[NEED], events=[("on", NEED, 3, "maint")])
        gh = Fake([put_on], roles=MAINT)
        sweep(gh)
        # It still goes in the inbox: putting the label on is not a response.
        self.assertEqual(gh.writes, [("add", 1)])
        self.assertEqual(inbox.need(gh, inbox.pull(put_on, "o/r")), (None, "maint put it on by hand"))
        later = node(1, labels=[NEED], events=[("on", NEED, 3, "maint")], reviews=[("maint", 9, READY)])
        gh = Fake([later], roles=MAINT)
        sweep(gh)
        self.assertIn(("remove", 1, NEED), gh.writes)

    def test_a_label_whose_verdict_was_not_read_stays(self):
        gh = Fake([node(1, labels=[NEED], events=[("on", NEED, 3, BOT)])], roles=MAINT)
        sweep(gh)
        self.assertNotIn(("remove", 1, NEED), gh.writes)
        self.assertEqual(inbox.need(gh, inbox.pull(gh.nodes[1], "o/r")),
                         (None, "no review read gives a verdict"))

    def test_fifty_reviews_by_someone_else_cannot_push_the_verdict_out(self):
        # The query reads the latest 50 reviews: here they are all the outsider's.
        outsider = [("mallory", 10 + i, "Nice.") for i in range(50)]
        found = flagged(1)
        found["reviews"]["nodes"] = asked(1, reviews=outsider)["reviews"]["nodes"][-50:]
        gh = Fake([found], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertNotIn(("remove", 1, NEED), gh.writes)

    def test_a_long_first_line_is_read_quickly(self):
        # Anyone can post a review. A pattern that backtracks would take hours on this.
        body = "**Review of abcdef1: " + " " * 60000 + "x"
        started = time.monotonic()
        self.assertIsNone(inbox.verdict({"state": "COMMENTED", "body": body}))
        pr = inbox.pull(node(1, reviews=[("mallory", 5, body)] * 3), "o/r")
        self.assertLess(time.monotonic() - started, 1.0)
        self.assertEqual(pr["verdicts"], [])
        # Only the start of the line is read, so a verdict past it is none.
        self.assertIsNone(inbox.verdict({"state": "COMMENTED",
                                         "body": "**Review of abcdef1:" + " " * 400 + "ready**"}))

    def test_a_failed_access_lookup_holds_up_only_need_human(self):
        gh = Fake([node(1, base="feature", labels=["alpoge"], reviews=[("rev", 5, ASK)])], roles=MAINT)
        gh.broken.add("rev")
        log = inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1, "alpoge")])
        self.assertTrue(gh.failed)
        self.assertIn("#1: `need human` left as it was, because could not read the access rev has to "
                      "o/r: 502", log)

    def test_fifty_reviews_cannot_bring_back_an_older_hand_change_either(self):
        outsider = [("mallory", 30 + i, "Nice.") for i in range(50)]
        # The workflow put it on at 21 for the verdict at 20, after maint's hand removal at 10.
        found = asked(1, minutes=20, labels=[NEED], events=[("off", NEED, 10, "maint"), ("on", NEED, 21, BOT)])
        found["reviews"]["nodes"] = asked(1, reviews=outsider)["reviews"]["nodes"][-50:]
        # And it took it off at 21 for a verdict at 20, after maint put it on at 10.
        other = asked(2, minutes=20, events=[("on", NEED, 10, "maint"), ("off", NEED, 21, BOT)])
        other["reviews"]["nodes"] = asked(2, reviews=outsider)["reviews"]["nodes"][-50:]
        # It entered review at 5, before the verdict the workflow labelled it for at 21.
        third = asked(3, minutes=20, labels=[NEED], events=[("ready", 5), ("on", NEED, 21, BOT)])
        third["reviews"]["nodes"] = asked(3, reviews=outsider)["reviews"]["nodes"][-50:]
        gh = Fake([found, other, third], roles=MAINT)
        for number in (1, 2, 3):
            inbox.sync(gh, number)
        self.assertEqual([w for w in gh.writes if w[-1] == NEED], [])

    def test_without_a_verdict_read_entering_review_after_the_last_change_takes_it_off(self):
        gh = Fake([node(1, labels=[NEED], events=[("on", NEED, 3, "maint"), ("ready", 9)])], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertIn(("remove", 1, NEED), gh.writes)

    def test_a_failed_label_lookup_holds_up_only_need_human(self):
        gh = Fake([asked(1, base="feature", labels=["alpoge"]), asked(2, base="alpoge"), asked(3)],
                  roles=MAINT)
        real = gh.call

        def call(method, path, payload=None):
            if method == "GET" and path == "labels/need%20human":
                gh.calls += 1
                return 502, None
            return real(method, path, payload)
        gh.call = call
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1, "alpoge"), ("add", 2, "alpoge")])
        self.assertTrue(gh.failed)
        self.assertEqual(sum("is put on no pull request this run" in line for line in log), 1)

    def test_a_hand_label_without_any_verdict_comes_back_after_such_a_label(self):
        for name in ("deferred", "building"):
            with self.subTest(label=name):
                events = [("on", NEED, 3, "maint"), ("on", name, 20, "maint"), ("off", NEED, 21, BOT),
                          ("off", name, 40, "maint")]
                gh = Fake([node(1, events=events, reviews=[("maint", 10, "Thoughts below.")])], roles=MAINT)
                inbox.sync(gh, 1)
                self.assertIn(("add", 1, NEED), gh.writes)

    def test_a_last_change_no_longer_read_keeps_the_label(self):
        # Fifty reviews by the author, and 100 newer label events pushing the label's own out.
        reviews = [("alice", 10 + i, "More.") for i in range(50)]
        events = [("on" if i % 2 else "off", "documentation", 100 + i, BOT) for i in range(100)]
        found = node(1, labels=[NEED], reviews=reviews, events=[("ready", 5)] + events)
        found["timelineItems"]["nodes"] = found["timelineItems"]["nodes"][-100:]
        gh = Fake([found], roles=MAINT)
        self.assertEqual(inbox.need(gh, inbox.pull(found, "o/r")), (None, "no review read gives a verdict"))

    def test_a_failed_label_lookup_fails_a_dry_run_too(self):
        gh = Fake([asked(1)], roles=MAINT, dry_run=True)
        real = gh.call

        def call(method, path, payload=None):
            if method == "GET" and path == "labels/need%20human":
                return 502, None
            return real(method, path, payload)
        gh.call = call
        with contextlib.redirect_stdout(io.StringIO()):
            inbox.sync(gh, 1)
        self.assertTrue(gh.failed)

    def test_on_a_branch_with_no_inbox_entering_review_keeps_it(self):
        gh = Fake([asked(1, base="feature", labels=[NEED], events=[("on", NEED, 6, BOT), ("ready", 40)])],
                  roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [])

    def test_putting_it_on_or_taking_it_off_is_not_a_response_for_the_inbox(self):
        pr = inbox.pull(waiting(1, events=[("on", NEED, 3, "maint"), ("off", NEED, 4, "maint")]), "o/r")
        self.assertEqual(pr["responses"], [])
        self.assertEqual(pr["marked"]["on"], False)

    def test_a_verdict_that_lands_during_the_sweep_is_read_again(self):
        gh = Fake([asked(1)], roles=MAINT)
        gh.later[1] = asked(1, reviews=[("maint", 20, READY)])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_closed_pull_requests_that_kept_it_lose_it(self):
        gh = Fake([flagged(1, state="CLOSED"), flagged(2)], roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1, NEED)])
        self.assertIn("1 open pull requests are labelled `need human`", log)

    def test_changes_count_towards_the_limit_of_a_sweep(self):
        gh = Fake([asked(i, labels=[]) for i in range(1, 6)], roles=MAINT)
        with mock.patch.object(inbox, "CHANGES", 2):
            log = sweep(gh)
        self.assertEqual(gh.writes, [("add", 1, NEED), ("add", 2, NEED)])
        self.assertIn("3 more pull requests need their labels changed: the next sweep carries on", log)

    def test_a_missing_label_fails_the_run_but_stops_nothing_else(self):
        gh = Fake([asked(1), asked(2), node(3), waiting(4, state="CLOSED")], roles=MAINT)
        gh.missing.add(NEED)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("add", 3), ("remove", 4)])
        self.assertTrue(gh.failed)
        self.assertEqual(gh.label_reads, 2)
        self.assertEqual(sum("there is no `need human` label" in line for line in log), 1)
        self.assertIn("`need human` is put on no pull request this run, because there is no `need human` "
                      "label in o/r. Was it renamed?", log)
        # Taking it off needs no label to exist.
        gh = Fake([flagged(5, labels=["approved"])], roles=MAINT)
        gh.missing.add(NEED)
        inbox.sync(gh, 5)
        self.assertEqual((gh.writes, gh.label_reads), ([("remove", 5, NEED)], 0))


WAITING = inbox.WAITING


def handed_back(number=1, *, labels=(), comments=(), reviews=(), events=(), **more):
    """A pull request by alice that maint reviewed at 2 and handed back with `aa`: the review
    commands workflow put `awaiting-author` on at 3, and the inbox took itself off at 4."""
    return node(number, labels=[WAITING, *labels], comments=[("maint", 2), *comments],
                reviews=[("maint", 2), *reviews],
                events=[("on", INBOX, 1, BOT), ("on", WAITING, 3, BOT), ("off", INBOX, 4, BOT), *events],
                **more)


def answered(number=1, *, labels=(), comments=(), events=(), **more):
    """As `handed_back`, after alice replied at 10 and the workflow put it in the inbox at 11."""
    return handed_back(number, labels=[INBOX, *labels], comments=[("alice", 10), *comments],
                       events=[("on", INBOX, 11, BOT), *events], **more)


class AuthorReplies(unittest.TestCase):
    def test_reads_the_authors_latest_reply_since_the_label_went_on(self):
        found = handed_back(comments=[("alice", 1), ("alice", 10), ("maint", 15), ("bob", 16)],
                            reviews=[("alice", 12)], events=[("reopened", 14, "alice"), ("reopened", 17, "maint")])
        self.assertEqual(inbox.pull(found, "o/r")["replied"], T0 + datetime.timedelta(minutes=14))
        # Before the label went on, or by someone else, nothing counts.
        found = handed_back(comments=[("alice", 1), ("bob", 10)], events=[("reopened", 11, "maint")])
        self.assertIsNone(inbox.pull(found, "o/r")["replied"])
        # When the label went on is older than the timeline events read, so no reply is known.
        found = node(1, labels=[WAITING], comments=[("alice", 10)])
        self.assertIsNone(inbox.pull(found, "o/r")["replied"])

    def test_a_reply_puts_it_back_with_the_label_left_on(self):
        gh = Fake([handed_back(comments=[("alice", 10)])], roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])
        self.assertIn("#1: put in the inbox, because its author replied while it is labelled "
                      "`awaiting-author`", log)

    def test_in_its_own_run_too(self):
        gh = Fake([handed_back(comments=[("alice", 10)])], roles=MAINT)
        self.assertEqual(inbox.sync(gh, 1), ["#1: put in the inbox, because its author replied while it "
                                             "is labelled `awaiting-author`"])

    def test_a_review_reopening_or_marking_ready_by_the_author_counts_too(self):
        gh = Fake([handed_back(1, reviews=[("alice", 10)]),
                   handed_back(2, events=[("reopened", 10, "alice")]),
                   handed_back(3, events=[("ready", 10, "alice")]),
                   handed_back(4, events=[("reopened", 10, "maint")]),
                   handed_back(5, events=[("ready", 10, "maint")])], roles=MAINT)
        sweep(gh)
        # A maintainer who reopens it or marks it ready has not been asked anything.
        self.assertEqual(gh.writes, [("add", 1), ("add", 2), ("add", 3)])

    def test_without_a_reply_since_the_label_went_on_it_stays_out(self):
        gh = Fake([handed_back(1), handed_back(2, comments=[("alice", 2)]),
                   handed_back(3, comments=[("bob", 10)], reviews=[("stranger", 11)])],
                  roles=MAINT)
        log = inbox.sync(gh, 1)
        self.assertEqual(log, ["#1: left as it was, because it is labelled `awaiting-author`"])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_a_response_after_the_reply_takes_it_out(self):
        for response in ({"comments": [("maint", 12)]}, {"reviews": [("maint", 12)]},
                         {"events": [("on", "perf", 12, "maint")]}):
            with self.subTest(response=response):
                gh = Fake([answered(**response)], roles=MAINT)
                sweep(gh)
                self.assertEqual(gh.writes, [("remove", 1)])
        # Until then it waits, and replies by the author do not take it out.
        gh = Fake([answered(comments=[("alice", 12)])], roles=MAINT)
        self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because it is waiting for a response"])
        self.assertEqual(gh.writes, [])

    def test_someone_else_reopening_it_after_an_answer_keeps_it_out(self):
        # maint answered at 12, and then reopened it or marked it ready at 14.
        for kind in ("reopened", "ready"):
            with self.subTest(kind=kind):
                found = handed_back(comments=[("alice", 10), ("maint", 12)],
                                    events=[("on", INBOX, 11, BOT), ("off", INBOX, 13, BOT), (kind, 14, "maint")])
                gh = Fake([found], roles=MAINT)
                self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because maint commented"])
                self.assertEqual(gh.writes, [])

    def test_a_new_reply_after_an_answer_puts_it_back(self):
        found = handed_back(comments=[("alice", 10), ("maint", 12), ("alice", 20)],
                            events=[("on", INBOX, 11, BOT), ("off", INBOX, 13, BOT)])
        gh = Fake([found], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1)])

    def test_a_person_who_took_it_out_is_followed_until_the_next_reply(self):
        took_out = handed_back(comments=[("alice", 10)],
                               events=[("on", INBOX, 11, BOT), ("off", INBOX, 12, "maint")])
        gh = Fake([took_out], roles=MAINT)
        self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because maint took it out of the inbox"])
        again = handed_back(comments=[("alice", 10), ("alice", 20)],
                            events=[("on", INBOX, 11, BOT), ("off", INBOX, 12, "maint")])
        gh = Fake([again], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("add", 1)])

    def test_handing_it_back_again_takes_it_out(self):
        # `aa` once more, on a label that is still on: the comment is a response.
        gh = Fake([answered(comments=[("maint", 20)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])
        # `ready` took the label off at 15 and `aa` put it on again at 25: the reply at 10 is old.
        gh = Fake([answered(events=[("off", WAITING, 15, BOT), ("on", WAITING, 25, BOT)])], roles=MAINT)
        log = sweep(gh)
        self.assertEqual(gh.writes, [("remove", 1)])
        self.assertIn("#1: taken out of the inbox, because it is labelled `awaiting-author`", log)

    def test_ready_then_the_label_coming_off_keeps_it_in(self):
        # The inbox run for the `ready` comment can come before the review commands workflow has
        # taken the label off, and the reply puts it in. Taking the label off then changes nothing.
        gh = Fake([handed_back(comments=[("alice", 10)])], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("add", 1)])
        after = node(1, labels=[INBOX], comments=[("maint", 2), ("alice", 10)], reviews=[("maint", 2)],
                     events=[("on", INBOX, 1, BOT), ("on", WAITING, 3, BOT), ("off", INBOX, 4, BOT),
                             ("on", INBOX, 10, BOT), ("off", WAITING, 10, BOT)])
        gh = Fake([after], roles=MAINT)
        self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because it is waiting for a response"])
        self.assertEqual(gh.writes, [])

    def test_the_other_labels_that_keep_it_out_still_do(self):
        gh = Fake([handed_back(1, labels=["batch queue"], comments=[("alice", 10)]),
                   handed_back(2, draft=True, comments=[("alice", 10)]),
                   handed_back(3, ref="batch/m1", home="o/r", comments=[("alice", 10)])], roles=MAINT)
        self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because it is labelled `batch queue`"])
        sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_a_reply_does_not_bring_back_need_human(self):
        # maint asked for a decision at 2, and `awaiting-author` took `need human` off at 4: the
        # hand-back at 3 answered that verdict.
        found = handed_back(reviews=[("maint", 2, ASK)], comments=[("alice", 10)],
                            events=[("on", NEED, 2, BOT), ("off", NEED, 4, BOT)])
        gh = Fake([found], roles=MAINT)
        inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("add", 1)])
        self.assertEqual(inbox.need(gh, inbox.pull(found, "o/r")), (None, "it is labelled `awaiting-author`"))

    def test_a_review_after_the_reply_can_ask_for_a_decision(self):
        gh = Fake([answered(reviews=[("maint", 12, ASK)])], roles=MAINT)
        log = inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1), ("add", 1, NEED)])
        self.assertIn("#1: labelled `need human`, because the latest verdict, maint's, asks for a "
                      "maintainer's decision", log)
        # It stays: `awaiting-author` no longer takes it off.
        later = dict(labels=[NEED], reviews=[("maint", 12, ASK)],
                     events=[("on", INBOX, 11, BOT), ("off", INBOX, 13, BOT), ("on", NEED, 13, BOT)])
        gh = Fake([handed_back(comments=[("alice", 10)], **later)], roles=MAINT)
        inbox.sync(gh, 1)
        sweep(gh)
        self.assertEqual(gh.writes, [])
        # A further reply puts it back in the inbox, and the question still stands.
        gh = Fake([handed_back(comments=[("alice", 10), ("alice", 20)], **later)], roles=MAINT)
        self.assertEqual(inbox.sync(gh, 1), ["#1: put in the inbox, because its author replied while it "
                                             "is labelled `awaiting-author`"])
        self.assertEqual(gh.writes, [("add", 1)])

    def test_a_verdict_given_while_the_label_was_on_counts_once_the_author_replies(self):
        gh = Fake([handed_back(1, reviews=[("maint", 5, ASK)]),
                   handed_back(2, reviews=[("maint", 5, ASK)], comments=[("alice", 10)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 2), ("add", 2, NEED)])

    def test_need_human_put_on_by_hand_after_the_reply_stays(self):
        gh = Fake([answered(labels=[NEED], events=[("on", NEED, 12, "maint")])], roles=MAINT)
        # Putting it on is not a response, so the pull request stays in the inbox too.
        self.assertEqual(inbox.sync(gh, 1), ["#1: left as it was, because it is waiting for a response"])
        self.assertEqual(gh.writes, [])

    def test_on_a_branch_with_no_inbox_a_reply_changes_nothing(self):
        # `awaiting-author` still takes `need human` off, as it did before the reply.
        gh = Fake([handed_back(base="feature", labels=[NEED], comments=[("alice", 10)],
                               reviews=[("maint", 12, ASK)])], roles=MAINT)
        log = inbox.sync(gh, 1)
        self.assertEqual(gh.writes, [("remove", 1, NEED)])
        self.assertIn("#1: no longer labelled `need human`, because it is labelled `awaiting-author`", log)

    def test_the_alpoge_inbox_follows_the_same_rules(self):
        gh = Fake([handed_back(base="alpoge", labels=["alpoge"], comments=[("alice", 10)])], roles=MAINT)
        sweep(gh)
        self.assertEqual(gh.writes, [("add", 1, "alpoge-inbox")])


class Failures(unittest.TestCase):
    def test_missing_label_stops_a_real_run(self):
        gh = Fake([node(1)], label=False)
        with self.assertRaises(inbox.Refused):
            sweep(gh)
        self.assertEqual(gh.writes, [])

    def test_missing_label_is_reported_by_a_dry_run(self):
        gh = Fake([node(1)], label=False, dry_run=True)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            log = sweep(gh)
        self.assertEqual(gh.writes, [])
        self.assertEqual(out.getvalue(), f"would add {INBOX} on #1\n")
        self.assertTrue(log[0].startswith("there is no `inbox` label yet"))

    def test_unknown_pull_request_is_refused(self):
        with self.assertRaises(inbox.Refused):
            inbox.sync(Fake([]), 7)


class Gh(unittest.TestCase):
    """The real GitHub class, with `gh` itself stood in for."""

    def answering(self, stdout, code=0):
        gh = inbox.GitHub("o/r")
        gh.run = lambda args, payload=None: subprocess.CompletedProcess(args, code, stdout, b"oops")
        return gh

    def test_rest_status_body_and_allowance_are_read(self):
        gh = self.answering(b"HTTP/2.0 200 OK\r\nX-Ratelimit-Remaining: 812\r\n\r\n{\"name\": \"inbox\"}")
        self.assertEqual(gh.call("GET", "labels/inbox"), (200, {"name": "inbox"}))
        self.assertEqual(gh.remaining, 812)

    def test_rest_error_status_is_returned(self):
        gh = self.answering(b"HTTP/2.0 404 Not Found\r\n\r\n{\"message\": \"Not Found\"}", code=1)
        self.assertFalse(gh.label_exists())

    def test_rest_without_an_answer_raises(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(RuntimeError):
            self.answering(b"", code=1).call("GET", "labels/inbox")

    def test_graphql_errors_raise_even_with_data(self):
        body = json.dumps({"data": {"repository": None}, "errors": [{"message": "bad"}]}).encode()
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(RuntimeError) as caught:
            self.answering(body, code=1).pull(1)
        self.assertIn("bad", str(caught.exception))

    def test_graphql_internal_error_retries_the_same_read_once(self):
        internal = subprocess.CompletedProcess([], 1, b'{"data":null,"errors":[{"type":"INTERNAL"}]}', b"")
        success = subprocess.CompletedProcess([], 0, b'{"data":{"repository":{"pullRequest":null}}}', b"")
        for last in (success, internal):
            with self.subTest(last=last.returncode), mock.patch.object(inbox._rest.time, "sleep") as sleep:
                gh = inbox.GitHub("o/r")
                gh.run = mock.Mock(side_effect=[internal, last])
                with contextlib.redirect_stderr(io.StringIO()):
                    if last is success:
                        self.assertIsNone(gh.pull(1))
                    else:
                        with self.assertRaisesRegex(RuntimeError, "INTERNAL"):
                            gh.pull(1)
                self.assertEqual(gh.queries, 2)
                self.assertEqual(gh.run.call_args_list[0], gh.run.call_args_list[1])
                sleep.assert_called_once()

    def test_a_body_that_is_not_json_still_gives_the_status(self):
        gh = self.answering(b"HTTP/2.0 502 Bad Gateway\r\n\r\n<html>oops</html>", code=1)
        self.assertEqual(gh.call("GET", "labels/inbox"), (502, None))

    def test_graphql_without_data_raises(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(RuntimeError):
            self.answering(json.dumps({"data": None}).encode()).pull(1)

    def test_a_label_write_refused_by_the_rate_limit_stops_the_run(self):
        gh = self.answering(b"HTTP/2.0 403 Forbidden\r\n\r\n{\"message\": \"API rate limit exceeded\"}", code=1)
        with self.assertRaises(inbox.Refused):
            gh.label(7, True)


class RefusedWrites(unittest.TestCase):
    """A write GitHub refuses, with the sweep started by `main` as the workflow starts it."""

    def refuse(self, gh, number, status, message):
        """GitHub answers `status` to every write to the labels of #`number`."""
        answer = gh.call

        def call(method, path, payload=None):
            if method != "GET" and path.startswith(f"issues/{number}/labels"):
                gh.calls += 1
                return status, {"message": message}
            return answer(method, path, payload)
        gh.call = call

    def run_main(self, gh):
        with tempfile.TemporaryDirectory() as folder:
            summary = Path(folder) / "summary.md"
            argv = ["inbox-sync.py", "--repo", "o/r", "--summary", str(summary)]
            with mock.patch.object(inbox, "GitHub", lambda repo, dry_run=False: gh), \
                    mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()), \
                    self.assertRaises(SystemExit) as stop:
                inbox.main()
            return stop.exception.code, summary.read_text()

    def test_a_refusal_for_the_rate_limit_keeps_what_was_done_before_it(self):
        gh = Fake([node(1), node(2), node(3)])
        self.refuse(gh, 2, 403, "API rate limit exceeded for installation")
        code, summary = self.run_main(gh)
        self.assertEqual(code, 1)
        self.assertEqual(gh.writes, [("add", 1)])
        lines = summary.splitlines()
        self.assertEqual(lines[0], "- #1: put in the inbox, because it is waiting for a response")
        self.assertIn("GitHub's rate limit refused POST issues/2/labels", lines[1])
        self.assertIn("requests to GitHub", lines[2])

    def test_another_refusal_skips_that_pull_request_and_fails_the_run(self):
        gh = Fake([node(1), node(2), node(3)])
        self.refuse(gh, 2, 422, "Validation Failed")
        code, summary = self.run_main(gh)
        self.assertEqual(code, 1)
        self.assertEqual(gh.writes, [("add", 1), ("add", 3)])
        self.assertIn("- #2: skipped, because could not add inbox on #2: 422\n", summary)
        self.assertIn("- #3: put in the inbox, because it is waiting for a response\n", summary)


if __name__ == "__main__":
    unittest.main()
