#!/usr/bin/env python3
"""Read claim history, linked PRs, and apply bot decisions through GitHub GraphQL."""
from __future__ import annotations

import io
import json
import os
import re
import sys
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

LABELS = ("claim", "claim-granted", "claim-conflict")
TRUSTED_PR_REPOS = (
    "leanprover-community/mathlib4",
    "TauCetiProject/TauCeti",
)
BORS_MERGED_PREFIX = "[Merged by Bors]"
ATTEMPTS = 4
GATEWAY_ATTEMPTS = 4
GATEWAY_DELAY = 20
CLAIM_TITLE_RE = re.compile(r"^Claim (T\d{4,})$")
COMMENT_FIELDS = "databaseId body createdAt author { login __typename }"


def rate_limit_delay(error: HTTPError, attempt: int) -> int | None:
    if error.code not in (403, 429):
        return None
    headers = error.headers
    retry = headers.get("Retry-After", "")
    reset = headers.get("X-RateLimit-Reset", "")
    exhausted = headers.get("X-RateLimit-Remaining") == "0"
    if not (
        error.code == 429
        or retry.isdigit()
        or exhausted
        or b"rate limit" in error.read().lower()
    ):
        return None
    delays = [int(retry)] if retry.isdigit() else []
    if exhausted and reset.isdigit():
        delays.append(max(1, int(reset) - int(time.time()) + 1))
    return max(delays) if delays else 60 * 2**attempt


def wait_for_rate_limit(error: HTTPError, attempt: int, action: str) -> None:
    delay = rate_limit_delay(error, attempt)
    if delay is None or attempt == ATTEMPTS - 1:
        raise error
    error.close()
    print(f"GitHub rate limit (HTTP {error.code}). {action} after {delay}s.", file=sys.stderr, flush=True)
    time.sleep(delay)


def retry_rate_limited(operation, action: str):
    for attempt in range(ATTEMPTS):
        try:
            return operation()
        except HTTPError as error:
            wait_for_rate_limit(error, attempt, action)


class ClaimsGraphQL:
    """GraphQL snapshot reader and batched mutation writer for task claims."""

    def __init__(self, repo: str, token: str, *, dry_run: bool = False):
        self.repo_full = repo
        self.owner, self.repo = repo.split("/", 1)
        self.token = token
        self.dry_run = dry_run
        self.issues: dict[int, dict] = {}
        self.comments: dict[int, list[dict]] = {}
        self.labels: dict[str, str] = {}
        self.writes: list[str] = []

    def query(self, query: str, **variables):
        request = Request(
            "https://api.github.com/graphql",
            headers={
                "Authorization": "Bearer " + self.token,
                "Content-Type": "application/json",
                "User-Agent": "rh-task-claims",
            },
            data=json.dumps({"query": query, "variables": variables}).encode(),
        )
        with urlopen(request, timeout=45) as response:
            result = json.load(response)
            if errors := result.get("errors"):
                body = json.dumps(errors).encode()
                if b"rate limit" in body.lower() or b"RATE_LIMITED" in body:
                    raise HTTPError(
                        request.full_url, 429, "GitHub GraphQL rate limit",
                        response.headers, io.BytesIO(body),
                    )
                raise RuntimeError("; ".join(error["message"] for error in errors))
            return result["data"]

    def read_query(self, query: str, **variables):
        for attempt in range(GATEWAY_ATTEMPTS):
            try:
                return retry_rate_limited(lambda: self.query(query, **variables), "Retrying GraphQL read")
            except HTTPError as error:
                if error.code not in (502, 503, 504) or attempt == GATEWAY_ATTEMPTS - 1:
                    raise
                error.close()
                print(f"GitHub gateway error (HTTP {error.code}). Retrying GraphQL read.", file=sys.stderr, flush=True)
                time.sleep(GATEWAY_DELAY * (attempt + 1))

    def _all_labels(self, issue: dict) -> list[dict]:
        """Read all labels on an issue, paginating beyond the initial page if needed."""
        page = issue["labels"]
        nodes = list(page["nodes"])
        info = page["pageInfo"]
        while info["hasNextPage"]:
            page = self.read_query(
                """
                query($id:ID!, $after:String) {
                  node(id:$id) { ... on Issue {
                    labels(first:50, after:$after) {
                      pageInfo { endCursor hasNextPage }
                      nodes { name }
                    }
                  } }
                }
                """,
                id=issue["id"],
                after=info["endCursor"],
            )["node"]["labels"]
            nodes.extend(page["nodes"])
            info = page["pageInfo"]
        return nodes

    def _all_comments(self, issue: dict) -> list[dict]:
        """Read all comments on an issue, paginating backwards if needed."""
        collected: list[dict] = []
        page = issue["comments"]
        while True:
            collected.extend(page["nodes"])
            info = page["pageInfo"]
            if not info["hasPreviousPage"]:
                return collected
            page = self.read_query(
                """
                query($id:ID!, $before:String) {
                  node(id:$id) { ... on Issue {
                    comments(last:100, before:$before) {
                      pageInfo { startCursor hasPreviousPage }
                      nodes { %s }
                    }
                  } }
                }
                """ % COMMENT_FIELDS,
                id=issue["id"],
                before=info["startCursor"],
            )["node"]["comments"]

    def _pr_ref(self, pr: dict) -> str | None:
        """`#N` for a pull request in this repository, `owner/name#N` for one in a trusted
        repository, None for any other."""
        repo_name = (pr.get("repository") or {}).get("nameWithOwner", "").casefold()
        if repo_name == self.repo_full.casefold():
            return f"#{pr['number']}"
        for trusted in TRUSTED_PR_REPOS:
            if repo_name == trusted.casefold():
                return f"{trusted}#{pr['number']}"
        return None

    @staticmethod
    def _linked_prs(issue: dict) -> list[dict]:
        """Pull requests that link the issue, with a closing keyword or by mentioning it."""
        prs = [node for node in (issue.get("closedByPullRequestsReferences") or {}).get("nodes") or [] if node]
        for item in (issue.get("timelineItems") or {}).get("nodes") or []:
            source = (item or {}).get("source") or {}
            if source.get("__typename") == "PullRequest":
                prs.append(source)
        return prs

    def _open_linked_prs(self, issue: dict) -> list[str]:
        """Open pull requests in this repository or a trusted one that link the issue."""
        return sorted({
            ref for pr in self._linked_prs(issue)
            if pr.get("state") == "OPEN" and (ref := self._pr_ref(pr))
        })

    def _landed_prs(self, issue: dict) -> list[str]:
        """Pull requests in this repository or a trusted one that link the issue and have landed.

        A pull request here lands in a batch: GitHub marks it merged but does not close the issues
        it names. mathlib4 lands pull requests through Bors, which closes them unmerged with a
        `[Merged by Bors]` title.
        """
        return sorted({
            ref for pr in self._linked_prs(issue)
            if (
                pr.get("state") == "MERGED"
                or (pr.get("state") == "CLOSED" and (pr.get("title") or "").startswith(BORS_MERGED_PREFIX))
            )
            and (ref := self._pr_ref(pr))
        })

    def snapshot(self) -> bool:
        """Load open claim issues. Returns False if none of the claim labels exists yet, and fails
        if only some of them do."""
        started = time.monotonic()
        issue_pages = 0
        scanned_issues = 0
        query = """
        query($owner:String!, $repo:String!, $after:String) {
          repository(owner:$owner, name:$repo) {
            claim: label(name:"claim") { id }
            granted: label(name:"claim-granted") { id }
            conflict: label(name:"claim-conflict") { id }
            issues(states:OPEN, first:100, after:$after) {
              pageInfo { endCursor hasNextPage }
              nodes {
                id number title createdAt updatedAt
                author { login }
                labels(first:20) { pageInfo { endCursor hasNextPage } nodes { name } }
                comments(last:10) { pageInfo { startCursor hasPreviousPage } nodes { %s } }
                closedByPullRequestsReferences(first:20, includeClosedPrs:true) {
                  nodes {
                    number state title
                    repository { nameWithOwner }
                  }
                }
                timelineItems(itemTypes:[CROSS_REFERENCED_EVENT], last:20) {
                  nodes {
                    ... on CrossReferencedEvent {
                      source {
                        __typename
                        ... on PullRequest {
                          number state title
                          repository { nameWithOwner }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
        """ % COMMENT_FIELDS
        after = None
        while True:
            data = self.read_query(query, owner=self.owner, repo=self.repo, after=after)["repository"]
            missing = [
                name for name, key in zip(LABELS, ("claim", "granted", "conflict"))
                if not data.get(key)
            ]
            if len(missing) == len(LABELS):
                print(
                    "::warning::None of the claim labels exists yet. "
                    "Create them (see TASKS.md) to activate the claim bot.",
                    flush=True,
                )
                return False
            if missing:
                raise RuntimeError(
                    f"Missing repository label(s): {', '.join(missing)}. The claim bot needs all three; "
                    "create the missing one(s) as in TASKS.md."
                )
            self.labels = {name: data[key]["id"] for name, key in zip(LABELS, ("claim", "granted", "conflict"))}
            issue_page = data["issues"]
            issue_pages += 1
            scanned_issues += len(issue_page["nodes"])
            for issue in issue_page["nodes"]:
                labels = self._all_labels(issue)
                if not (
                    CLAIM_TITLE_RE.fullmatch(issue["title"])
                    or any(label["name"] in LABELS for label in labels)
                ):
                    continue
                number = issue["number"]
                history = self._all_comments(issue)
                self.issues[number] = {
                    "id": issue["id"],
                    "number": number,
                    "title": issue["title"],
                    "created_at": issue["createdAt"],
                    "updated_at": issue["updatedAt"],
                    "labels": labels,
                    "user": {"login": (issue.get("author") or {}).get("login")},
                    "open_prs": self._open_linked_prs(issue),
                    "landed_prs": self._landed_prs(issue),
                }
                self.comments[number] = [
                    {
                        "id": comment["databaseId"],
                        "body": comment["body"],
                        "created_at": comment["createdAt"],
                        "is_bot": bool(
                            comment.get("author")
                            and comment["author"]["__typename"] == "Bot"
                            and comment["author"]["login"] in ("github-actions", "github-actions[bot]")
                        ),
                        "author": (comment.get("author") or {}).get("login") or "",
                    }
                    for comment in history
                ]
            info = issue_page["pageInfo"]
            if not info["hasNextPage"]:
                break
            after = info["endCursor"]
        elapsed = time.monotonic() - started
        print(
            f"Claim snapshot read {scanned_issues} open issues across {issue_pages} page(s) "
            f"in {elapsed:.1f}s, retaining {len(self.issues)} claim issue(s).",
            flush=True,
        )
        return True

    def queue(self, route: str, method: str, body=None) -> None:
        closing = re.fullmatch(r"/issues/(\d+)", route)
        if closing and method == "PATCH" and (body or {}).get("state") == "closed":
            reason_map = {"not_planned": "NOT_PLANNED", "completed": "COMPLETED"}
            reason = reason_map.get((body or {}).get("state_reason", "not_planned"))
            if reason is not None:
                node = json.dumps(self.issues[int(closing[1])]["id"])
                self.writes.append(f"closeIssue(input:{{issueId:{node},stateReason:{reason}}}){{clientMutationId}}")
                return
        match = re.fullmatch(r"/issues/(\d+)/(labels|comments)(?:/([a-z-]+))?", route)
        if not match:
            raise ValueError(f"Unsupported mutation route: {method} {route}")
        number, path, label = match.groups()
        node = json.dumps(self.issues[int(number)]["id"])
        if path == "comments":
            mutation = f"addComment(input:{{subjectId:{node},body:{json.dumps(body['body'])}}}){{clientMutationId}}"
        elif method == "DELETE":
            mutation = (
                f"removeLabelsFromLabelable(input:{{labelableId:{node},"
                f"labelIds:[{json.dumps(self.labels[label])}]}}){{clientMutationId}}"
            )
        else:
            ids = ",".join(json.dumps(self.labels[name]) for name in body["labels"])
            mutation = f"addLabelsToLabelable(input:{{labelableId:{node},labelIds:[{ids}]}}){{clientMutationId}}"
        self.writes.append(mutation)

    def apply(self) -> None:
        if self.dry_run:
            print(f"[dry-run] Would apply {len(self.writes)} mutation(s) across {len(self.issues)} claim(s):", flush=True)
            for item in self.writes:
                print(f"  {item}", flush=True)
            return
        started = time.monotonic()
        applied = 0
        try:
            for offset in range(0, len(self.writes), 8):
                batch = self.writes[offset : offset + 8]
                self.query("mutation{" + "\n".join(f"m{i}:{item}" for i, item in enumerate(batch)) + "}")
                applied += len(batch)
        finally:
            elapsed = time.monotonic() - started
            print(
                f"Claim mutation batches succeeded for {applied} of {len(self.writes)} queued change(s) "
                f"in {elapsed:.1f}s.",
                flush=True,
            )
        print(f"Reconciled {len(self.issues)} claim(s) with {len(self.writes)} change(s).", flush=True)


def run_reconcile(planner, *, dry_run: bool = False) -> None:
    for attempt in range(ATTEMPTS):
        transport = ClaimsGraphQL(
            os.environ["GITHUB_REPOSITORY"],
            os.environ["GITHUB_TOKEN"],
            dry_run=dry_run,
        )
        if not transport.snapshot():
            return
        planner(
            issues=list(transport.issues.values()),
            comments_by_issue=transport.comments,
            mutate=transport.queue,
        )
        try:
            transport.apply()
            return
        except HTTPError as error:
            if error.code in (502, 503, 504) and attempt < ATTEMPTS - 1:
                error.close()
                print(
                    f"GitHub gateway error (HTTP {error.code}) while applying changes. Rechecking all claims.",
                    file=sys.stderr,
                    flush=True,
                )
                time.sleep(GATEWAY_DELAY * (attempt + 1))
                continue
            wait_for_rate_limit(error, attempt, "Rechecking all claims")
