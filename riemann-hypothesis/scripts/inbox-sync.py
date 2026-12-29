#!/usr/bin/env python3
"""Keep the `inbox` and `need human` labels on the pull requests that are waiting for a maintainer.

The inbox workflow runs this from its trusted checkout: for one pull request when it is opened,
reopened, marked ready, turned back into a draft, commented on, reviewed, relabelled or closed,
and for every open pull request every fifteen minutes. Nothing from a pull request is checked out or run.
Everything is read from GitHub's API, and the only things written are labels.

Each branch that pull requests are based on has an inbox label of its own (`INBOXES`): `inbox` for
`main`, and `alpoge-inbox` for `alpoge` (see below). A pull request based on another branch is in
no inbox. A pull request can be in its branch's inbox when it is open, is not a draft, is not a
batch, and carries none of `batch queue`, `building`, `batch-building` and `awaiting-author` (named
in `batch-labels.py`), the last unless its author has replied since it went on (see below). A
batch is a pull request from a branch of this repository named `batch/...`. One from a `batch/...`
branch of a fork is not a batch, and can be in the inbox like any other pull request (see
`holds_batch` in `batch-labels.py`). When `batch-building` comes off an open pull request, it goes
back in the inbox unless someone has responded since it entered review: that label's changes, and
the inbox taking it out meanwhile, are a bot's and do not count.

A pull request enters review when it is opened, reopened or marked ready, and again when
`awaiting-author` comes off it: its author commented `ready` (see review-commands.yml), or a
maintainer took the label off by hand. It belongs in the inbox until someone with triage access or
more responds to it after that: a comment, such as `aa`, a review or a review comment, or a
change to its labels other than the ones label-pr.yml keeps up to date. Responses by the pull
request's author or by a bot do not count.

An author whose pull request was handed back with `awaiting-author` may answer the review instead
of commenting `ready`: to disagree with it, to ask what it wants or to say what they changed. So
once the author comments on it, reviews it, reopens it or marks it ready for review after the
label last went on, it is in the inbox again with the label left on, until someone with triage
access responds after the author's latest reply. A push alone does not count, since the author may
still be working, and nor does anything someone else does. The label then no longer takes `need
human` off (see below): a verdict given before it went on stays answered by it, but a later one,
such as a review of the reply, can put `need human` on, and a further reply does not take it off.
On a branch with no inbox a reply changes nothing.

A maintainer who takes `inbox` off by hand is not overruled until the pull request enters review
again. One who puts it back asks for another look: it then stays until the next response, not
counting their own in the ten minutes after, which usually just say why.

The inbox is for a first response. A review can also say that the next step is a maintainer's
decision, and `need human` marks the pull requests where that is the latest word. A review gives a
verdict in its first line, "**Review of `<commit>`: <verdict>**" or, for a later look,
"**Follow-up on `<commit>`: <verdict>**", and a review that approves or requests changes gives one
without that line. Only verdicts by someone with triage access or more count, and not the author's.
An open pull request has the label when its latest verdict is "needs maintainer decision". A later
verdict that says something else takes it off, and so does the pull request entering review again,
since it is then in the inbox: it stays off until the next verdict. (On a branch with no inbox,
entering review again changes nothing.) Being a draft or a batch, or carrying `approved`, `deferred`
or a label that keeps a pull request out of the inbox, takes it off while that lasts, and it comes
back when one of those labels comes off, except `awaiting-author`, whose coming off is the pull
request entering review again. Only the latest 50 reviews are read. When all 50 give no verdict, or
there is no verdict and no hand change, the label is left as it is, unless the pull request entered
review again after the label last changed, so that reviews by anyone cannot push a verdict out and
change it. Closing takes it off. A push
does not: the question usually stands until a reviewer looks again. Nor does a comment, since what it
decides cannot be read from it, so a maintainer who answers the question in a comment takes the
label off by hand. A person who puts the label on or takes it off by hand is followed until the next
verdict or until the pull request enters review again, apart from the states above, which take it
off while they last. Putting it on or taking it off is not a response for the inbox. Only the latest
100 label changes are read too, and a hand change older than those is forgotten.

The list of open pull requests can show a timeline as it was days before, while its labels and
reviews are current. So the sweep decides `need human` from that list only to see whether a change
might be needed, and makes it only after reading the pull request again.

The branch `alpoge` holds the work done before `main` was replaced, and about 1,200 open pull
requests are based on it. Whether it will be kept up is undecided, and it may be phased out. Until
then its pull requests have an inbox of their own, `alpoge-inbox`, so that they do not crowd the
pull requests on `main`, and every open pull request based on it is labelled `alpoge`. GitHub
runs the default branch's copy of the inbox workflow for their events too, except reviews, which
run the copy of `inbox review` on `alpoge`: the sweep catches those. Everything about `alpoge` here is in `INBOXES` and `ALPOGE`, and goes
when the branch does.

Reviews on pull requests from forks only get a read-only token, so the workflow hears about them
through a second workflow, `inbox review`, that does nothing but run. The sweep catches anything
the events missed, including closed pull requests that kept the label. It reads every open pull
request through GraphQL, a few requests in all, whose allowance is separate from the REST one that
the other workflows use. Before it changes the label on a pull request it reads that pull
request again, so that a response, a label put back or a change of state that came in meanwhile
is not missed. Access is looked up
through REST, once a run for each responder.
"""
from __future__ import annotations

import argparse
import datetime
import importlib.util
from pathlib import Path
import re
import sys

_REST_SPEC = importlib.util.spec_from_file_location("rh_github_rest", Path(__file__).with_name("github-rest.py"))
_rest = importlib.util.module_from_spec(_REST_SPEC)
_REST_SPEC.loader.exec_module(_rest)
_labels = _rest.load("batch-labels.py")

INBOX = "inbox"
# The inbox label of each branch that pull requests are based on. A pull request based on any
# other branch is in no inbox.
MAIN = "main"
INBOXES = {MAIN: INBOX, "alpoge": "alpoge-inbox"}
# On every open pull request based on `alpoge`, whose future is undecided (see above).
ALPOGE = "alpoge"
# On an open pull request whose latest verdict asks for a maintainer's decision (see above).
NEED = "need human"
# Labels that this script keeps up to date. Someone adding or removing one has not responded.
OWN = set(INBOXES.values()) | {ALPOGE, NEED}
# A sweep changes the labels of at most about this many pull requests, those based on `main` first,
# and leaves the rest to the next sweep. The workflows share an allowance of REST requests an hour,
# and one sweep could otherwise spend it, such as the first, which labels some 1,200 pull requests
# `alpoge`.
CHANGES = 100
# Handed back to the author. Taking it off hands the pull request back to the maintainers.
WAITING = _labels.WAITING
# Labels that mean a maintainer has already decided what happens next.
DECIDED = (_labels.QUEUED, _labels.BUILDING, _labels.MEMBER, WAITING)
# Labels that take `need human` off while they are on: those that keep a pull request out of the
# inbox, and `approved` and `deferred`.
SETTLED = DECIDED + ("approved", "deferred")
# The first line of a review that gives a verdict: "**Review of `<commit>`: <verdict>**", or
# "**Follow-up on `<commit>`: <verdict>**" for a later look. The backquotes may be left out. Anyone
# can post a review, so the pattern has no two parts that can match the same text, which would let a
# long run of spaces take it hours, and only the start of the line is read (VERDICT_LENGTH).
VERDICT = re.compile(r"\*\*(?:Review of|Follow-up on) `?[0-9a-f]{7,40}`?:([^*\n]*)\*\*", re.IGNORECASE)
VERDICT_LENGTH = 300
# The verdict that asks for a maintainer's decision.
ASKS = "needs maintainer decision"
# The verdict of a review that approves or requests changes and has no verdict line.
STATES = {"APPROVED": "approved", "CHANGES_REQUESTED": "changes requested"}
# Labels that label-pr.yml keeps up to date from the files a pull request changes and its size.
# Someone adding or removing one of these by hand has not responded to the pull request: they were
# all put on by hand once, before that workflow existed.
AUTOMATIC = ("CI", "changes-challenge", "changes-lake", "changes-solution", "documentation",
             "extra small", "small", "medium", "large", "extra large")
# Repository roles whose response takes a pull request out of the inbox. The REST API reports
# maintain as write and triage as read under `permission`, so `role_name` is the one to read.
ROLES = ("admin", "maintain", "write", "triage")
# How long after putting the label back a maintainer's own responses are taken to be about that.
GRACE = datetime.timedelta(minutes=10)

# The latest 50 comments and reviews and 100 timeline events are enough for any pull request here.
REVIEWS = 50
ACTOR = "{ __typename login }"
FIELDS = f"""
  number state isDraft baseRefName headRefName createdAt
  headRepository {{ nameWithOwner }}
  author {{ login }}
  labels(first: 100) {{ nodes {{ name }} }}
  comments(last: 50) {{ nodes {{ createdAt author {ACTOR} }} }}
  reviews(last: {REVIEWS}) {{ nodes {{ state submittedAt body author {ACTOR} }} }}
  timelineItems(last: 100, itemTypes: [LABELED_EVENT, UNLABELED_EVENT, READY_FOR_REVIEW_EVENT,
                                       REOPENED_EVENT]) {{
    nodes {{
      __typename
      ... on LabeledEvent {{ createdAt label {{ name }} actor {ACTOR} }}
      ... on UnlabeledEvent {{ createdAt label {{ name }} actor {ACTOR} }}
      ... on ReadyForReviewEvent {{ createdAt actor {ACTOR} }}
      ... on ReopenedEvent {{ createdAt actor {ACTOR} }}
    }}
  }}
"""
EVERY = """query($owner: String!, $name: String!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 100, after: $after) {
      pageInfo { hasNextPage endCursor }
      nodes { %s }
    }
  }
}""" % FIELDS
CLOSED = """query($q: String!) {
  search(query: $q, type: ISSUE, first: 100) { nodes { ... on PullRequest { number } } }
}"""
ONE = """query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) { pullRequest(number: $number) { %s } }
}""" % FIELDS


Refused = _rest.Refused


class GitHub(_rest.GitHub):
    """GitHub's API through `gh` (see `github-rest.py`), with the queries this script reads pull
    requests with. With `dry_run`, label changes are printed, not sent."""

    def __init__(self, repo, dry_run=False):
        super().__init__(repo, dry_run)
        # Whether each responder has triage access or more, by login.
        self.access = {}

    def pulls(self):
        """Every open pull request."""
        found, after = [], None
        while True:
            page = self.graphql(EVERY, owner=self.owner, name=self.name, after=after)
            page = page["repository"]["pullRequests"]
            found += [pull(node, self.repo) for node in page["nodes"]]
            if not page["pageInfo"]["hasNextPage"]:
                return found
            after = page["pageInfo"]["endCursor"]

    def closed_with(self, name=INBOX):
        """The numbers of closed pull requests that still carry the label `name`."""
        found = self.graphql(CLOSED, q=f'repo:{self.repo} is:pr is:closed label:"{name}"')
        return [node["number"] for node in found["search"]["nodes"] if node]

    def pull(self, number):
        """One pull request, open or not, or None if there is no such pull request."""
        node = self.graphql(ONE, owner=self.owner, name=self.name, number=number)
        node = node["repository"]["pullRequest"]
        return pull(node, self.repo) if node else None

    def can_triage(self, login):
        """Whether `login` has triage access or more to this repository."""
        if login not in self.access:
            status, found = self.call("GET", f"collaborators/{login}/permission")
            if status == 404:
                self.access[login] = False
            elif status != 200:
                raise RuntimeError(f"could not read the access {login} has to {self.repo}: {status}")
            else:
                self.access[login] = (found.get("role_name") in ROLES
                                      or found.get("permission") in ("admin", "write"))
        return self.access[login]

    def label_exists(self, name=INBOX):
        """Whether the label `name` exists. `sync` decides what a missing one means."""
        return super().label_exists(name)

    def label(self, number, add, name=INBOX):
        verb = "add" if add else "remove"
        if self.dry_run:
            print(f"would {verb} {name} on #{number}")
            return
        if add:
            status, _ = self.write("POST", f"issues/{number}/labels", {"labels": [name]})
        else:
            status, _ = self.write("DELETE", f"issues/{number}/labels/{_rest.quoted(name)}")
        # Taking off a label that someone else has just taken off answers 404.
        if status not in (200, 201) and not (status == 404 and not add):
            raise RuntimeError(f"could not {verb} {name} on #{number}: {status}")


def when(text):
    return datetime.datetime.fromisoformat(text.replace("Z", "+00:00"))


def person(actor):
    """The login of a person, or None for a bot or a deleted account."""
    if not actor or actor.get("__typename") == "Bot":
        return None
    return actor.get("login")


def verdict(review):
    """What a review says of the pull request, in lower case, or None if it gives no verdict (see
    VERDICT and STATES)."""
    first = (review.get("body") or "").lstrip().split("\n", 1)[0][:VERDICT_LENGTH]
    found = VERDICT.match(first)
    said = found.group(1).strip().rstrip(".").lower() if found else ""
    return said or STATES.get(review.get("state"))


def pull(node, repo):
    """What this script needs to know about a pull request, from GraphQL's answer. `repo` is this
    repository, as `owner/name`."""
    entered = when(node["createdAt"])
    inbox = INBOXES.get(node["baseRefName"])
    author = (node.get("author") or {}).get("login")
    added = added_by = removed = removed_by = None
    # The latest time a person put `need human` on or took it off, and the latest time anyone did.
    marked = changed = None
    responses, verdicts = [], []
    # When `awaiting-author` last went on, and when the author commented, reviewed, reopened the
    # pull request or marked it ready.
    handed, replies = None, []
    # Timeline events come oldest first, so the last of each kind is the latest.
    for item in node["timelineItems"]["nodes"]:
        kind, at = item["__typename"], when(item["createdAt"])
        if kind in ("ReadyForReviewEvent", "ReopenedEvent"):
            entered = max(entered, at)
            if author and person(item.get("actor")) == author:
                replies.append(at)
            continue
        actor = person(item.get("actor"))
        name = (item.get("label") or {}).get("name")
        if kind == "UnlabeledEvent" and name == WAITING:
            # Whoever took the label off, the pull request needs another look. Counting this as a
            # response too would take it straight back out.
            entered = max(entered, at)
            continue
        if kind == "LabeledEvent" and name == WAITING:
            handed = at
        if name == inbox:
            if kind == "LabeledEvent":
                added, added_by = at, actor
            else:
                removed, removed_by = at, actor
        elif name == NEED:
            changed = at
            if actor:
                marked = {"by": actor, "at": at, "on": kind == "LabeledEvent"}
        elif actor and name not in AUTOMATIC and name not in OWN:
            responses.append({"login": actor, "at": at, "did": "changed its labels"})
    for comment in node["comments"]["nodes"]:
        login = person(comment.get("author"))
        if login:
            responses.append({"login": login, "at": when(comment["createdAt"]), "did": "commented"})
            if login == author:
                replies.append(responses[-1]["at"])
    for review in node["reviews"]["nodes"]:
        login = person(review.get("author"))
        if login and review.get("submittedAt") and review.get("state") != "PENDING":
            moment = when(review["submittedAt"])
            responses.append({"login": login, "at": moment, "did": "reviewed it"})
            if login == author:
                replies.append(moment)
            said = verdict(review) if login != author else None
            if said:
                verdicts.append({"login": login, "at": moment, "said": said})
    responses.sort(key=lambda response: response["at"])
    verdicts.sort(key=lambda found: found["at"])
    return {
        "number": node["number"], "open": node["state"] == "OPEN", "draft": node["isDraft"],
        "base": node["baseRefName"], "inbox": inbox,
        "batch": _labels.holds_batch(repo, (node.get("headRepository") or {}).get("nameWithOwner"),
                                     node["headRefName"]),
        "ref": node["headRefName"], "author": author,
        "labels": {label["name"] for label in node["labels"]["nodes"]},
        "entered": entered, "responses": responses,
        # When `awaiting-author` last went on, and the author's latest reply since, or None. When
        # the label went on before the timeline events read, no reply is known.
        "handed": handed,
        "replied": max((at for at in replies if handed and at > handed), default=None),
        "added": added, "added_by": added_by, "removed": removed, "removed_by": removed_by,
        "verdicts": verdicts, "marked": marked, "changed": changed,
        # Whether as many reviews were read as the query asks for, so that older ones may be missing.
        "full": len(node["reviews"]["nodes"]) >= REVIEWS,
    }


def replied(pr):
    """The author's latest reply while the pull request is labelled `awaiting-author`, or None.
    Responses then count from that reply, and not from when it last entered review. On a branch
    with no inbox a reply changes nothing."""
    return pr["replied"] if WAITING in pr["labels"] and pr["inbox"] else None


def unavailable(pr):
    """Why the pull request cannot be in the inbox at all, or None if it can."""
    if pr["inbox"] is None:
        return f"it is based on `{pr['base']}`, which has no inbox"
    if pr["draft"]:
        return "it is a draft"
    if pr["batch"]:
        return "it is a batch"
    # `awaiting-author` keeps it out only until the author replies.
    decided = [label for label in DECIDED
               if label in pr["labels"] and not (label == WAITING and replied(pr))]
    if decided:
        return "it is labelled " + " and ".join(f"`{label}`" for label in decided)
    return None


def responder(gh, pr, since, grace=None):
    """The first response after `since` by someone with triage access, or None.

    `grace` is a login and a time: that person's responses up to then do not count.

    Every responder's access is looked up. Their `authorAssociation` would be cheaper, but GitHub
    reports a private member of the organisation as a mere contributor to a token that cannot see
    the membership, and the workflow's token is one of those.
    """
    for response in pr["responses"]:
        if response["login"] == pr["author"] or response["at"] <= since:
            continue
        if grace and response["login"] == grace[0] and response["at"] <= grace[1]:
            continue
        if gh.can_triage(response["login"]):
            return response
    return None


def decide(gh, pr):
    """What to do with the inbox label of the pull request's branch: ("add" or "remove" or None,
    and why)."""
    has = pr["inbox"] in pr["labels"]
    if not pr["open"]:
        return ("remove" if has else None), "it is closed"
    why = unavailable(pr)
    if why:
        return ("remove" if has else None), why
    # Responses count from when the pull request last entered review, or, while it is labelled
    # `awaiting-author`, from the author's latest reply, or from when a person put the label back
    # to ask for another look. `unavailable` lets a labelled one this far only after a reply.
    reply = replied(pr)
    entered = reply or pr["entered"]
    since, grace = entered, None
    if has and pr["added_by"] and pr["added"] > since:
        since, grace = pr["added"], (pr["added_by"], pr["added"] + GRACE)
    found = responder(gh, pr, since, grace)
    said = f"{found['login']} {found['did']}" if found else None
    if has:
        return ("remove", said) if found else (None, "it is waiting for a response")
    if found:
        return None, said
    if pr["removed_by"] and pr["removed"] > entered:
        return None, f"{pr['removed_by']} took it out of the inbox"
    if reply:
        return "add", f"its author replied while it is labelled `{WAITING}`"
    return "add", "it is waiting for a response"


def need(gh, pr):
    """What to do with `need human`: ("add" or "remove" or None, and why)."""
    off = "remove" if NEED in pr["labels"] else None
    if not pr["open"]:
        return off, "it is closed"
    if pr["draft"]:
        return off, "it is a draft"
    if pr["batch"]:
        return off, "it is a batch"
    # After the author's reply, `awaiting-author` no longer settles it, and the label going on takes
    # the place of entering review: it answers the verdicts before it, and a later verdict stands
    # until the next verdict or hand change, whatever the author does meanwhile.
    reply = replied(pr)
    settled = [label for label in SETTLED
               if label in pr["labels"] and not (label == WAITING and reply)]
    if settled:
        return off, "it is labelled " + " and ".join(f"`{label}`" for label in settled)
    if reply:
        entered, back = pr["handed"], f"it is labelled `{WAITING}`"
    else:
        entered, back = pr["entered"], "it entered review again, so it is in the inbox"
    # The latest verdict by someone with triage access. Each reviewer's access is looked up once a
    # run, and almost every verdict here is by the same few people.
    found = next((each for each in reversed(pr["verdicts"]) if gh.can_triage(each["login"])), None)
    marked = pr["marked"]
    if found is None and (marked is None or pr["full"]):
        # Only the latest 50 reviews are read, and anyone can post reviews, so the verdict the
        # label was last put on or taken off for may be one of those no longer read. The label
        # stays as it is then, so that fifty reviews by someone else cannot change it, unless the
        # pull request entered review again after its last change. A hand change is itself the
        # label's last change. Without a verdict, a hand change that fewer reviews leave in view
        # is followed below.
        changed = pr["changed"]
        if off and pr["inbox"] and changed is not None and entered > changed:
            return "remove", back
        return None, "no review read gives a verdict"
    # Whichever came last decides, a hand change winning a tie with a verdict and both winning one
    # with entering review: (when, whether the label should be on, why).
    choices = []
    if marked:
        choices.append((marked["at"], marked["on"],
                        f"{marked['by']} {'put it on' if marked['on'] else 'took it off'} by hand"))
    if found:
        asks = found["said"].startswith(ASKS)
        said = "asks for a maintainer's decision" if asks else f"is \"{found['said']}\""
        choices.append((found["at"], asks, f"the latest verdict, {found['login']}'s, {said}"))
    if pr["inbox"]:
        # A pull request based on a branch with no inbox goes nowhere when it enters review.
        choices.append((entered, False, back))
    _, on, why = max(choices, key=lambda choice: choice[0])
    if on != (off is not None):
        return ("add" if on else "remove"), why
    return None, why


def tidy(pr):
    """The other labels this script keeps, as ("add" or "remove", label, why) for each change: the
    inbox labels of other branches come off, and `alpoge` is on the open pull requests based on
    `alpoge` and on no other open pull request. `need human` is decided apart, by `need`, since that
    can need GitHub's API."""
    changes = [("remove", name, f"it is based on `{pr['base']}`") for name in sorted(INBOXES.values())
               if name != pr["inbox"] and name in pr["labels"]]
    if pr["open"]:
        on = pr["base"] == ALPOGE
        if on != (ALPOGE in pr["labels"]):
            changes.append(("add" if on else "remove", ALPOGE, f"it is based on `{pr['base']}`"))
    return changes


def where(name):
    return "the inbox" if name == INBOX else f"the `{name}` inbox"


def taken_off(name):
    """What the log says when the label `name` comes off."""
    return f"taken out of {where(name)}" if name in INBOXES.values() else f"no longer labelled `{name}`"


def sync(gh, number=None, log=None):
    """Bring the label up to date on one pull request, or on all open ones. Returns the log, the
    list `log` if one is given: what it holds when an error stops the sweep is what was done."""
    log = [] if log is None else log
    checked = set()

    def check_label(name):
        # Only adding needs the label to exist: GitHub would make a new one. Removing never does.
        if name in checked:
            return
        checked.add(name)
        if not gh.label_exists(name):
            if not gh.dry_run:
                raise Refused(f"There is no `{name}` label in {gh.repo}. Was it renamed?")
            log.append(f"there is no `{name}` label yet, so a real run would stop here")

    def change(pr, action, name):
        nonlocal budget
        if budget is not None:
            budget -= 1
        if action == "add":
            check_label(name)
        gh.label(pr["number"], action == "add", name)
        pr["labels"] = (pr["labels"] | {name}) if action == "add" else (pr["labels"] - {name})

    def flagging(pr):
        """need(gh, pr) and no error, or (None, None, the error) when an access lookup failed,
        which should not hold up the pull request's other labels."""
        try:
            return need(gh, pr) + (None,)
        except RuntimeError as error:
            return None, None, error

    need_label = {}

    def can_flag():
        # `need human` missing, or renamed on GitHub, or a lookup that fails, is reported once and
        # fails the run, but stops nothing else: the inbox labels are what this workflow is for.
        if NEED not in need_label:
            try:
                need_label[NEED] = gh.label_exists(NEED)
                why = f"there is no `{NEED}` label in {gh.repo}. Was it renamed?"
            except RuntimeError as error:
                need_label[NEED], why = False, f"its label could not be looked up: {error}"
                gh.failed = True
            if not need_label[NEED]:
                gh.failed = gh.failed or not gh.dry_run
                log.append(f"`{NEED}` is put on no pull request this run, because {why}")
        return need_label[NEED]

    if number is None:
        pulls = gh.pulls()
    else:
        found = gh.pull(number)
        if found is None:
            raise Refused(f"There is no pull request #{number} in {gh.repo}.")
        pulls = [found]
    budget = CHANGES if number is None else None
    deferred = 0
    pulls.sort(key=lambda pr: pr["base"] != MAIN)
    for i, pr in enumerate(pulls):
        try:
            action, why = decide(gh, pr) if pr["inbox"] else (None, unavailable(pr))
            flag = flagging(pr)
            if budget is not None and budget <= 0:
                deferred += bool(action or tidy(pr) or flag[0])
                continue
            if (action or tidy(pr) or flag[0]) and number is None:
                # The sweep read this pull request a while ago. A response, a close, a label put
                # back or a pull request marked ready since then would otherwise be missed.
                pr = pulls[i] = gh.pull(pr["number"]) or pr
                action, why = decide(gh, pr) if pr["inbox"] else (None, unavailable(pr))
                flag = flagging(pr)
            if action:
                change(pr, action, pr["inbox"])
                log.append(f"#{pr['number']}: {'put in' if action == 'add' else 'taken out of'} "
                           f"{where(pr['inbox'])}, because {why}")
            elif number is not None:
                log.append(f"#{pr['number']}: left as it was, because {why}")
            changes = tidy(pr)
            action, because, error = flag
            if error:
                gh.failed = True
                log.append(f"#{pr['number']}: `{NEED}` left as it was, because {error}")
            elif action and (action == "remove" or can_flag()):
                changes.append((action, NEED, because))
            for action, name, because in changes:
                change(pr, action, name)
                log.append(f"#{pr['number']}: {'labelled' if action == 'add' else 'no longer labelled'} "
                           f"`{name}`, because {because}")
        except RuntimeError as error:
            # One pull request that cannot be read or labelled should not hold up the rest.
            gh.failed = True
            log.append(f"#{pr['number']}: skipped, because {error}")
    if deferred:
        log.append(f"{deferred} more pull requests need their labels changed: the next sweep carries on")
    if number is None:
        # A closed pull request whose `closed` run failed would keep the label for good otherwise.
        for name in [*INBOXES.values(), NEED]:
            try:
                for closed in gh.closed_with(name):
                    # Search can still list a reopened pull request or a removed label.
                    current = gh.pull(closed)
                    if current is None or current["open"] or name not in current["labels"]:
                        continue
                    gh.label(closed, False, name)
                    log.append(f"#{closed}: {taken_off(name)}, because it is closed")
            except RuntimeError as error:
                gh.failed = True
                log.append(f"closed pull requests labelled `{name}`: skipped, because {error}")
        for branch, name in INBOXES.items():
            # The pull requests the sweep read as open, some of which may have closed since.
            based = [pr for pr in pulls if pr["base"] == branch]
            waiting = sum(name in pr["labels"] and pr["open"] for pr in based)
            log.append(f"{waiting} of the {len(based)} open pull requests based on `{branch}` are in "
                       f"{where(name)}")
        needing = sum(NEED in pr["labels"] and pr["open"] for pr in pulls)
        log.append(f"{needing} open pull requests are labelled `{NEED}`")
    return log


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", required=True, help="owner/name")
    parser.add_argument("--pr", type=int, help="look at this pull request only")
    parser.add_argument("--dry-run", action="store_true", help="read everything, change nothing")
    parser.add_argument("--summary", type=Path, help="append what was done to this file")
    args = parser.parse_args()

    gh = GitHub(args.repo, args.dry_run)
    failure, log = None, []
    try:
        sync(gh, args.pr, log)
        failure = 1 if gh.failed else None
    except (Refused, RuntimeError) as error:
        # Keep what was done before the stop.
        log.append(str(error))
        failure = 1
    left = f"; {gh.remaining} REST requests left this hour" if gh.remaining is not None else ""
    log.append(f"{gh.calls + gh.queries} requests to GitHub{left}")
    text = "".join(f"- {line}\n" for line in log)
    sys.stdout.write(text)
    if args.summary:
        with args.summary.open("a") as handle:
            handle.write(text)
    sys.exit(failure)


if __name__ == "__main__":
    main()
