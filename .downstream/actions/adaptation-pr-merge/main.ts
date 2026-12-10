import * as core from "@actions/core";
import * as github from "@actions/github";

import { RequestError } from "@octokit/request-error";
import { getInput, parseRepo } from "../lib/input";
import { postOrUpdateStatus } from "../lib/status-message";
import {
  abort,
  addAndCommit,
  captureIn,
  getPr,
  isAncestor,
  type ListPr,
  type Pr,
  Repo,
  runIn,
  sleep,
  upstreamPrNumberFor,
} from "../lib/util";

const appToken = getInput("app-token");
const appSlug = getInput("app-slug");
const upstreamRepo = getInput("upstream-repo", parseRepo);
const upstreamRev = getInput("upstream-rev");
const downstreamRepo = new Repo(github.context.repo);
const downstreamClone = getInput("downstream-clone");
const downstreamLabel = getInput("downstream-label");
const downstreamLabelMerge = getInput("downstream-label-merge");
const octo = github.getOctokit(appToken);

const dRun = runIn(downstreamClone);
const dCapture = captureIn(downstreamClone);

async function tell(aPr: ListPr, body: string): Promise<void> {
  await postOrUpdateStatus({
    octo,
    appSlug,
    repo: downstreamRepo,
    issueNumber: aPr.number,
    body,
  });
}

async function tellMerging(aPr: ListPr): Promise<void> {
  const body =
    "The upstream PR has landed. This adaptation PR is being merged.";
  await tell(aPr, body);
}

async function tellClosing(aPr: ListPr): Promise<void> {
  const body =
    "The upstream PR has landed. " +
    "This adaptation PR is being closed because it has no changes.";
  await tell(aPr, body);
}

async function tellAuthorToMerge(uPr: Pr, aPr: ListPr): Promise<void> {
  const body =
    "The automatic merge failed. " +
    `@${uPr.user.login}, please fix any merge conflicts and merge this PR manually.`;
  await tell(aPr, body);
}

async function switchToAdaptationBranch(aBranchName: string): Promise<void> {
  await dRun("git", ["switch", "-c", aBranchName, `origin/${aBranchName}`]);
}

// Undo the overrides applied by the create action's `applyOverridesAndCommit`,
// by resetting them to the merge base state.
async function undoOverridesAndCommit(mergeBase: string): Promise<void> {
  // Undo overrideToolchain
  await dRun("git", ["checkout", mergeBase, "--", "lean-toolchain"]);

  // https://docs.github.com/en/actions/how-tos/manage-workflow-runs/skip-workflow-runs
  const committed = await addAndCommit(
    downstreamClone,
    "downstream: undo overrides\n\nskip-checks: true",
  );
  if (!committed) return;

  core.info("Running downstream updater...");
  await dRun("python", [".downstream/update.py", ".", "--fixup-all"]);
}

async function pushAdaptationBranch(aBranchName: string): Promise<void> {
  await dRun("git", ["push", "-u", "origin", aBranchName]);
}

async function hasChanges(mergeBase: string): Promise<boolean> {
  const returnCode = await dRun("git", ["diff", "--quiet", mergeBase, "HEAD"], {
    ignoreReturnCode: true,
  });
  return returnCode !== 0;
}

async function closeEmptyAdaptationPr(aPr: ListPr): Promise<void> {
  await octo.rest.pulls.update({
    ...downstreamRepo,
    pull_number: aPr.number,
    state: "closed",
  });
  core.info(`Closed empty adaptation PR #${aPr.number}`);
}

// After pushing to the adaptation branch, GitHub resets the PR's `mergeable`
// attribute to `null` and starts a background job to recompute it. Attempting
// to merge before that job finishes fails as if there were a conflict. Also,
// GitHub may be slow to register the push, so we need to wait for that first.
async function waitForMergeability(
  prNumber: number,
  headSha: string,
): Promise<void> {
  const attempts = 20;
  const delayMs = 3000;
  for (let attempt = 1; attempt <= attempts; attempt++) {
    const pr = await getPr(octo, downstreamRepo, prNumber);
    if (pr.head.sha !== headSha) {
      core.info(
        `Head of adaptation PR #${prNumber} is ${pr.head.sha}, not ${headSha},` +
          ` retrying... (attempt ${attempt}/${attempts})`,
      );
    } else if (pr.mergeable === null) {
      core.info(
        `Mergeability of adaptation PR #${prNumber} unknown,` +
          ` retrying... (attempt ${attempt}/${attempts})`,
      );
    } else {
      return;
    }
    await sleep(delayMs);
  }
  core.warning(`Mergeability of adaptation PR #${prNumber} still unknown`);
}

async function squashMergeAdaptationPr(
  aPr: ListPr,
  headSha: string,
): Promise<boolean> {
  try {
    await octo.rest.pulls.merge({
      ...downstreamRepo,
      pull_number: aPr.number,
      sha: headSha,
      merge_method: "squash",
    });
    core.info(`Squash merged adaptation PR #${aPr.number}`);
    return true;
  } catch (error) {
    // 405: not mergeable, 409: head is not the commit we pushed
    if (
      error instanceof RequestError &&
      (error.status === 405 || error.status === 409)
    ) {
      core.error(
        `Failed to merge adaptation PR #${aPr.number}: ${error.message}`,
      );
      return false;
    }
    throw error;
  }
}

async function addMergeLabel(aPr: ListPr): Promise<void> {
  core.info(
    `Adding label "${downstreamLabelMerge}" to adaptation PR #${aPr.number}...`,
  );
  await octo.rest.issues.addLabels({
    ...downstreamRepo,
    issue_number: aPr.number,
    labels: [downstreamLabelMerge],
  });
}

async function findAdaptationPrMergeCandidates(): Promise<ListPr[]> {
  const prs = await octo.paginate(octo.rest.pulls.list, {
    ...downstreamRepo,
    state: "open",
    sort: "created",
    direction: "asc",
    per_page: 100,
  });
  return prs.filter((pr) => {
    const labels = pr.labels.map((l) => l.name);

    // The PR must be labeled as an adaptation PR.
    if (!labels.includes(downstreamLabel)) return false;

    // The PR must not be marked for manual merge, which would indicate that
    // we've already tried and failed to merge it before.
    if (labels.includes(downstreamLabelMerge)) return false;

    // We don't want to auto-merge any old PR that someone has slapped the
    // correct labels on; the PR needs to be created from this repo showing that
    // the author had write permissions, i.e. was trusted.
    if (pr.head.repo?.full_name !== downstreamRepo.fullName) return false;

    return true;
  });
}

type Outcome = "skipped" | "merged" | "closed" | "failed";

async function isReachableFromRev(uPr: Pr): Promise<boolean> {
  if (!uPr.merged || uPr.merge_commit_sha === null) return false;
  return isAncestor(octo, upstreamRepo, uPr.merge_commit_sha, upstreamRev);
}

async function mergeForPr(aPr: ListPr): Promise<Outcome> {
  core.info(
    `Checking whether adaptation PR #${aPr.number} should be merged...`,
  );

  // Find the upstream PR this adaptation PR follows
  const uPrNumber = upstreamPrNumberFor(aPr.head.ref);
  if (uPrNumber === undefined) {
    core.warning(
      `Adaptation PR #${aPr.number} has invalid branch name "${aPr.head.ref}", skipping...`,
    );
    return "skipped";
  }
  const uPr = await getPr(octo, upstreamRepo, uPrNumber);

  // Only merge once the upstream PR has landed in the upstream revision
  if (!(await isReachableFromRev(uPr))) {
    core.info(
      `Upstream PR #${uPr.number} is not reachable from rev "${upstreamRev}", skipping...`,
    );
    return "skipped";
  }

  const mergeBase = await dCapture("git", [
    "merge-base",
    `origin/${aPr.base.ref}`,
    `origin/${aPr.head.ref}`,
  ]);

  // Attempt to merge the adaptation PR using the GitHub API
  await switchToAdaptationBranch(aPr.head.ref);
  await undoOverridesAndCommit(mergeBase);
  const headSha = await dCapture("git", ["rev-parse", "HEAD"]);

  // Merging an adaptation PR without changes results in an empty commit and
  // unnecessary wait time for CI. Instead, we just close the PR with a message.
  if (!(await hasChanges(mergeBase))) {
    await tellClosing(aPr);
    await closeEmptyAdaptationPr(aPr);
    return "closed";
  }

  await tellMerging(aPr);
  await pushAdaptationBranch(aPr.head.ref);
  await waitForMergeability(aPr.number, headSha);
  if (await squashMergeAdaptationPr(aPr, headSha)) return "merged";

  // We failed, so tell the upstream PR author
  await tellAuthorToMerge(uPr, aPr);
  await addMergeLabel(aPr);
  return "failed";
}

function renderZulipPrList(prs: ListPr[], icon: string): string {
  return prs
    .map(
      (pr) => `- ${icon} PR **${pr.number}**: *[${pr.title}](${pr.html_url})*`,
    )
    .join("\n");
}

function renderZulipReport(mergedPrs: ListPr[], failedPrs: ListPr[]): string {
  const sections: string[] = [];

  if (mergedPrs.length > 0) {
    sections.push(
      "The following adaptation PRs were merged automatically:\n\n" +
        renderZulipPrList(mergedPrs, "✅"),
    );
  }

  if (failedPrs.length > 0) {
    sections.push(
      "The following adaptation PRs could not be merged automatically:\n\n" +
        renderZulipPrList(failedPrs, "🟥"),
    );
  }

  if (sections.length === 0) return "";

  const query = encodeURIComponent(
    `is:open is:pr label:"${downstreamLabelMerge}"`,
  );
  const url = `https://github.com/${downstreamRepo.fullName}/pulls?q=${query}`;
  sections.push(`View [all PRs requiring manual intervention](${url}).`);

  return sections.join("\n\n");
}

async function run(): Promise<void> {
  const aPrs = await findAdaptationPrMergeCandidates();
  core.info(`Found ${aPrs.length} candidate adaptation PR(s)`);

  const mergedPrs: ListPr[] = [];
  const failedPrs: ListPr[] = [];
  for (const aPr of aPrs) {
    let outcome: Outcome;
    try {
      outcome = await mergeForPr(aPr);
    } catch (error) {
      const errorMsg = error instanceof Error ? error.message : String(error);
      core.warning(`Failed to merge adaptation PR #${aPr.number}: ${errorMsg}`);
      continue;
    }
    if (outcome === "merged") mergedPrs.push(aPr);
    if (outcome === "failed") failedPrs.push(aPr);
  }

  core.setOutput("report-zulip", renderZulipReport(mergedPrs, failedPrs));
}

run().catch((error) => {
  abort(error instanceof Error ? error.message : String(error));
});
