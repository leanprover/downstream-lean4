# AGENTS.md

Read [README.md](README.md) and [GUIDE.md](GUIDE.md) first. `main` is the readable edition of the
proof. Shorter or faster code is not an improvement if it makes the proof harder to follow.

Looking for work? Run `python3 scripts/tasks.py next` and follow [TASKS.md](TASKS.md). Wait for
`claim-granted` before starting a curated task. Or work on the [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
GRH roadmap.

## Proof changes

- **Reuse library results.** Check that the Mathlib or Tau Ceti result matches, including its
  hypotheses. Delete the duplicated proof. If the library states it differently, keep a short
  wrapper rather than converting the result at each call site.
- **Keep the mathematical steps visible.** Give repeated arguments one named lemma and use it
  throughout. Split long proofs into named, documented lemmas and move explanatory comments with
  the steps they describe. Don't inline a lemma just because it has one caller, or fold named
  `have` steps into a longer proof.
- **Simplify without losing results.** Remove unused declarations. Generalize a lemma when the
  proof is about as easy; update the callers and remove the old lemma. Don't drop conclusions or
  cut an `iff` to one direction just because current callers don't need the rest.
- **Avoid fragile or verbose tactics.** End with `simp` or another flexible tactic when later
  steps would depend on its exact output, or use `simp only` to pin the rewrites. Don't expand
  tactics into long rewrite lists or manual steps for a small speed or line-count gain. Add or
  widen a `seal` only when timing shows it is needed.

## Documentation

- Explain the mathematics in plain language: what a construction does, why a hypothesis matters,
  or the idea behind a non-obvious step. Explain both directions when documenting an `iff`.
  Don't just restate the Lean declaration or add a “used by X and Y” list. If there's nothing
  useful to explain, don't add a docstring.
- Check literature references against the source before adding or changing them. Give the edition
  you checked and the theorem number.

## Pull requests

- Keep each PR to one change. Fixing linter warnings in files you already edit is fine. Fixes for
  wrong docstrings and open issues are welcome.
- Before opening a PR, run `lake exe cache get` and then `lake build`. Don't say it builds or that
  nothing else changed; CI checks the build.
- Follow [Mathlib's title convention](https://leanprover-community.github.io/contribute/commit.html).
  In two or three sentences, say what changed and why it helps the reader. Keep the title and
  description in sync with the diff. Include timings or heartbeats only for speed changes; give the
  numbers that matter, per declaration when possible, and say how you measured them.
- For changes of the same kind in many places, open one PR first and wait for a maintainer to say
  it's wanted before opening the rest.
- If a review leaves the PR `awaiting-author`, make the requested changes, then comment `ready`
  with nothing else in that comment.

## Merging and batches

- Merge only after a reviewer with the Triage role or higher has approved the **current head**.
- Leave out PRs labeled `awaiting-author` or held by a maintainer. Use one merge commit per PR.
  To remove a PR, rebuild the batch without it and force-push the batch; don't revert its merge
  commit. List excluded PRs and the reason for each in the batch description.
