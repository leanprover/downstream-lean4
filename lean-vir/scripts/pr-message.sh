#!/usr/bin/env bash

# Copyright (c) 2026 Lean FRO LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Author: Emilio J. Gallego Arias

set -euo pipefail

cd "$(dirname "$0")/.."

usage() {
  cat <<'USAGE'
Usage:
  scripts/pr-message.sh [--title TITLE] [--summary TEXT] [--change TEXT]...

Print the public PR title/body scaffold for this branch.

Options:
  --title TITLE    Override the PR title (plain "<type>: <summary>", no "(scope)").
                   Defaults to the current commit subject.
  --summary TEXT   Override the opening body paragraph. Must start with "This PR ".
  --change TEXT    Add one optional behavior/review bullet. Repeat as needed.
  --base REF       Override the base branch shown in the scaffold. Defaults to main.
  --repo OWNER/REPO
                   Override the repository shown in the scaffold. Defaults to leanprover/lean-vir.
  --backport-of PR  Link a source PR by number and provide a default backport summary.
                   Requires --base to name a non-main target.
  -h, --help       Show this help.
USAGE
}

current_branch() {
  if branch="$(git symbolic-ref --quiet --short HEAD 2>/dev/null)"; then
    printf '%s\n' "$branch"
  else
    git rev-parse --short HEAD
  fi
}

current_commit_subject() {
  git log -1 --pretty=%s
}

validate_title() {
  local value="$1"
  local tool_prefix_re='^\[[^]]+\]'
  local scoped_re='^[A-Za-z]+\([^)]+\)!?:'
  local valid_re='^[a-z]+: [^[:space:]]'
  local trailing_space_re='[[:space:]]$'

  if [[ "$value" == *$'\n'* || "$value" == *$'\r'* ]]; then
    echo "PR title must be a single line: $value" >&2
    exit 2
  fi
  if [[ "$value" =~ $tool_prefix_re ]]; then
    echo "PR title must not include tool or generator prefixes: $value" >&2
    exit 2
  fi
  if [[ "$value" =~ $scoped_re ]]; then
    echo "PR title must use '<type>: <summary>' without a '(scope)' parenthetical (see CONTRIBUTING.md): $value" >&2
    exit 2
  fi
  if [[ ! "$value" =~ $valid_re ]] || [[ "$value" =~ $trailing_space_re ]]; then
    echo "PR title must use lowercase '<type>: <summary>' (see CONTRIBUTING.md): $value" >&2
    exit 2
  fi
  if [ "${#value}" -gt 72 ]; then
    echo "warning: PR title is ${#value} characters (target <= 72 for git log --oneline): $value" >&2
  fi
}

validate_summary() {
  local value="$1"
  local summary_re='^This PR [^[:space:]]'

  if [[ "$value" == *$'\n'* || "$value" == *$'\r'* ]]; then
    echo "--summary must be a single paragraph without newlines" >&2
    exit 2
  fi
  if [[ ! "$value" =~ $summary_re ]]; then
    echo '--summary must start with "This PR "' >&2
    exit 2
  fi
}

validate_change() {
  local value="$1"
  local non_space_re='[^[:space:]]'

  if [[ "$value" == *$'\n'* || "$value" == *$'\r'* ]]; then
    echo "--change must be a single bullet line without newlines" >&2
    exit 2
  fi
  if [[ ! "$value" =~ $non_space_re ]]; then
    echo "--change must not be empty" >&2
    exit 2
  fi
}

repo="leanprover/lean-vir"
base="main"
title="$(current_commit_subject)"
summary="This PR <short summary of the problem solved and useful outcome>."
summary_set=false
backport_of=""
changes=()

while [ "$#" -gt 0 ]; do
  case "$1" in
    --title)
      if [ "$#" -lt 2 ]; then
        echo "missing value for --title" >&2
        exit 2
      fi
      title="$2"
      shift 2
      ;;
    --summary)
      if [ "$#" -lt 2 ]; then
        echo "missing value for --summary" >&2
        exit 2
      fi
      summary="$2"
      summary_set=true
      shift 2
      ;;
    --change)
      if [ "$#" -lt 2 ]; then
        echo "missing value for --change" >&2
        exit 2
      fi
      changes+=("$2")
      shift 2
      ;;
    --base)
      if [ "$#" -lt 2 ]; then
        echo "missing value for --base" >&2
        exit 2
      fi
      base="$2"
      shift 2
      ;;
    --repo)
      if [ "$#" -lt 2 ]; then
        echo "missing value for --repo" >&2
        exit 2
      fi
      repo="$2"
      shift 2
      ;;
    --backport-of)
      if [ "$#" -lt 2 ] || [[ ! "$2" =~ ^[1-9][0-9]*$ ]]; then
        echo "--backport-of requires a positive source PR number" >&2
        exit 2
      fi
      backport_of="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [ -n "$backport_of" ]; then
  if [ -z "$base" ] || [ "$base" = main ]; then
    echo "--backport-of requires --base to name a non-main target" >&2
    exit 2
  fi
  if [ "$summary_set" = false ]; then
    summary="This PR backports #${backport_of} to ${base}."
  fi
  changes=("Source PR: https://github.com/${repo}/pull/${backport_of}." "${changes[@]}")
fi

validate_title "$title"
if [ "$summary_set" = true ]; then
  validate_summary "$summary"
fi
if [ "${#changes[@]}" -gt 0 ]; then
  for item in "${changes[@]}"; do
    validate_change "$item"
  done
fi

branch="$(current_branch)"

printf 'repository=%s\n' "$repo"
printf 'base=%s\n' "$base"
printf 'head=%s\n' "$branch"
printf 'draft=true\n'
printf 'recommended_merge_method=squash\n'
printf 'pr_title=%s\n' "$title"
printf '\n'
printf '## Submission\n'
printf -- "- Push \`%s\` to a branch visible to \`%s\`.\n" "$branch" "$repo"
printf -- "- Open a draft PR against \`%s:%s\` using the title and body below.\n" "$repo" "$base"
printf -- '- Keep local worktree names, command transcripts, routine validation logs, and coordination notes out of the public body.\n'
printf '\n'
printf '## PR Submission Guardrails\n'
printf -- '- Use plain `<type>: <summary>` without a `(scope)` parenthetical and keep the title tight (<= 72 characters).\n'
printf -- '- Pass only the text after `## PR Body` as the GitHub PR body; do not include scaffold headers or hand-roll a replacement from local status notes.\n'
printf -- '- Keep the title and body suitable as the final squash commit message, with brief behavior/compatibility bullets rather than module-by-module implementation or test inventories.\n'
printf -- "- Do not add generator or tool prefixes such as \`[codex]\` to the public PR title.\n"
printf -- "- Do not add a \`Testing\` or \`Validation\` section for routine checks that CI already runs.\n"
printf -- '- Mention tests only for rare validation that CI cannot represent, and explain why that result matters to review.\n'
printf '\n'
printf '## PR Title\n'
printf '%s\n' "$title"
printf '\n'
printf '## PR Body\n'
printf '%s\n' "$summary"

if [ "${#changes[@]}" -gt 0 ]; then
  printf '\n'
  for item in "${changes[@]}"; do
    printf -- '- %s\n' "$item"
  done
else
  printf '\n'
  printf '<Optional: one short paragraph or a few bullets with the main behavior, compatibility notes, or review-relevant risk. Avoid module-by-module implementation inventory.>\n'
fi
