#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

# Keep the Lean checkout out of the linker input name. The size report joins
# this path to native archive members, so directory separators are significant.
# The session translation unit uses the upstream interpreter path it includes.
wasm_object_path() {
  local dir="$1" lean_root="$2" source="$3"
  case "$source" in
    "$lean_root"/src/* | "$lean_root"/stage0/stdlib/*)
      printf '%s/lean/%s.o\n' "$dir" "${source#"$lean_root"/}" ;;
    *)
      local stem="${source//\//_}"
      printf '%s/%s.o\n' "$dir" "${stem//:/_}" ;;
  esac
}

wasm_compile_helper_stamp() {
  local digest
  digest="$(sha256sum < "$1")"
  printf 'compile_helper_sha256=%s\n' "${digest%% *}"
}

wasm_object_is_current() {
  local object="$1" compile_stamp="$2"
  [ -f "$object" ] && [ -f "$object.d" ] && [ ! "$compile_stamp" -nt "$object" ] &&
    MAKEFLAGS= MFLAGS= MAKEFILES= make -rR -q -f "$object.d" -- "$object" >/dev/null 2>&1
}

wasm_compile_object() {
  local object="$1"
  shift
  # Clang emits make syntax, including escaped paths. Publish the object only
  # after a successful compile and leave its dependencies beside it.
  "$@" -MMD -MF "$object.d.tmp" -MQ "$object" -o "$object.tmp" || return
  # A depfile without a recipe does not make make -q report an old target.
  printf '\t@:\n' >> "$object.d.tmp" || return
  mv -f "$object.d.tmp" "$object.d" || return
  mv -f "$object.tmp" "$object"
}

# Assign each stale object to one worker. Wait for every worker even after a
# failure, so no compiler keeps publishing objects after the build returns.
wasm_compile_batch() {
  local count=$1 jobs=$2 compile=$3 worker i pid status=0 interrupted=0
  local pids=()
  # Handle signals in the probe itself. Background shells ignore Ctrl-C, and
  # a build manager may send TERM only to the probe while it is in wait.
  trap 'interrupted=129' HUP
  trap 'interrupted=130' INT
  trap 'interrupted=143' TERM
  for ((worker = 0; worker < jobs && worker < count; worker++)); do
    (
      # Finish the current object and depfile together, then stop.
      exit_after_compile=0
      trap 'exit_after_compile=1' TERM HUP
      for ((i = worker; i < count; i += jobs)); do
        "$compile" "$i" || exit "$?"
        if ((exit_after_compile)); then exit 143; fi
      done
    ) &
    pids+=("$!")
    if ((interrupted)); then break; fi
  done
  for pid in "${pids[@]}"; do
    if ((interrupted)); then break; fi
    wait "$pid" || status=$?
  done
  if ((interrupted)); then
    trap '' HUP INT TERM
    if ((${#pids[@]})); then
      kill -TERM "${pids[@]}" 2>/dev/null || true
      wait "${pids[@]}" 2>/dev/null || true
    fi
    status=$interrupted
  fi
  trap - HUP INT TERM
  return "$status"
}
