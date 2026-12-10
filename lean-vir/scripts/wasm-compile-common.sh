#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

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
  "$@" -MMD -MF "$object.d.tmp" -MQ "$object" -o "$object.tmp"
  # A depfile without a recipe does not make make -q report an old target.
  printf '\t@:\n' >> "$object.d.tmp"
  mv -f "$object.d.tmp" "$object.d"
  mv -f "$object.tmp" "$object"
}
