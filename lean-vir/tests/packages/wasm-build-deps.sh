#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/wasm-compile-common.sh

sdk="${WASI_SDK_PATH:-.tools/wasi-sdk}"
clang="$(cd "$sdk/bin" && pwd -P)/clang"
scratch="$(mktemp -d "${TMPDIR:-/tmp}/vir-wasm-deps.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
cp scripts/wasm-compile-common.sh "$scratch/compile-helper.sh"
cd "$scratch"
for root in third_party/lean4-src ./third_party/lean4-src ../lean4 "/tmp/lean checkout"; do
  for source in src/runtime/object.cpp src/library/const_cache.cpp src/library/const/cache.cpp stage0/stdlib/Lean/Data/KVMap.c; do
    test "$(wasm_object_path obj "$root" "$root/$source")" = "obj/lean/$source.o"
  done
done
echo "Lean object paths preserve source identity independently of the checkout"

mkdir "client headers"
printf '#include "value.h"\n' > "client headers/provider.h"
printf '#define VALUE 7\n' > "client headers/value.h"
printf '#include "provider.h"\nint provider(void) { return VALUE; }\n' > provider.c
wasm_compile_helper_stamp compile-helper.sh > compile.stamp

object="client headers/provider.o"
compile() {
  wasm_compile_object "$object" "$clang" --target=wasm32-wasip1 -I"client headers" -c provider.c
}
compile
wasm_object_is_current "$object" compile.stamp
cp "$object" original.o
printf '#define VALUE 9\n' > "client headers/value.h"
if wasm_object_is_current "$object" compile.stamp; then
  echo "header-only change left the client object current" >&2
  exit 1
fi
compile
if cmp -s original.o "$object"; then
  echo "recompiled client object did not reflect the changed header" >&2
  exit 1
fi
wasm_object_is_current "$object" compile.stamp
echo "Wasm dependencies detect a transitive header-only change with spaces in paths"

printf '\n# Edited compiler helper\n' >> compile-helper.sh
wasm_compile_helper_stamp compile-helper.sh > compile.stamp
if wasm_object_is_current "$object" compile.stamp; then
  echo "compiler helper edit left the warm object current" >&2
  exit 1
fi
compile
wasm_object_is_current "$object" compile.stamp
echo "The compiler helper digest invalidates an otherwise warm object"

# More jobs than stale objects, and a final partial group. Each index must
# produce its own ordinary object and a usable dependency file exactly once.
compile_provider() {
  local dir="job $1"
  mkdir "$dir" || return
  wasm_compile_object "$dir/provider.o" "$clang" --target=wasm32-wasip1 -I"client headers" -c provider.c
}
wasm_compile_batch 0 3 false
wasm_compile_batch 5 2 compile_provider
for i in 0 1 2 3 4; do
  cmp "$object" "job $i/provider.o"
  wasm_object_is_current "job $i/provider.o" compile.stamp
done
wasm_compile_batch 1 4 compile
wasm_object_is_current "$object" compile.stamp
echo "Parallel and serial compilations produce equivalent objects"

# A failed compiler can leave partial files. Preserve the prior object and
# dependencies, and wait for the other worker before returning failure.
cp "$object" previous.o
cp "$object.d" previous.d
fail_compiler() {
  printf 'partial object' > "$object.tmp"
  printf 'partial dependencies' > "$object.d.tmp"
  return 37
}
fail_one() {
  if [ "$1" = 0 ]; then
    wasm_compile_object "$object" fail_compiler
  else
    sleep 0.1
    touch finished
  fi
}
status=0
wasm_compile_batch 2 2 fail_one || status=$?
test "$status" = 37
test -f finished
cmp "$object" previous.o
cmp "$object.d" previous.d
echo "A failed worker preserves the prior object and the build waits for its peers"

# A build manager may signal just the probe shell. It must not return while
# workers can still publish files, or let workers pick up another object.
slow_compile() {
  touch "started-$1"
  sleep 0.3
  touch "finished-$1"
}
wasm_compile_batch 4 2 slow_compile &
probe=$!
for ((i = 0; i < 500; i++)); do
  if [[ -f started-0 && -f started-1 ]]; then break; fi
  sleep 0.01
done
test -f started-0
test -f started-1
kill -TERM "$probe"
status=0
wait "$probe" || status=$?
test "$status" = 143
test -f finished-0
test -f finished-1
test ! -f started-2
test ! -f started-3
echo "Stopping the probe drains only the active compiles before returning"
