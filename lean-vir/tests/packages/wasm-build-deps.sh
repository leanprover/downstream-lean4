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
