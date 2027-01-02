#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
lean_src="${LEAN4_SRC:-$repo_root/third_party/lean4-src}"
lean_prefix="$(lean --print-prefix)"

if [[ ! -f "$lean_src/src/library/ir_types.h" || ! -f "$lean_src/src/library/ir_interpreter.cpp" ]]; then
  echo "error: Lean source not found at $lean_src; run npm run fetch:lean first" >&2
  exit 1
fi

test_dir="$(mktemp -d /tmp/vir-package-ir-builders.XXXXXX)"
trap 'rm -rf "$test_dir"' EXIT

node "$repo_root/scripts/native/check-ir-codec-tags.mjs" --write
node "$repo_root/scripts/native/interpreter-abi.mjs" \
  "$lean_src/src/library/ir_interpreter.cpp" \
  "$lean_src/src/runtime/io.h" \
  "$lean_src/src/include/lean/lean.h" \
  "$test_dir/vir_interpreter_abi.h"

compile_flags=(
  -std=c++20
  -O2
  -I"$test_dir"
  -I"$lean_src/src"
  -I"$lean_prefix/include"
  -I"$repo_root/wasm/upstream_shim"
  -I"$repo_root/build/generated/wasm/package"
)
link_flags=(
  -L"$lean_prefix/lib/lean"
  "-Wl,-rpath,$lean_prefix/lib/lean"
  -lleanshared
)

"${CXX:-c++}" "${compile_flags[@]}" \
  "$repo_root/wasm/upstream_shim/package/package_ir_builders.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_ir_builders_test.cpp" \
  "${link_flags[@]}" \
  -o "$test_dir/package-ir-builders-test"

"$test_dir/package-ir-builders-test"

"${CXX:-c++}" "${compile_flags[@]}" \
  "$repo_root/wasm/upstream_shim/package/package_ir_builders.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_section_directory.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_ir_decoder.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_ir_decoder_test.cpp" \
  "${link_flags[@]}" \
  -o "$test_dir/package-ir-decoder-test"

"$test_dir/package-ir-decoder-test"

# Exercise the alternate float-literal decoder mode too so both pre-4.38
# rejection and 4.38+ Float/Float32 literal decoding stay covered on every toolchain.
alt_dir="$test_dir/alt-float-mode"
mkdir -p "$alt_dir"
if grep -q '#define VIR_IR_FLOAT_LITERALS 1' "$test_dir/vir_interpreter_abi.h"; then
  sed 's/#define VIR_IR_FLOAT_LITERALS 1/#define VIR_IR_FLOAT_LITERALS 0/' \
    "$test_dir/vir_interpreter_abi.h" > "$alt_dir/vir_interpreter_abi.h"
else
  sed 's/#define VIR_IR_FLOAT_LITERALS 0/#define VIR_IR_FLOAT_LITERALS 1/' \
    "$test_dir/vir_interpreter_abi.h" > "$alt_dir/vir_interpreter_abi.h"
fi

"${CXX:-c++}" \
  -std=c++20 \
  -O2 \
  -I"$alt_dir" \
  -I"$lean_src/src" \
  -I"$lean_prefix/include" \
  -I"$repo_root/wasm/upstream_shim" \
  -I"$repo_root/build/generated/wasm/package" \
  "$repo_root/wasm/upstream_shim/package/package_ir_builders.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_section_directory.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_ir_decoder.cpp" \
  "$repo_root/wasm/upstream_shim/package/package_ir_decoder_test.cpp" \
  "${link_flags[@]}" \
  -o "$test_dir/package-ir-decoder-alt-test"

"$test_dir/package-ir-decoder-alt-test"

"${CXX:-c++}" "${compile_flags[@]}" \
  "$repo_root/wasm/upstream_shim/runtime/io_error.cpp" \
  "$repo_root/wasm/upstream_shim/runtime/io_error_test.cpp" \
  "${link_flags[@]}" \
  -o "$test_dir/io-error-test"

"$test_dir/io-error-test"
