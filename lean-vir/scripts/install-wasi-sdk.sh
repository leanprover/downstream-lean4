#!/usr/bin/env bash
#
# Copyright (c) 2026 Lean FRO LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Author: Emilio J. Gallego Arias

set -euo pipefail

cd "$(dirname "$0")/.."

version="${WASI_SDK_VERSION:-33}"
version_full="${WASI_SDK_VERSION_FULL:-33.0}"
host_os="${WASI_SDK_OS:-}"
host_arch="${WASI_SDK_ARCH:-}"

if [ -z "$host_os" ]; then
  case "$(uname -s)" in
    Linux) host_os=linux ;;
    Darwin) host_os=macos ;;
    *) echo "error: unsupported OS $(uname -s); set WASI_SDK_OS manually" >&2; exit 1 ;;
  esac
fi

if [ -z "$host_arch" ]; then
  case "$(uname -m)" in
    x86_64|amd64) host_arch=x86_64 ;;
    aarch64|arm64) host_arch=arm64 ;;
    riscv64) host_arch=riscv64 ;;
    *) echo "error: unsupported architecture $(uname -m); set WASI_SDK_ARCH manually" >&2; exit 1 ;;
  esac
fi

asset="wasi-sdk-${version_full}-${host_arch}-${host_os}.tar.gz"
url="https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-${version}/${asset}"
cache_dir=".tools/cache"
install_dir=".tools/wasi-sdk-${version_full}-${host_arch}-${host_os}"
archive="${cache_dir}/${asset}"
expected_sha="${WASI_SDK_SHA256:-}"

if [ "$version" = "33" ] && [ "$version_full" = "33.0" ] && [ "$host_arch" = "x86_64" ] && [ "$host_os" = "linux" ]; then
  expected_sha="0ba8b5bfaeb2adf3f29bab5841d76cf5318ab8e1642ea195f88baba1abd47bce"
fi

mkdir -p "$cache_dir" .tools

download_tmp=""
extract_tmp=""
link_tmp=""
staged_sdk=""
cleanup() {
  if [ -n "$download_tmp" ]; then rm -f "$download_tmp"; fi
  if [ -n "$extract_tmp" ]; then rm -rf "$extract_tmp"; fi
  if [ -n "$link_tmp" ]; then rm -rf "$link_tmp"; fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

has_compiler() {
  [ -f "$1/bin/clang" ] && [ -x "$1/bin/clang" ]
}

stage_archive() {
  staged_sdk=""
  if [ -n "$extract_tmp" ]; then rm -rf "$extract_tmp"; fi
  extract_tmp="$(mktemp -d .tools/.extract-wasi-sdk.XXXXXX)" || return 1
  tar -xzf "$1" -C "$extract_tmp" || return 1
  local entries=("$extract_tmp"/*)
  if [ "${#entries[@]}" -ne 1 ] || ! has_compiler "${entries[0]}"; then
    echo "error: WASI SDK archive does not contain a compiler: $1" >&2
    return 1
  fi
  staged_sdk="${entries[0]}"
}

verify_archive() {
  if [ -n "$expected_sha" ]; then
    printf '%s  %s\n' "$expected_sha" "$1" | sha256sum --check --status
  else
    stage_archive "$1"
  fi
}

if [ -z "$expected_sha" ]; then
  echo "warning: no SHA-256 configured for ${asset}" >&2
fi

if [ ! -f "$archive" ] || ! verify_archive "$archive"; then
  download_tmp="$(mktemp "$archive.tmp.XXXXXX")"
  echo "downloading $url"
  curl --fail --location --progress-bar "$url" --output "$download_tmp"
  if ! verify_archive "$download_tmp"; then
    echo "error: downloaded WASI SDK archive failed verification: $asset" >&2
    exit 1
  fi
  # Fresh downloads must contain a usable layout even when the digest matches.
  if [ -z "$staged_sdk" ]; then stage_archive "$download_tmp"; fi
  mv -f "$download_tmp" "$archive"
  download_tmp=""
fi

if ! has_compiler "$install_dir"; then
  if [ -z "$staged_sdk" ]; then stage_archive "$archive"; fi
  rm -rf "$install_dir"
  mv "$staged_sdk" "$install_dir"
fi

sdk_link=".tools/wasi-sdk"
if [ ! -L "$sdk_link" ] || [ ! "$sdk_link" -ef "$install_dir" ]; then
  link_tmp="$(mktemp -d .tools/.link-wasi-sdk.XXXXXX)"
  ln -s "${install_dir##*/}" "$link_tmp/wasi-sdk"
  # Rename the link itself. mv can follow an existing symlink to a directory.
  node -e 'require("node:fs").renameSync(process.argv[1], process.argv[2])' \
    "$link_tmp/wasi-sdk" "$sdk_link"
fi

echo "installed $install_dir"
echo "WASI_SDK_PATH=$PWD/.tools/wasi-sdk"
