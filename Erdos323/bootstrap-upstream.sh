#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test -f lean-toolchain
if test -d OAI; then
  echo "OAI already exists. Start from a fresh directory to guarantee the locked upstream source."
  exit 1
fi
revision=0a7d702ba75db81ba09de7600adeefcd637588c1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
git -C "$tmp" init --quiet
git -C "$tmp" remote add origin https://github.com/openai/math.git
git -C "$tmp" fetch --quiet --depth=1 origin "$revision"
test "$(git -C "$tmp" rev-parse FETCH_HEAD)" = "$revision"
git -C "$tmp" archive "$revision" lean/OAI | tar -x -C "$PWD" --strip-components=1
