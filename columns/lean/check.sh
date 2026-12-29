#!/usr/bin/env bash
# Clean replay. Needs only Lean 4.37.1, no Mathlib. usage: bash check.sh
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1'
files="Columns Heights TwoRows"
for f in $files; do
  if grep -nE '\b(sorry|admit|native_decide|unsafe|axiom)\b' "$f.lean" | grep -v '^[0-9]*:#print axioms'; then exit 1; fi
done
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for f in $files; do LEAN_PATH="$out" lean -j1 -DwarningAsError=true -o "$out/$f.olean" "$f.lean"; done
