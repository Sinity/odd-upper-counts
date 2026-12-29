#!/usr/bin/env bash
# Clean replay of Dance.lean and Audit.lean. Needs only Lean 4.37.1, no Mathlib. usage: bash check.sh
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1'
if grep -nE '\b(sorry|admit|native_decide|unsafe|axiom)\b' Dance.lean Audit.lean | grep -v '#print axioms'; then exit 1; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
lean -j1 -DwarningAsError=true -o "$build/Dance.olean" Dance.lean
LEAN_PATH="$build" lean -j1 -DwarningAsError=true Audit.lean
