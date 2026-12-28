#!/usr/bin/env bash
# From the pinned Lake project, run lake env bash /path/to/check.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src"/{Cuts,Fourteen,Evaluation,Histogram}.lean "$out/"
cd "$out"
sha256sum *.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Cuts Fourteen Evaluation Histogram; do
  lean -j1 -o "$module.olean" "$module.lean"
done
names=(
  Fourteen.uniform
  ActiveCuts.ignore
  ActiveCuts.fourteen
  ActiveCuts.solves
  ActiveCuts.evaluate
  ActiveCuts.from_mask
  Fourteen.tally_sum
  Fourteen.bound
  Fourteen.expansion
  Fourteen.histogram
  Fourteen.recurrence_histogram
)
{
  echo 'import Histogram'
  printf '#check %s\n' "${names[@]}"
  printf '#print axioms %s\n' "${names[@]}"
} > Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  report=$(grep -F "'$name' " audit.log)
  [[ $report == "'$name' does not depend on any axioms" ]] && continue
  prefix="'$name' depends on axioms: ["
  [[ $report == "$prefix"*"]" ]] || { echo "Missing axiom report for $name" >&2; exit 1; }
  axioms=${report#"$prefix"}
  axioms=${axioms%]}
  for axiom in ${axioms//,/ }; do
    case "$axiom" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Unexpected dependency $axiom in $name" >&2; exit 1 ;;
    esac
  done
done
echo "Verified ${#names[@]} theorem reports."
