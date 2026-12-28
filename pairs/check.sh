#!/usr/bin/env bash
# From the pinned Lake project, run lake env bash /path/to/check.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src"/{Shape,Runs,Prefix}.lean "$out/"
cd "$out"
sha256sum Shape.lean Runs.lean Prefix.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o Shape.olean Shape.lean
lean -j1 -o Runs.olean Runs.lean
lean -j1 -o Prefix.olean Prefix.lean
names=(
  JointDescents.represented
  JointDescents.label_count
  JointDescents.label_positive
  JointDescents.conjugate_mono
  JointDescents.conjugate_concave
  JointDescents.conjugate_width
  JointDescents.largest_cap
  JointDescents.largest_full
  JointDescents.largest_hook
  JointDescents.prefixes
  JointDescents.common
  JointDescents.label_card
  JointDescents.gaps_total
  JointDescents.oriented
  JointDescents.shape
  JointDescents.witnessLength
  JointDescents.no_cut
  JointDescents.along
  JointDescents.rise
  JointDescents.fall
  JointDescents.one_cell
  JointDescents.necessary
  JointDescents.crossing
  JointDescents.by_runs
  JointDescents.witness
  JointDescents.starts_many
  JointDescents.starts_injective
  JointDescents.mass_bound
  JointDescents.obstruction_length
  JointDescents.disjoint_failures
)
{
  echo 'import Prefix'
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
