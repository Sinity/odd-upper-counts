#!/usr/bin/env bash
# From the pinned Lake project, run lake env bash /path/to/check.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src"/{Shape,Runs,Prefix,Criterion,Deficit}.lean "$out/"
cd "$out"
sha256sum *.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Shape Runs Prefix Criterion Deficit; do
  lean -j1 -o "$module.olean" "$module.lean"
done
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
  JointDescents.margins
  JointDescents.Growth.smaller
  JointDescents.Growth.legal
  JointDescents.Growth.commute
  JointDescents.Growth.Diagram.down
  JointDescents.Growth.Diagram.vanish
  JointDescents.Growth.Diagram.reflect
  JointDescents.Growth.Diagram.hit
  JointDescents.Growth.Diagram.anti
  JointDescents.Growth.Diagram.only
  JointDescents.Growth.adjacent
  JointDescents.Growth.Diagram.order
  JointDescents.Growth.inverse
  JointDescents.depth_le
  JointDescents.depth_pos
  JointDescents.sorted_within
  JointDescents.rerank
  JointDescents.good_columns
  JointDescents.height_step
  JointDescents.edge
  JointDescents.peel
  JointDescents.column_walk
  JointDescents.tableau
  JointDescents.column_strict
  JointDescents.no_rise
  JointDescents.height_bound
  JointDescents.forced
  JointDescents.Growth.declines
  JointDescents.Growth.column_corner
  JointDescents.Growth.column_remove
  JointDescents.Growth.transposed
  JointDescents.Growth.complement
  JointDescents.desc_reversed
  JointDescents.row_at
  JointDescents.eq_at_gaps
  JointDescents.rise_at
  JointDescents.realize
  JointDescents.telescope
  JointDescents.sum_lines
  JointDescents.layer_count
  JointDescents.layer_sum
  JointDescents.entry
  JointDescents.twice
  JointDescents.anti_lines
  JointDescents.sum_flip
  JointDescents.dual_bound
  JointDescents.label_mono
  JointDescents.fill
  JointDescents.sufficient
  JointDescents.criterion
  JointDescents.tilt_insert
  JointDescents.moments
  JointDescents.weighted_starts
  JointDescents.charge
  JointDescents.light_le
  JointDescents.pair_charge
  JointDescents.advance
  JointDescents.pair_decay
  JointDescents.board_card
  JointDescents.equal_between
  JointDescents.strip_board
  JointDescents.strips_of_mass
  JointDescents.started_disjoint
  JointDescents.starts_count
  JointDescents.all_starts
  JointDescents.start_obstructs
  JointDescents.holds_lower
  JointDescents.lower_term
  JointDescents.lower_count
  JointDescents.full_mass
  JointDescents.cut_cross
  JointDescents.smaller_failure
  JointDescents.pad
  JointDescents.cover
  JointDescents.avoid_count
  JointDescents.counted_union
  JointDescents.count_short
  JointDescents.count_long
  JointDescents.cover_deficit
  JointDescents.upper_count
  JointDescents.valid
  JointDescents.real_iff
  JointDescents.swap_first
  JointDescents.enumeration
  JointDescents.encoding
  JointDescents.deficit_bounds
  JointDescents.jandhyala
)
{
  echo 'import Deficit'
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
