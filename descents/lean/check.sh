#!/usr/bin/env bash
# Run with lake env bash check.sh in a prepared Lake project (see README).
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/Stanley.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/Stanley.lean"
cd "$out"
sha256sum Stanley.lean
lean -j1 -o Stanley.olean Stanley.lean
cat > Audit.lean <<'LEAN'
import Stanley
#check Stanley.LTS.recurrence
#check Stanley.LTS.scalar
#check StanleyBits.lts_parity
#check StanleyBits.lts_exact_cut
#check StanleyBits.lts_scale
LEAN
names=(
  Stanley.{beta_dp,beta_step,recurrence,f_beta,LTS.recurrence,H_count,LTS.scalar}
  OddCut.{mem_chains,count,fiber,states,multiplicity,cut,fair,cancellation,all_masks,boolean,tied_ranks}
  StanleyBits.{binary,bridge,beta,bias,bias_all,exact_cut,lts_exact_cut,beta_all,lts_parity,lts_scale}
)
printf '#print axioms %s\n' "${names[@]}" >> Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} theorem reports."
