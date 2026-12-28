import Evaluation
import Mathlib.Tactic.IntervalCases

namespace Fourteen
open Finset

private lemma split_sum (f : ℕ → ℕ) (m n : ℕ) :
    (∑ i ∈ range n, f (2*m*n+i)) + (∑ i ∈ range n, f ((2*m+1)*n+i)) =
    (∑ i ∈ range n, f (m*(n+n)+i)) + (∑ i ∈ range n, f (m*(n+n)+(n+i))) := by
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i _
    congr 1
    ring
  · apply sum_congr rfl
    intro i _
    congr 1
    ring

theorem tally_sum (d m : ℕ) :
    tally d m = ∑ j ∈ range (2 ^ d), 2048 ^ residue (m * 2 ^ d + j) := by
  induction d generalizing m with
  | zero => simp [tally]
  | succ d ih =>
    rw [tally, ih, ih, pow_succ, Nat.mul_two, sum_range_add]
    exact split_sum (fun j => 2048 ^ residue j) m (2^d)

def count (r : ℕ) := ((range 1024).filter fun m => residue m = r).card

lemma bound (r : ℕ) : count r ≤ 1024 :=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

lemma expansion : tally 10 0 =
    count 0 + 2048 * count 1 + 2048^2 * count 2 + 2048^3 * count 3 := by
  have eq (r : ℕ) : count r = ∑ m ∈ range 1024, if residue m = r then 1 else 0 := by
    rw [← sum_filter]
    simp [count]
  rw [tally_sum]
  simp only [Nat.zero_mul, Nat.zero_add, show (2:ℕ)^10 = 1024 by decide, eq, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have lt : residue i < 4 := Nat.mod_lt _ (by decide)
  generalize residue i = j at *
  interval_cases j <;> decide

theorem histogram (r : ℕ) (hr : r < 4) : count r = 256 := by
  have t := uniform
  rw [expansion] at t
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  have h3 := bound 3
  norm_num at t
  interval_cases r <;> omega

/-- Count masks by the full recurrence, allowing the other three bits
to be chosen in any manner, even depending on the ten active bits. -/
theorem recurrence_histogram (b F : ℕ → ℕ → ZMod 4)
    (h : ∀ m < 1024, ActiveCuts.Recurrence (b m) (F m))
    (same : ∀ m < 1024, ∀ j < 14, j ≠ 3 → j ≠ 7 → j ≠ 11 → b m j = ActiveCuts.packed m j)
    (r : ZMod 4) : ((range 1024).filter fun m => F m 14 = r).card = 256 := by
  have e : (range 1024).filter (fun m => F m 14 = r) =
      (range 1024).filter (fun m => residue m = r.val) := by
    apply filter_congr
    intro m hm
    have lt : residue m < 4 := Nat.mod_lt _ (by decide)
    rw [ActiveCuts.from_mask m (h m (mem_range.mp hm)) (same m (mem_range.mp hm))]
    constructor
    · intro he
      rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
    · intro he
      rw [he,ZMod.natCast_zmod_val]
  rw [e]
  exact histogram r.val r.val_lt

end Fourteen
#check @Fourteen.recurrence_histogram
#print axioms Fourteen.histogram
#print axioms Fourteen.recurrence_histogram
