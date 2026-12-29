/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
Statement checks and a strict adjacent-exchange witness for Cheap dances.
-/
import Dance

namespace DanceAudit
open Dance

/-- Each transition exchanges distinct neighbours. No idle steps. -/
def Adjacent : List Nat → List (List Nat) → Prop
  | _, [] => True
  | l, r :: rs =>
    (∃ (p q : List Nat) (a b : Nat), a ≠ b ∧ l = p ++ a :: b :: q ∧
      r = p ++ b :: a :: q) ∧ Adjacent r rs

private theorem tight (w l : List Nat) (hn : l.Nodup)
    (he : cost l (rowsOf l w) = 2 * w.length) : Adjacent l (rowsOf l w) := by
  induction w generalizing l with
  | nil => trivial
  | cons i w ih =>
    have hn' := (swapAt_perm i l).nodup_iff.2 hn
    have hc := (rowsOf_cost w _ hn').2
    have hs := (swapAt_step i hn).2
    simp only [rowsOf, cost, List.length_cons] at he
    refine ⟨?_, ih _ hn' (by omega)⟩
    rcases swapAt_cases i l with h | ⟨p, a, b, q, hl, hr⟩
    · have hz : stepCost l (swapAt i l) = 0 := by rw [h, stepCost_self]
      omega
    · refine ⟨p, q, a, b, ?_, hl, hr⟩
      intro hab
      have h : swapAt i l = l := by rw [hr, hl, hab]
      have hz : stepCost l (swapAt i l) = 0 := by rw [h, stepCost_self]
      omega

/-- One and the same witness attains the claimed cost and exchange count. -/
theorem strict_optimum (n : Nat) :
    (∃ D, Full n D ∧ Adjacent (List.range n) D ∧ NoReversal (List.range n) D ∧
      cost (List.range n) D = (n-1)*(n-2) ∧ 2 * D.length = (n-1)*(n-2)) ∧
    ∀ D, Full n D → NoReversal (List.range n) D → (n-1)*(n-2) ≤ cost (List.range n) D := by
  refine ⟨?_, (least_cost n).2⟩
  obtain ⟨w, hw, hlen⟩ := (fewest_exchanges n).1
  have hf : Full n (rowsOf (List.range n) w) := by
    refine ⟨rowsOf_perm w _, ?_⟩
    intro a b ha hb hab
    obtain ⟨k, hk⟩ := hw a b ha hb hab
    exact ⟨_, rowsOf_mem w _ k, hk⟩
  obtain ⟨hr, hc⟩ := rowsOf_cost w _ (List.nodup_range (n := n))
  have hl := (least_cost n).2 _ hf hr
  have size (v l : List Nat) : (rowsOf l v).length = v.length := by
    induction v generalizing l with
    | nil => rfl
    | cons i v ih => simp only [rowsOf, List.length_cons, ih]
  exact ⟨_, hf, tight w _ List.nodup_range (by omega), hr, by omega, by rw [size]; omega⟩

theorem unrestricted (n : Nat) :
    (∀ D, Full n D → 2*((n-1)*(n-2)) ≤ 3 * cost (List.range n) D) ∧
    ∃ D, Full n D ∧ cost (List.range n) D = (n-1)*(n-2) := by
  obtain ⟨D, hf, _, hc⟩ := (least_cost n).1
  exact ⟨any_lower n, D, hf, hc⟩

-- Empty tails, last-row meetings, malformed rows and nonconsecutive triples.
example : Full 0 [] := ⟨by simp, by simp⟩
example : Full 1 [] := ⟨by simp, by intro a b ha hb h; omega⟩
example : Full 2 [] ∧ cost (List.range 2) [] = 0 :=
  ⟨full_of _ _ (by decide) (by decide), rfl⟩
example : ¬ Full 3 [] := by
  intro h
  obtain ⟨l, hl, hb⟩ := h.meet 0 2 (by decide) (by decide) (by decide)
  have e : l = List.range 3 := by simpa using hl
  subst l
  have := pos_beside List.nodup_range hb
  rw [pos_range (by decide), pos_range (by decide)] at this
  omega
example : Full 3 [[0,2,1]] := full_of _ _ (by decide) (by decide)
example : ¬ Full 2 [[0,0]] := fun h =>
  (by decide : ¬ [0,0].Perm (List.range 2)) (h.rows _ (by simp))
example : Reverses [0,1,2,3,4] [4,1,2,3,0] := by decide
example : NoReversal [0,1,2] [[1,2,0],[2,1,0]] := ⟨by decide, by decide, trivial⟩
example : swapAt 2 [0,1,2] = [0,1,2] := rfl
example : stepCost [0,1,2,3] [1,0,3,2] = 4 ∧ ¬ Reverses [0,1,2,3] [1,0,3,2] := by decide

#check Dance.least_cost
#check Dance.fewest_exchanges
#check Dance.any_lower
#check Dance.question
#check Dance.thirty_four
#print axioms strict_optimum
#print axioms unrestricted
end DanceAudit
