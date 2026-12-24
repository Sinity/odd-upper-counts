module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

public section

/-!
# Families of sets with parity conditions

Source: https://mathoverflow.net/questions/420184
Original formalization of the family: @zarnab222-dev

The update to the question asks for existence and the exact value of the
limiting constant. The ground set is Fin n. The parity count includes X
itself, and the empty family counts. Thus log of the cardinality is
defined for all n, including n = 0.
-/

namespace OMA.OddUpperCounts

/-- The families S of subsets of Fin n in which every member lies in an odd number of members. -/
@[expose] def F (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun S => ∀ X ∈ S, Odd ((S.filter (fun Y => X ⊆ Y)).card))

end OMA.OddUpperCounts

/-- The limit requested in the update to MathOverflow question 420184. -/
theorem OMA.solution :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 ((OMA.OddUpperCounts.F n).card : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (Real.logb 2 (3 / 2))) := by
  sorry
