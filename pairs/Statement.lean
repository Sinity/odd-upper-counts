import Limit
import Intervals

/-! The principal results, stated with Mathlib alone. The definitions before
`places` do not depend on the other files. -/
open Filter Topology Asymptotics Nat

namespace DescentPairs

/-- D(w) = {i : 1 ≤ i ≤ n−1, w(i) > w(i+1)}. Positions in `Fin n` start at
zero, so a and b are the places i and i+1 of the paper. -/
def descents {n : ℕ} (w : Equiv.Perm (Fin n)) : Set ℕ :=
  {i | ∃ a b : Fin n, a.val + 1 = i ∧ b.val = i ∧ w b < w a}

/-- F(n), the number of different pairs (D(w), D(w⁻¹)). -/
noncomputable def F (n : ℕ) : ℕ :=
  (Set.range fun w : Equiv.Perm (Fin n) => (descents w, descents w⁻¹)).ncard

/-- A set S of places from 1 to n−1 is given by the numbers j = i−1 in `Fin (n-1)`. -/
def gapset {n : ℕ} (S : Finset (Fin (n-1))) : Set ℕ := {i | ∃ j ∈ S, j.val + 1 = i}

/-- The pair (S, T) occurs. -/
def Occurs {n : ℕ} (S T : Finset (Fin (n-1))) : Prop :=
  ∃ w : Equiv.Perm (Fin n), descents w = gapset S ∧ descents w⁻¹ = gapset T

/-- α(S) in decreasing order, the lengths after cutting 1, ..., n behind each
place in S. Mathlib's `compositionAsSetEquiv` turns S into a composition. The
sorted δ(S) is `parts Sᶜ`. -/
def parts {n : ℕ} (S : Finset (Fin (n-1))) : n.Partition :=
  Nat.Partition.ofComposition n ((compositionAsSetEquiv n).symm S).toComposition

/-- Sum of the k largest parts. -/
def largest {n : ℕ} (k : ℕ) (X : n.Partition) : ℕ := ((X.parts.sort (· ≥ ·)).take k).sum

/-- Dominance order on the partitions of n. -/
def Dominated {n : ℕ} (X Y : n.Partition) : Prop := ∀ k, largest k X ≤ largest k Y

/-- The number of orders of the parts, r!/∏ m_j! for multiplicities m_j. -/
def orders {n : ℕ} (X : n.Partition) : ℕ :=
  X.parts.card ! / ∏ j ∈ X.parts.toFinset, (X.parts.count j)!

/-- One-based positions of a set of gaps. -/
def places {n : ℕ} (S : Finset (Fin n)) : Set ℕ := (fun i : Fin n => i.val + 1) '' S

lemma places_injective (n : ℕ) : Function.Injective (places (n := n)) := by
  intro S T h
  have inj : Function.Injective fun i : Fin n => i.val + 1 := fun i j e => by
    simp only at e
    omega
  exact Finset.coe_injective (inj.image_injective h)

lemma descents_eq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    descents w = places (JointDescents.drops w) := by
  ext i
  constructor
  · rintro ⟨a,b,ha,hb,lt⟩
    exact ⟨a,Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,b,by omega,lt⟩),ha⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨_,b,hb,lt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    simp only at e
    exact ⟨a,b,e,by omega,lt⟩

/-- F(n) is the count of the other files. -/
theorem counted (n : ℕ) : F n = (JointDescents.realized n).card := by
  have inj : Function.Injective (Prod.map (places (n := n)) (places (n := n))) :=
    (places_injective n).prodMap (places_injective n)
  have e : (Set.range fun w : Equiv.Perm (Fin n) => (descents w, descents w⁻¹)) =
      Prod.map places places ''
        (↑(JointDescents.realized n) : Set (Finset (Fin n) × Finset (Fin n))) := by
    unfold JointDescents.realized
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,← Set.range_comp]
    congr 1
    funext w
    simp only [Function.comp,Prod.map,descents_eq]
    rfl
  rw [F,e,Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset]

lemma places_lift {n : ℕ} (S : Finset (Fin (n-1))) :
    places (JointDescents.lift S) = gapset S := by
  ext i
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨j,hj,g⟩ := (JointDescents.mem_lift S a).mp ha
    simp only at e
    exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,e⟩
    exact ⟨⟨j.val,by omega⟩,(JointDescents.mem_lift S _).mpr ⟨j,hj,rfl⟩,e⟩

lemma occurs_iff {n : ℕ} (S T : Finset (Fin (n-1))) :
    Occurs S T ↔ (JointDescents.lift S,JointDescents.lift T) ∈ JointDescents.realized n := by
  simp only [Occurs,JointDescents.realized,Finset.mem_image,Finset.mem_univ,true_and,
    Prod.mk.injEq,← places_lift,descents_eq,(places_injective n).eq_iff]
  rfl

/-- The criterion (2). For |S| < |T| exchange the two sets. -/
theorem criterion {n : ℕ} (S T : Finset (Fin (n-1))) (h : T.card ≤ S.card) :
    Occurs S T ↔ Dominated (parts T) (parts Sᶜ).conjugate := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · refine iff_of_true ⟨1,?_,?_⟩ fun k => ?_
    · ext i; exact ⟨fun ⟨a,_⟩ => a.elim0,fun ⟨a,_⟩ => a.elim0⟩
    · ext i; exact ⟨fun ⟨a,_⟩ => a.elim0,fun ⟨a,_⟩ => a.elim0⟩
    · rw [Subsingleton.elim (parts T) (parts Sᶜ).conjugate]
  · have genuine (R : Finset (Fin (n-1))) :
        JointDescents.gaps (JointDescents.lift R) = JointDescents.lift R :=
      JointDescents.valid _ (JointDescents.lift_board R)
    rw [occurs_iff]
    refine Iff.trans ?_ (JointDescents.dominates_columns S T)
    rw [← JointDescents.criterion _ _ hn (genuine S) (genuine T)
      (by simpa [JointDescents.lift] using h)]
    simp only [JointDescents.realized,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]

/-- The common shape. It has exactly |T|+1 rows and n−|S| columns. -/
theorem shape {n : ℕ} (hn : 0 < n) (S T : Finset (Fin (n-1))) (le : T.card ≤ S.card)
    (h : Dominated (parts T) (parts Sᶜ).conjugate) :
    ∃ X : n.Partition, Dominated (parts T) X ∧ Dominated X (parts Sᶜ).conjugate ∧
      X.parts.card = T.card + 1 ∧ largest 1 X = n - S.card :=
  JointDescents.common_shape hn S T le h

/-- An exchange of the two sets inverts the permutation. -/
theorem exchange {n : ℕ} (S T : Finset (Fin (n-1))) : Occurs S T ↔ Occurs T S := by
  constructor <;> rintro ⟨w,a,b⟩ <;> exact ⟨w⁻¹,b,by rwa [inv_inv]⟩

/-- Jandhyala's Conjecture 5.1: a pair occurs iff its two dominance intervals meet. -/
theorem intervals {n : ℕ} (S T : Finset (Fin (n-1))) :
    Occurs S T ↔ ∃ X : n.Partition,
      (Dominated (parts S) X ∧ Dominated X (parts Sᶜ).conjugate) ∧
      (Dominated (parts T) X ∧ Dominated X (parts Tᶜ).conjugate) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have all (X Y : Nat.Partition 0) : Dominated X Y := fun k => by rw [Subsingleton.elim X Y]
    exact iff_of_true ((criterion S T (by simp [Finset.eq_empty_of_isEmpty])).mpr (all _ _))
      ⟨parts S,⟨all _ _,all _ _⟩,all _ _,all _ _⟩
  · rw [occurs_iff]
    exact JointDescents.intervals hn S T

/-- Formula (3), when the comparison of two partitions fails. -/
theorem failure {n : ℕ} (X Y : n.Partition) : ¬ Dominated X Y.conjugate ↔
    ∃ k l, 1 ≤ k ∧ k ≤ X.parts.card ∧ 1 ≤ l ∧ l ≤ Y.parts.card ∧
      n + k*l < largest k X + largest l Y :=
  JointDescents.failure X Y

open scoped Classical in
/-- Equation (4), without subtraction. -/
theorem grouped (n : ℕ) : F n + 2 * ∑ X : n.Partition, ∑ Y : n.Partition,
    (if Dominated X Y.conjugate then 0 else orders X * orders Y) = 4^(n-1) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have all (X Y : Nat.Partition 0) : Dominated X Y := fun k => by rw [Subsingleton.elim X Y]
    have one : F 0 = 1 := by
      rw [F,Set.range_unique,Set.ncard_singleton]
    simp [all,one]
  · rw [counted]
    exact JointDescents.grouped n hn

/-- The number of missing pairs with two terms and an explicit error, for every
positive n and φ = (1+√5)/2. -/
theorem bounds (n : ℕ) (hn : 0 < n) :
    |4^(n-1) - (F n : ℝ) - ((2*n+1) * 3^n / 9 - 1) -
        n^3 * Real.goldenRatio^(2*n) / (25 * Real.goldenRatio^6)| ≤
      18 * n^2 * Real.goldenRatio^(2*n-2) + 5 * n^5 * (51/20 : ℝ)^(n-1) +
        8 * n^3 * (2*n^2)^(Nat.sqrt n) * (5/2 : ℝ)^(n-1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have h := JointDescents.missing_bounds (m+1) hn
  rw [counted]
  have e : 2*(m+1)-2 = 2*m := by omega
  have c : JointDescents.cubicRate/4 * (((m+1 : ℕ) : ℝ))^3 * Real.goldenRatio^(2*m) =
      (((m+1 : ℕ) : ℝ))^3 * Real.goldenRatio^(2*(m+1)) / (25 * Real.goldenRatio^6) := by
    rw [JointDescents.cubic_value,JointDescents.second_golden,show 2*(m+1) = 2*m+2 by ring,pow_add]
    ring
  simp only [Nat.add_sub_cancel,e,pow_succ (3:ℝ) m] at h ⊢
  rw [c,mul_comm ((((m+1 : ℕ) : ℝ))^2) 2] at h
  obtain ⟨lo,hi⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The missing fraction divided by n(3/4)ⁿ tends to 8/9. -/
theorem limit :
    Tendsto (fun n : ℕ => (1 - (F n : ℝ) / 4^(n-1)) / (n * (3/4 : ℝ)^n)) atTop (𝓝 (8/9)) := by
  simp only [counted]
  exact JointDescents.limit

/-- 1 − F(n)/4^(n−1) = (8n+4)/9 · (3/4)ⁿ + 4/(25φ⁶) · n³γⁿ + O(n²γⁿ) for
γ = (3+√5)/8 and φ = (1+√5)/2. -/
theorem expansion :
    (fun n : ℕ => 1 - (F n : ℝ) / 4^(n-1) - (8*n+4)/9 * (3/4 : ℝ)^n -
      4 / (25 * Real.goldenRatio^6) * ((n : ℝ)^3 * ((3+√5)/8)^n)) =O[atTop]
      fun n : ℕ => (n : ℝ)^2 * ((3+√5)/8)^n := by
  simp only [counted]
  rw [← JointDescents.second_golden]
  exact JointDescents.expansion

/-- The error in the expansion is at most C n²γⁿ for every positive n. -/
theorem uniform : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    |1 - (F n : ℝ) / 4^(n-1) - (8*n+4)/9 * (3/4 : ℝ)^n -
      4 / (25 * Real.goldenRatio^6) * ((n : ℝ)^3 * ((3+√5)/8)^n)| ≤
        C * ((n : ℝ)^2 * ((3+√5)/8)^n) := by
  simp only [counted]
  rw [← JointDescents.second_golden]
  exact JointDescents.expansion_uniform

/-- Without its second term the expansion has an error of exact order n³γⁿ. -/
theorem second :
    Tendsto (fun n : ℕ => (1 - (F n : ℝ) / 4^(n-1) - (8*n+4)/9 * (3/4 : ℝ)^n) /
      ((n : ℝ)^3 * ((3+√5)/8)^n)) atTop (𝓝 (4 / (25 * Real.goldenRatio^6))) := by
  simp only [counted]
  rw [← JointDescents.second_golden]
  exact JointDescents.second_limit

/-- The constant of the second term. -/
theorem constant : 0 < 4 / (25 * Real.goldenRatio^6) ∧
    4 / (25 * Real.goldenRatio^6) = (36-16*√5)/25 := by
  rw [← JointDescents.second_golden]
  exact ⟨JointDescents.second_positive,rfl⟩

/-- Jandhyala's Conjecture 3.8 for every n ≥ 2. -/
theorem bounded : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    2/27 ≤ (1 - (F n : ℝ) / 4^(n-1)) / (n * (3/4 : ℝ)^n) ∧
      (1 - (F n : ℝ) / 4^(n-1)) / (n * (3/4 : ℝ)^n) ≤ C := by
  simp only [counted]
  exact JointDescents.bounded

/-- Every pair occurs at n = 1. -/
theorem first : 1 - (F 1 : ℝ) / 4^(1-1) = 0 := by
  rw [counted]
  exact JointDescents.missing_first

/-- Some pair is missing for every n ≥ 2. -/
theorem positive (n : ℕ) (hn : 2 ≤ n) : 0 < 1 - (F n : ℝ) / 4^(n-1) := by
  rw [counted]
  exact JointDescents.missing_positive n hn

end DescentPairs
