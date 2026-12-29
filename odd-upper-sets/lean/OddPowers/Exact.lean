import OddPowers.Power
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The dimension of the kernel of `D`

Section 8 of the paper, formula (kernel): `0 ≤ dim ker D - N/r ≤ (q - 2h)^n`, where `r` is the
least power of two with `T^r = 0` and `h` is the rank of `T^(r/2)`.
-/

namespace OddPowers

open Finset Module

section Ranks

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

lemma finrank_map_add (f : V →ₗ[F2] V) (W : Submodule F2 V) :
    finrank F2 (W.map f) + finrank F2 (W ⊓ LinearMap.ker f : Submodule F2 V) = finrank F2 W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype,
    ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq]

/-- The numbers of Jordan blocks of size greater than `i` decrease. This is the comparison of
ranks behind the inequality in the proof. -/
lemma rank_comparison (a R : ℕ → ℕ) (hR : ∀ i, R (i+1) + a i = R i) (ha : Antitone a)
    (m : ℕ) (hm : 0 < m) (h0 : R (2*m) = 0) :
    R 0 ≤ 2*m*a 0 ∧ 2*m*a 0 + 2*m*(2*R m) ≤ R 0 + 2*m*R 0 := by
  have sums : ∀ i j, R i = R (i+j) + ∑ l ∈ range j, a (i+l) := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ← add_assoc i j 1]; have := hR (i+j); omega
  have hB := sums m m
  have hA := sums 0 m
  have hN := sums 0 (2*m)
  rw [← two_mul, h0, zero_add] at hB
  simp only [zero_add] at hA hN
  rw [h0, zero_add] at hN
  constructor
  · rw [hN]
    calc _ ≤ ∑ _l ∈ range (2*m), a 0 := sum_le_sum fun l _ => ha (Nat.zero_le l)
      _ = _ := by simp
  have hlast : 2*m*a (2*m-1) ≤ R 0 := by
    rw [hN]
    calc _ = ∑ _l ∈ range (2*m), a (2*m-1) := by simp
      _ ≤ _ := sum_le_sum fun l hl => ha (by have := mem_range.mp hl; omega)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
  rw [sum_range_succ'] at hA
  rw [sum_range_succ, show m' + 1 + m' = 2*(m'+1) - 1 by omega] at hB
  have hle : ∑ l ∈ range m', a (m'+1+l) ≤ ∑ l ∈ range m', a (l+1) :=
    sum_le_sum fun l _ => ha (by omega)
  have key : a 0 + 2 * R (m'+1) ≤ R 0 + a (2*(m'+1)-1) := by omega
  nlinarith only [Nat.mul_le_mul_left (2*(m'+1)) key, hlast]

/-- For `f^(2m) = 0` on a space of dimension `N`, the dimension of the kernel is at least
`N/(2m)`, and exceeds it by at most `N - 2 rank f^m`. -/
lemma finrank_ker_bounds (f : V →ₗ[F2] V) (m : ℕ) (hm : 0 < m) (h : f ^ (2*m) = 0) :
    finrank F2 V ≤ 2*m*finrank F2 (LinearMap.ker f) ∧
    2*m*finrank F2 (LinearMap.ker f) + 2*m*(2*finrank F2 (LinearMap.range (f^m))) ≤
      finrank F2 V + 2*m*finrank F2 V := by
  have hc := rank_comparison (fun i => finrank F2 (LinearMap.range (f^i) ⊓ LinearMap.ker f : Submodule F2 V))
    (fun i => finrank F2 (LinearMap.range (f^i))) ?_ ?_ m hm ?_
  · change finrank F2 (LinearMap.range (f^0)) ≤ _ ∧ _ ≤ finrank F2 (LinearMap.range (f^0)) + _ * finrank F2 (LinearMap.range (f^0)) at hc
    change _ ≤ 2 * m * finrank F2 (LinearMap.range (f^0) ⊓ LinearMap.ker f : Submodule F2 V) ∧ 2 * m * finrank F2 (LinearMap.range (f^0) ⊓ LinearMap.ker f : Submodule F2 V) + _ ≤ _ at hc
    rw [pow_zero] at hc
    rw [Module.End.one_eq_id, LinearMap.range_id, top_inf_eq, finrank_top] at hc
    exact hc
  · intro i
    have h1 : LinearMap.range (f^(i+1)) = (LinearMap.range (f^i)).map f := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
    change finrank F2 (LinearMap.range (f^(i+1))) + _ = _
    rw [h1]
    exact finrank_map_add f _
  · refine antitone_nat_of_succ_le fun i => Submodule.finrank_mono (inf_le_inf_right _ ?_)
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  · rw [h, LinearMap.range_zero, finrank_bot]

/-- Normal form of an involution `1 + f` with `f^2 = 0`: a basis that it permutes. -/
lemma exists_swap_basis (f : V →ₗ[F2] V) (h : ∀ x, f (f x) = 0) {Q : Type*} [Fintype Q]
    [DecidableEq Q] (hQ : Fintype.card Q = finrank F2 V) :
    ∃ (v : Basis Q F2 V) (π : Q → Q), (∀ p, v p + f (v p) = v (π p)) ∧ (∀ p, π (π p) = p) ∧
      (univ.filter fun p => π p = p).card + 2 * finrank F2 (LinearMap.range f) =
        Fintype.card Q := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    exact h x
  let K' := C ⊓ LinearMap.ker f
  have hsup : LinearMap.range f ⊔ K' = LinearMap.ker f := by
    rw [← sup_inf_assoc_of_le _ hle, hC.sup_eq_top, top_inf_eq]
  have hinf : LinearMap.range f ⊓ K' = ⊥ := by
    rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  have hker : finrank F2 (LinearMap.range f) + finrank F2 K' = finrank F2 (LinearMap.ker f) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) K'
    rw [hsup, hinf, finrank_bot, add_zero] at this
    exact this.symm
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hsum := Submodule.finrank_add_eq_of_isCompl hW
  let w := Module.finBasis F2 W
  let c := Module.finBasis F2 K'
  let I := (Fin (finrank F2 W) ⊕ Fin (finrank F2 W)) ⊕ Fin (finrank F2 K')
  let u : I → V := Sum.elim
    (Sum.elim (fun i => (w i : V)) (fun i => (w i : V) + f (w i))) (fun j => (c j : V))
  have hcard : Fintype.card I = finrank F2 V := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega
  let L := Submodule.span F2 (Set.range u)
  have hmem : ∀ i, u i ∈ L := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hWL : W ≤ L := by
    intro x hx
    have : x = ∑ i, w.repr ⟨x, hx⟩ i • (w i : V) := by
      have := congrArg W.subtype (w.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      exact this.symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem (Sum.inl (Sum.inl i)))
  have hKL : K' ≤ L := by
    intro x hx
    have : x = ∑ i, c.repr ⟨x, hx⟩ i • (c i : V) := by
      have := congrArg K'.subtype (c.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      exact this.symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem (Sum.inr i))
  have hfw : ∀ x ∈ W, f x ∈ L := by
    intro x hx
    have : f x = ∑ i, w.repr ⟨x, hx⟩ i • f (w i : V) := by
      have := congrArg (f ∘ₗ W.subtype) (w.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      refine this.symm.trans (sum_congr rfl fun i _ => ?_)
      rw [map_smul]
      rfl
    rw [this]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := L.sub_mem (hmem (Sum.inl (Sum.inr i))) (hmem (Sum.inl (Sum.inl i)))
    simpa [u] using this
  have hRL : LinearMap.range f ≤ L := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ LinearMap.ker f ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.mem_ker.mp hy, zero_add]
    exact hfw z hz
  have htop : ⊤ ≤ L := by
    rw [← hW.sup_eq_top, ← hsup]
    exact sup_le (sup_le hRL hKL) hWL
  let b := basisOfTopLeSpanOfCardEqFinrank u htop hcard
  have hb : ∀ i, b i = u i := fun i =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank u htop hcard) i
  let e : I ≃ Q := Fintype.equivOfCardEq (hcard.trans hQ.symm)
  let τ : I → I := Sum.map Sum.swap id
  have hτ : ∀ i, u i + f (u i) = u (τ i) := by
    rintro ((i | i) | j)
    · rfl
    · change (w i : V) + f (w i) + f ((w i : V) + f (w i)) = w i
      rw [map_add, h, add_zero, add_assoc]
      have : f (w i : V) + f (w i) = 0 := by
        rw [← two_smul F2, show (2 : F2) = 0 from by decide, zero_smul]
      rw [this, add_zero]
    · change (c j : V) + f (c j) = c j
      rw [LinearMap.mem_ker.mp (c j).2.2, add_zero]
  have hττ : ∀ i, τ (τ i) = i := by
    rintro ((i | i) | j) <;> rfl
  refine ⟨b.reindex e, fun p => e (τ (e.symm p)), ?_, ?_, ?_⟩
  · intro p
    simp only [Basis.reindex_apply, Equiv.symm_apply_apply, hb]
    exact hτ _
  · intro p
    simp [hττ]
  · have hfix : (univ.filter fun p => e (τ (e.symm p)) = p).card = finrank F2 K' := by
      rw [← Fintype.card_fin (finrank F2 K'), ← card_univ]
      symm
      refine card_bij (fun j _ => e (Sum.inr j)) ?_ ?_ ?_
      · intro j _
        simp [τ]
      · intro j _ j' _ h'
        exact Sum.inr_injective (e.injective h')
      · intro p hp
        have hp' := (mem_filter.mp hp).2
        have h2 : τ (e.symm p) = e.symm p := by
          apply e.injective
          rw [hp', Equiv.apply_symm_apply]
        rcases h3 : e.symm p with (i | i) | j
        · rw [h3] at h2
          exact absurd (Sum.inl_injective h2) (by simp)
        · rw [h3] at h2
          exact absurd (Sum.inl_injective h2) (by simp)
        · exact ⟨j, mem_univ _, by rw [← h3, Equiv.apply_symm_apply]⟩
    rw [hfix, hQ]
    omega

end Ranks

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- The matrix of a permutation of order two, plus one, has as rank the number of transpositions. -/
lemma rank_involution {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ι) (hτ : ∀ i, τ (τ i) = i) :
    Fintype.card ι ≤ (univ.filter fun i => τ i = i).card +
      2 * ((Matrix.of fun i j => if i = τ j then (1 : F2) else 0) + 1 : Matrix ι ι F2).rank := by
  classical
  let e := Fintype.equivFin ι
  let R := univ.filter fun i => e i < e (τ i)
  let R' := univ.filter fun i => e (τ i) < e i
  have hRR : R.card = R'.card := by
    refine card_bij (fun i _ => τ i) ?_ ?_ ?_
    · intro i hi
      simpa [R, R', hτ] using hi
    · intro i _ j _ h
      rw [← hτ i, h, hτ]
    · intro i hi
      exact ⟨τ i, by simpa [R, R', hτ] using hi, hτ i⟩
  have hcover : (univ : Finset ι) = (univ.filter fun i => τ i = i) ∪ (R ∪ R') := by
    ext i
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff, R, R']
    rcases lt_trichotomy (e i) (e (τ i)) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (e.injective h).symm
    · exact Or.inr (Or.inr h)
  have hcard : Fintype.card ι ≤ (univ.filter fun i => τ i = i).card + 2 * R.card := by
    have h0 := congrArg Finset.card hcover
    rw [card_univ] at h0
    have h1 := card_union_le (univ.filter fun i => τ i = i) (R ∪ R')
    have h2 := card_union_le R R'
    omega
  let M : Matrix ι ι F2 := (Matrix.of fun i j => if i = τ j then (1 : F2) else 0) + 1
  have hsub : M.submatrix (fun i : R => τ i) (fun i : R => (i : ι)) = 1 := by
    ext i j
    have hi := (mem_filter.mp i.2).2
    have hj := (mem_filter.mp j.2).2
    have hne : τ i ≠ (j : ι) := by
      intro h
      rw [← h, hτ] at hj
      exact absurd hj (not_lt.mpr hi.le)
    simp only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, hne,
      ite_false, add_zero]
    refine if_congr ⟨fun h => Subtype.ext ?_, fun h => by rw [h]⟩ rfl rfl
    rw [← hτ i, h, hτ]
  have hr := Matrix.rank_submatrix_le M (fun i : R => τ i) (fun i : R => (i : ι))
  rw [hsub, Matrix.rank_one, Fintype.card_coe] at hr
  exact hcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hr) _)

/-- The rank of `D^(r/2)`: for `S^2 = 0` with rank `h` the matrix `(1+S)^(⊗n) + 1` has
`N - 2 rank ≤ (q-2h)^n`. -/
lemma rank_dmat (S : Matrix Q Q F2) (hS : S * S = 0) :
    Fintype.card Q ^ n ≤ (Fintype.card Q - 2 * S.rank) ^ n + 2 * (dmat S n).rank ∧
      2 * S.rank ≤ Fintype.card Q := by
  obtain ⟨v, π, hv, hπ, hfix⟩ := exists_swap_basis (V := Q → F2) S.mulVecLin
    (fun x => by simp [Matrix.mulVec_mulVec, hS]) (Q := Q) (by simp)
  have hrank : finrank F2 (LinearMap.range S.mulVecLin) = S.rank :=
    Matrix.finrank_range_mulVecLin S
  rw [hrank] at hfix
  refine ⟨?_, by omega⟩
  let P := (Pi.basisFun F2 Q).toMatrix v
  let P' := v.toMatrix (Pi.basisFun F2 Q)
  let J : Matrix Q Q F2 := Matrix.of fun i j => if i = π j then 1 else 0
  have hP : P' * P = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hYP : (S + 1) * P = P * J := by
    ext p j
    have h1 : ((S + 1) * P) p j = (v j + S.mulVecLin (v j)) p := by
      rw [add_mul, one_mul, Matrix.add_apply, add_comm]
      rfl
    rw [h1, hv, Matrix.mul_apply]
    simp only [J, Matrix.of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rfl
  have hkron : kroneckerPow P' n * dmat S n * kroneckerPow P n = kroneckerPow J n + 1 := by
    rw [dmat, mul_add, mul_one, add_mul, mul_assoc, ← kroneckerPow_mul, ← kroneckerPow_mul,
      ← kroneckerPow_mul, hYP, ← mul_assoc, hP, one_mul, kroneckerPow_one]
  have hperm : kroneckerPow J n =
      Matrix.of fun i j : Site Q n => if i = (fun k => π (j k)) then (1 : F2) else 0 := by
    ext i j
    simp only [kroneckerPow_apply, J, Matrix.of_apply]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ k) (by simp [hk])
  have hle : (kroneckerPow J n + 1).rank ≤ (dmat S n).rank := by
    rw [← hkron]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hinv := rank_involution (fun j : Site Q n => fun k => π (j k)) (fun j => by simp [hπ])
  rw [← hperm] at hinv
  have hfixn : (univ.filter fun j : Site Q n => (fun k => π (j k)) = j).card =
      (univ.filter fun p => π p = p).card ^ n := by
    have : (univ.filter fun j : Site Q n => (fun k => π (j k)) = j) =
        Fintype.piFinset fun _ => univ.filter fun p => π p = p := by
      ext j
      simp [funext_iff]
    rw [this, Fintype.card_piFinset]
    simp
  rw [hfixn, Fintype.card_fun, Fintype.card_fin] at hinv
  have : (univ.filter fun p => π p = p).card = Fintype.card Q - 2 * S.rank := by omega
  rw [this] at hinv
  omega

/-- The number of solutions of `M x = 0`. -/
lemma ncard_ker {ι : Type*} [Fintype ι] (M : Matrix ι ι F2) :
    Set.ncard {x | M.mulVec x = 0} = 2 ^ finrank F2 (LinearMap.ker M.mulVecLin) := by
  classical
  let := Fintype.ofFinite (LinearMap.ker M.mulVecLin)
  have h := Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker M.mulVecLin)
  rw [ZMod.card] at h
  rw [← h, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

/-- Formula (kernel) for a matrix `T` and `r = 2^(s+1)` with `T^r = 0`. -/
theorem kernel_bounds (T : Matrix Q Q F2) (s : ℕ) (hT : T ^ (2 ^ (s+1)) = 0) :
    Fintype.card Q ^ n ≤ 2 ^ (s+1) * finrank F2 (LinearMap.ker (dmat T n).mulVecLin) ∧
    2 ^ (s+1) * finrank F2 (LinearMap.ker (dmat T n).mulVecLin) ≤
      Fintype.card Q ^ n + 2 ^ (s+1) * (Fintype.card Q - 2 * (T ^ (2 ^ s)).rank) ^ n := by
  have hpow : (dmat T n).mulVecLin ^ (2 * 2 ^ s) = 0 := by
    rw [← pow_succ', ← Matrix.mulVecLin_pow, dmat_pow, hT, dmat_zero, Matrix.mulVecLin_zero]
  obtain ⟨h1, h2⟩ := finrank_ker_bounds _ (2 ^ s) (by positivity) hpow
  rw [← pow_succ'] at h1 h2
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at h1 h2
  refine ⟨h1, ?_⟩
  have hr : finrank F2 (LinearMap.range ((dmat T n).mulVecLin ^ (2 ^ s))) =
      (dmat (T ^ (2 ^ s)) n).rank := by
    rw [← Matrix.mulVecLin_pow, dmat_pow, Matrix.finrank_range_mulVecLin]
  rw [hr] at h2
  have h3 := (rank_dmat (n := n) (T ^ (2 ^ s)) (by rw [← pow_two, ← pow_mul, ← pow_succ, hT])).1
  have h4 := Nat.mul_le_mul_left (2 ^ (s+1)) h3
  rw [Nat.mul_add] at h4
  omega

lemma Raises.pow {T : Matrix Q Q F2} {ht : Q → ℕ} {δ : ℕ} (h : Raises T ht δ)
    (m : ℕ) : Raises (T ^ m) ht (m * δ) := by
  induction m with
  | zero =>
    intro p q hne
    rw [pow_zero, Matrix.one_apply] at hne
    split_ifs at hne with e
    · simp [e]
    · exact absurd rfl hne
  | succ m ih =>
    intro p q hne
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hne
    have h1 := ih _ _ (left_ne_zero_of_mul hx)
    have h2 := h _ _ (right_ne_zero_of_mul hx)
    rw [Nat.succ_mul]
    omega

/-- The least power of two that kills `T`. It is not `1`. -/
lemma exists_least_power (T : Matrix Q Q F2) (ht : Q → ℕ) (hup : Up T ht) (hT : T ≠ 0) :
    ∃ s : ℕ, IsLeast {m : ℕ | (∃ s : ℕ, m = 2 ^ s) ∧ T ^ m = 0} (2 ^ (s+1)) ∧
      ∀ e ≤ s, T ^ (2 ^ e) ≠ 0 := by
  classical
  have hnil : ∃ s, T ^ (2 ^ s) = 0 := by
    refine ⟨∑ p, ht p, ?_⟩
    ext p q
    by_contra hne
    have h1 := (show Raises T ht 1 from fun p q h => hup p q h).pow _ p q hne
    have h2 : ht q ≤ ∑ p, ht p := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q)
    have h3 := (∑ p, ht p).lt_two_pow_self
    omega
  let t := Nat.find hnil
  have ht0 : t ≠ 0 := by
    intro h0
    have := Nat.find_spec hnil
    change T ^ (2 ^ t) = 0 at this
    rw [h0, pow_zero, pow_one] at this
    exact hT this
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  refine ⟨s, ⟨⟨⟨s+1, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [← Nat.succ_eq_add_one, ← hs]
    exact Nat.find_spec hnil
  · rintro _ ⟨⟨s', rfl⟩, h⟩
    have := Nat.find_min' hnil h
    exact Nat.pow_le_pow_right (by norm_num) (by rw [← Nat.succ_eq_add_one, ← hs]; exact this)
  · intro e he
    exact Nat.find_min hnil (by change e < t; omega)

/-- Theorem 1.3 for a matrix whose nonzero entries increase some height. -/
theorem exact_general (T : Matrix Q Q F2) (ht : Q → ℕ) (hup : Up T ht) (hT : T ≠ 0) :
    ∃ r : ℕ, IsLeast {m : ℕ | (∃ s : ℕ, m = 2 ^ s) ∧ T ^ m = 0} r ∧
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (2 : ℝ) ^ ((1 / r - ε) * (Fintype.card Q : ℝ) ^ n) ≤
          Set.ncard {x | (dmat T n).mulVec x = 0} ∧
        (Set.ncard {x | (dmat T n).mulVec x = 0} : ℝ) ≤
          2 ^ ((1 / r + ε) * (Fintype.card Q : ℝ) ^ n)) ∧
      (Fintype.card Q = 2 * (T ^ (r / 2)).rank → ∀ n ≥ 1,
        r ∣ Fintype.card Q ^ n ∧
          Set.ncard {x | (dmat T n).mulVec x = 0} = 2 ^ (Fintype.card Q ^ n / r)) := by
  obtain ⟨s, hs, hne⟩ := exists_least_power T ht hup hT
  have hhalf : 2 ^ (s+1) / 2 = 2 ^ s := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  refine ⟨2 ^ (s+1), hs, ?_, ?_⟩
  · intro ε hε
    let q := Fintype.card Q
    let h := (T ^ (2 ^ s)).rank
    have hh : 0 < h := by
      apply Nat.pos_of_ne_zero
      intro h0
      refine hne s le_rfl (Matrix.mulVecLin_injective ?_)
      rw [Matrix.mulVecLin_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero (R := F2),
        Matrix.finrank_range_mulVecLin]
      exact h0
    have hq : 2 * h ≤ q :=
      (rank_dmat (n := 0) (T ^ (2 ^ s)) (by rw [← pow_two, ← pow_mul, ← pow_succ, hs.1.2])).2
    have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((q - 2 * h : ℕ) : ℝ) / q)
      (by positivity) ((div_lt_one hq0).mpr (by exact_mod_cast (by omega : q - 2 * h < q)))
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := kernel_bounds (n := n) T s hs.1.2
    have h3 := hn₀ n hn
    rw [div_pow, div_lt_iff₀ (by positivity)] at h3
    rw [ncard_ker]
    let κ := finrank F2 (LinearMap.ker (dmat T n).mulVecLin)
    change ((2:ℝ) ^ _ ≤ ((2 ^ κ : ℕ) : ℝ)) ∧ (((2 ^ κ : ℕ) : ℝ) ≤ (2:ℝ) ^ _)
    change q ^ n ≤ 2 ^ (s+1) * κ at h1
    change 2 ^ (s+1) * κ ≤ q ^ n + 2 ^ (s+1) * (q - 2 * h) ^ n at h2
    have h1' : (q:ℝ) ^ n ≤ 2 ^ (s+1) * κ := by exact_mod_cast h1
    have h2' : (2:ℝ) ^ (s+1) * κ ≤ (q:ℝ) ^ n + 2 ^ (s+1) * ((q - 2 * h : ℕ) : ℝ) ^ n := by
      exact_mod_cast h2
    have hr : (0:ℝ) < 2 ^ (s+1) := by positivity
    rw [show ((2 ^ κ : ℕ) : ℝ) = (2:ℝ) ^ (κ : ℝ) by rw [Real.rpow_natCast]; push_cast; rfl]
    have hN : (0:ℝ) < (q:ℝ) ^ n := by positivity
    have e1 : (1 / ((2 ^ (s+1) : ℕ) : ℝ)) * (q:ℝ) ^ n ≤ κ := by
      push_cast
      rw [one_div, inv_mul_le_iff₀ hr]
      exact h1'
    have e2 : (κ:ℝ) ≤ (1 / ((2 ^ (s+1) : ℕ) : ℝ)) * (q:ℝ) ^ n + ((q - 2 * h : ℕ) : ℝ) ^ n := by
      push_cast
      rw [one_div, ← sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr, mul_sub, mul_inv_cancel_left₀ hr.ne']
      linarith
    constructor <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    · change (_ - ε) * (q:ℝ) ^ n ≤ κ
      nlinarith only [e1, mul_pos hε hN]
    · change (κ:ℝ) ≤ (_ + ε) * (q:ℝ) ^ n
      nlinarith only [e2, h3]
  · intro hq n hn
    rw [hhalf] at hq
    obtain ⟨h1, h2⟩ := kernel_bounds (n := n) T s hs.1.2
    rw [← hq, Nat.sub_self, zero_pow (by omega), mul_zero, add_zero] at h2
    have h3 := le_antisymm h1 h2
    refine ⟨⟨_, h3⟩, ?_⟩
    rw [ncard_ker, h3, Nat.mul_div_cancel_left _ (by positivity)]

end OddPowers
