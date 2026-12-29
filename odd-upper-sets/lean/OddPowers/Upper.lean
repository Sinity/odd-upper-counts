import OddPowers.Cubes
import OddPowers.CubeCount
import OddPowers.Density
import OddPowers.Posets

/-!
# The upper bound

Section 4 of the paper.
-/

namespace OddPowers

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
variable {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q}

/-- A diagonal block counts affine solutions on a Boolean lattice. -/
lemma blockCount_cube (H : Heights T ht a b) (γ : Site Q n) (hγ : ∀ k, γ k ≠ b)
    (c : {i : Site Q n // frame a b i = γ} → F2) :
    blockCount (block (dmat T n) (frame a b) γ) c =
      (univ.filter fun x : Parity.Word (dim a γ) => ∀ s, x s = 0 ∨
        Parity.D (dim a γ) x s + c ((cubeEquiv H γ hγ).symm s) = 0).card := by
  let E := cubeEquiv H γ hγ
  apply card_equiv (E.arrowCongr (Equiv.refl F2))
  intro x
  simp only [mem_filter, mem_univ, true_and]
  rw [E.forall_congr_left]
  refine forall_congr' fun s => ?_
  have h1 : (E.arrowCongr (Equiv.refl F2)) x s = x (E.symm s) := rfl
  have h2 : (block (dmat T n) (frame a b) γ).mulVec x (E.symm s) =
      Parity.D (dim a γ) ((E.arrowCongr (Equiv.refl F2)) x) s := by
    rw [Parity.D_apply, sum_filter]
    refine Fintype.sum_equiv E _ _ fun j => ?_
    change dmat T n (E.symm s).1 j.1 * x j = _
    rw [block_apply H γ hγ]
    change (if E (E.symm s) ⊂ E j then (1:F2) else 0) * x j = if s ⊂ E j then x (E.symm (E j)) else 0
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul]
  rw [h1, h2]

/-- The upper bound in Theorem 1.1 for a matrix with heights. -/
theorem upper_general (H : Heights T ht a b) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Set.ncard {x : Site Q n → F2 | ∀ i, x i * (dmat T n).mulVec x i = 0} : ℝ) ≤
        (3/2 + ε) ^ (Fintype.card Q ^ n) := by
  classical
  have : Nonempty Q := ⟨a⟩
  let L := Real.log (3/2 + ε)
  have hL : Real.log (3/2) < L := Real.log_lt_log (by norm_num) (by linarith)
  let β := (Real.log (3/2) + L) / 2
  have hβ : Real.log (3/2) < β := by change _ < (_ + _) / 2; linarith
  have hβL : β < L := by change (_ + _) / 2 < _; linarith
  have hβ0 : 0 < β := lt_trans (Real.log_pos (by norm_num)) hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d₀, hd₀⟩ := cube_upper β hβ
  obtain ⟨n₀, hn₀⟩ := few_letters a d₀ ((L - β) / Real.log 2) (div_pos (by linarith) hlog2)
  refine ⟨n₀, fun n hn => ?_⟩
  -- the bound for one cube
  let w : Site Q n → ℝ := fun γ => β + if dim a γ < d₀ then Real.log 2 else 0
  let B : Site Q n → ℕ := fun γ =>
    if dim a γ < d₀ then 2 ^ (2 ^ dim a γ) else ⌊Real.exp (β * 2 ^ dim a γ)⌋₊
  have hγ : ∀ γ ∈ univ.image (frame (n := n) a b), ∀ k, γ k ≠ b := by
    intro γ h k
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact frame_ne H i k
  have hblock : ∀ γ ∈ univ.image (frame (n := n) a b), ∀ c,
      blockCount (block (dmat T n) (frame a b) γ) c ≤ B γ := by
    intro γ h c
    rw [blockCount_cube H γ (hγ γ h)]
    change _ ≤ if dim a γ < d₀ then _ else _
    split_ifs with hd
    · refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_fun, ZMod.card, Parity.site_card]
    · exact Nat.le_floor (hd₀ _ (not_lt.mp hd) _)
  have hB : ∀ γ, (B γ : ℝ) ≤ Real.exp (2 ^ dim a γ * w γ) := by
    intro γ
    change ((if dim a γ < d₀ then _ else _ : ℕ) : ℝ) ≤ Real.exp (_ * (β + if dim a γ < d₀ then _ else _))
    split_ifs with hd
    · rw [mul_add, Real.exp_add]
      push_cast
      have h1 : Real.exp (2 ^ dim a γ * Real.log 2) = 2 ^ (2 ^ dim a γ) := by
        rw [show (2:ℝ) ^ dim a γ = ((2 ^ dim a γ : ℕ) : ℝ) by push_cast; rfl, Real.exp_natCast_mul,
          Real.exp_log (by norm_num)]
      rw [h1]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
    · rw [add_zero, mul_comm]
      exact Nat.floor_le (Real.exp_pos _).le
  have hcount := valid_card (dmat T n) (frame a b) (grade ht) (fun i j => frame_mono H) B hblock
  have hsum := sum_cubes H w
  have hfew : ((univ.filter fun i : Site Q n => dim a (frame a b i) < d₀).card : ℝ) ≤
      (L - β) / Real.log 2 * (Fintype.card Q : ℝ) ^ n := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hn₀ n hn)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp hi).2⟩
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, frame_eq_a.mpr (Or.inl (mem_filter.mp hk).2)⟩
  have htotal : ∑ i : Site Q n, w (frame a b i) ≤ L * (Fintype.card Q : ℝ) ^ n := by
    simp only [w]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ← sum_filter,
      sum_const, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    have := mul_le_mul_of_nonneg_right hfew hlog2.le
    rw [mul_right_comm, div_mul_cancel₀ _ hlog2.ne'] at this
    linarith
  calc _ ≤ ((∏ γ ∈ univ.image (frame (n := n) a b), B γ : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = ∏ γ ∈ univ.image (frame (n := n) a b), (B γ : ℝ) := by push_cast; rfl
    _ ≤ ∏ γ ∈ univ.image (frame (n := n) a b), Real.exp (2 ^ dim a γ * w γ) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun γ _ => hB γ
    _ = Real.exp (∑ i : Site Q n, w (frame a b i)) := by rw [← Real.exp_sum, hsum]
    _ ≤ Real.exp (L * (Fintype.card Q : ℝ) ^ n) := Real.exp_le_exp.mpr htotal
    _ = _ := by
        rw [mul_comm, show (Fintype.card Q : ℝ) ^ n = ((Fintype.card Q ^ n : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_natCast_mul, Real.exp_log (by linarith)]

end OddPowers
