/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

Rooted factorizations of permutations.

Some elements of a finite set are called roots. A permutation is `Rooted` if each of its cycles contains exactly one root. Let `π`
be a permutation of the finite set that maps roots to roots. When is `π` a product of two rooted permutations?

* `factorization_iff`: this depends only on the lengths of the cycles of `π`. The condition is `Fits`: the cycles can be divided
  into groups such that in each group with the cycles of roots of the lengths `a₁, …, a_s`, `s ≥ 1`, and the other cycles of the
  lengths `b₁, …, b_t`, the number `(b₁ - 1) + ⋯ + (b_t - 1) - (a₁ + 1) - ⋯ - (a_s + 1) + 2` is even and not negative.
* `fits_one`: the case that the roots form one cycle.
* `fits_partition`: a case in which the condition is the partition problem for a list of numbers.

`groups` shows that the condition is necessary, by induction on the number of elements that are not roots. The other direction
starts with the empty set and uses a few operations that insert or delete elements, `Good.one` to `Good.split`.

Lean core library only.
-/

namespace Factor

open Classical

variable {V : Type}

/-! ### Permutations -/

/-- A permutation of `V`, given with its inverse. -/
structure Permutation (V : Type) where
  to : V → V
  inv : V → V
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ x, to (inv x) = x

instance : CoeFun (Permutation V) (fun _ => V → V) := ⟨Permutation.to⟩

theorem Permutation.inj (t : Permutation V) {x y : V} (h : t x = t y) : x = y := by
  rw [← t.inv_to x, ← t.inv_to y, h]

/-- The product, with the right factor first. -/
def Permutation.mul (s t : Permutation V) : Permutation V where
  to x := s (t x)
  inv x := t.inv (s.inv x)
  inv_to x := by rw [s.inv_to, t.inv_to]
  to_inv x := by rw [t.to_inv, s.to_inv]

/-- The map that exchanges `a` and `b`. -/
noncomputable def sw (a b x : V) : V := if x = a then b else if x = b then a else x

theorem sw_left (a b : V) : sw a b a = b := by simp [sw]
theorem sw_right (a b : V) : sw a b b = a := by unfold sw; split <;> simp_all
theorem sw_other {a b x : V} (h : x ≠ a) (h' : x ≠ b) : sw a b x = x := by simp [sw, h, h']
theorem sw_sw (a b x : V) : sw a b (sw a b x) = x := by
  by_cases h : x = a
  · subst h; rw [sw_left, sw_right]
  · by_cases h' : x = b
    · subst h'; rw [sw_right, sw_left]
    · rw [sw_other h h', sw_other h h']

noncomputable def swap (a b : V) : Permutation V := ⟨sw a b, sw a b, sw_sw a b, sw_sw a b⟩

theorem mul_apply (s t : Permutation V) (x : V) : (s.mul t) x = s (t x) := rfl
theorem swap_apply (a b x : V) : (swap a b) x = sw a b x := rfl

/-! ### One root in every cycle -/

/-- Following `t` from `x`, one reaches an element of `M`. -/
inductive Down (M : V → Prop) (t : V → V) : V → Prop
  | mark {x : V} (h : M x) : Down M t x
  | step {x : V} (h : Down M t (t x)) : Down M t x

/-- The elements with `M` or `U` are in use, and `t` fixes all others. The elements with `M` are the roots. Every cycle of `t` on
the elements in use contains exactly one root. The map `r` sends an element to the root of its cycle. -/
structure RootedOn (M U : V → Prop) (t : Permutation V) : Prop where
  fix : ∀ x, ¬ M x → ¬ U x → t x = x
  root : ∃ r : V → V, (∀ x, r (t x) = r x) ∧ ∀ m, M m → r m = m
  down : ∀ x, M x ∨ U x → Down M t x

theorem RootedOn.act {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {x : V} (hx : M x ∨ U x) : M (t x) ∨ U (t x) := by
  apply byContradiction
  intro h'
  have h1 : t (t x) = t x := h.fix _ (fun a => h' (.inl a)) (fun a => h' (.inr a))
  have h2 : t x = x := t.inj h1
  rw [h2] at h'
  exact h' hx

theorem down_fixed {M : V → Prop} {t : V → V} {x : V} (h : Down M t x) : t x = x → M x := by
  induction h with
  | mark h => exact fun _ => h
  | step h ih => intro h'; have := ih (congrArg t h'); rwa [h'] at this

theorem RootedOn.move {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {x : V} (hx : U x) (hx' : ¬ M x) : t x ≠ x :=
  fun e => hx' (down_fixed (h.down x (.inr hx)) e)

/-- The new element `x` is inserted after `w`. -/
theorem RootedOn.insert {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {x w : V} (hx : ¬ M x) (hx' : ¬ U x)
    (hw : M w ∨ U w) : RootedOn M (fun y => y = x ∨ U y) (t.mul (swap x w)) := by
  have tx : t x = x := h.fix x hx hx'
  have hwx : w ≠ x := by intro e; subst e; exact hw.elim hx hx'
  have e1 : (t.mul (swap x w)) w = x := by rw [mul_apply, swap_apply, sw_right, tx]
  have e2 : (t.mul (swap x w)) x = t w := by rw [mul_apply, swap_apply, sw_left]
  have e3 : ∀ y, y ≠ x → y ≠ w → (t.mul (swap x w)) y = t y := by
    intro y h1 h2; rw [mul_apply, swap_apply, sw_other h1 h2]
  have nx : ∀ y, y ≠ x → t y ≠ x := by intro y hy e; exact hy (t.inj (e.trans tx.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro y h1 h2
    have hyx : y ≠ x := fun e => h2 (.inl e)
    have hyw : y ≠ w := by intro e; subst e; exact hw.elim h1 (fun a => h2 (.inr a))
    rw [e3 y hyx hyw]; exact h.fix y h1 (fun a => h2 (.inr a))
  · obtain ⟨r, r1, r2⟩ := h.root
    refine ⟨fun y => if y = x then r w else r y, ?_, ?_⟩
    · intro y
      by_cases hy : y = x
      · subst hy; rw [e2]; simp only [nx w hwx, ite_true, r1, ite_false]
      · by_cases hy' : y = w
        · subst hy'; rw [e1]; simp [hwx]
        · rw [e3 y hy hy']; simp [nx y hy, hy, r1]
    · intro m hm
      have : m ≠ x := by intro e; subst e; exact hx hm
      simp [this, r2 m hm]
  · have old : ∀ y, Down M t y → y ≠ x → Down M (t.mul (swap x w)) y := by
      intro y hy
      induction hy with
      | mark h => exact fun _ => .mark h
      | @step y h ih =>
        intro hyx
        have i := ih (nx y hyx)
        by_cases hy' : y = w
        · subst hy'; exact .step (by rw [e1]; exact .step (by rw [e2]; exact i))
        · exact .step (by rw [e3 y hyx hy']; exact i)
    intro y hy
    by_cases hyx : y = x
    · subst hyx; exact .step (by rw [e2]; exact old _ (h.down _ (h.act hw)) (nx w hwx))
    · exact old y (h.down y (hy.elim .inl (fun a => a.elim (fun b => absurd b hyx) .inr))) hyx

/-- The element `u`, which is not a root, is taken out of its cycle. -/
theorem RootedOn.delete {M U : V → Prop} {t : Permutation V} {u : V} (h : RootedOn M (fun y => y = u ∨ U y) t) (hu : ¬ M u)
    (hu' : ¬ U u) : RootedOn M U ((swap u (t u)).mul t) ∧ RootedOn M U (t.mul (swap u (t.inv u))) := by
  have eq : ∀ y, ((swap u (t u)).mul t) y = (t.mul (swap u (t.inv u))) y := by
    intro y
    rw [mul_apply, mul_apply, swap_apply, swap_apply]
    by_cases h1 : y = u
    · subst h1; rw [sw_right, sw_left, t.to_inv]
    · by_cases h2 : y = t.inv u
      · subst h2; rw [sw_right, t.to_inv, sw_left]
      · rw [sw_other h1 h2, sw_other]
        · intro e; exact h2 (by rw [← e, t.inv_to])
        · intro e; exact h1 (t.inj e)
  have e1 : ((swap u (t u)).mul t) u = u := by rw [mul_apply, swap_apply, sw_right]
  have e2 : ∀ y, t y = u → ((swap u (t u)).mul t) y = t u := by intro y hy; rw [mul_apply, swap_apply, hy, sw_left]
  have e3 : ∀ y, y ≠ u → t y ≠ u → ((swap u (t u)).mul t) y = t y := by
    intro y h1 h2; rw [mul_apply, swap_apply, sw_other h2 (fun e => h1 (t.inj e))]
  have main : RootedOn M U ((swap u (t u)).mul t) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y h1 h2
      by_cases hy : y = u
      · subst hy; exact e1
      · have := h.fix y h1 (fun a => a.elim hy h2)
        rw [e3 y hy (by rw [this]; exact hy), this]
    · obtain ⟨r, r1, r2⟩ := h.root
      refine ⟨r, ?_, r2⟩
      intro y
      by_cases hy : y = u
      · subst hy; rw [e1]
      · by_cases hy' : t y = u
        · rw [e2 y hy', r1, ← r1 y, hy']
        · rw [e3 y hy hy', r1]
    · have old : ∀ y, Down M t y → Down M ((swap u (t u)).mul t) (if y = u then t u else y) := by
        intro y hy
        induction hy with
        | @mark y h1 =>
          have : y ≠ u := by intro e; subst e; exact hu h1
          rw [ite_eq_right this]; exact .mark h1
        | @step y h1 ih =>
          by_cases hy : y = u
          · subst hy
            rw [ite_eq_left rfl]
            by_cases h2 : t y = y
            · rw [ite_eq_left h2] at ih; exact ih
            · rw [ite_eq_right h2] at ih; exact ih
          · rw [ite_eq_right hy]
            by_cases h2 : t y = u
            · rw [ite_eq_left h2] at ih; exact .step (by rw [e2 y h2]; exact ih)
            · rw [ite_eq_right h2] at ih; exact .step (by rw [e3 y hy h2]; exact ih)
      intro y hy
      have hyu : y ≠ u := by intro e; subst e; exact hy.elim hu hu'
      have := old y (h.down y (hy.elim .inl (fun a => .inr (.inr a))))
      rwa [ite_eq_right hyu] at this
  refine ⟨main, ?_⟩
  have : ((swap u (t u)).mul t).to = (t.mul (swap u (t.inv u))).to := funext eq
  refine ⟨?_, ?_, ?_⟩
  · rw [← this]; exact main.fix
  · rw [← this]; exact main.root
  · rw [← this]; exact main.down

/-- The root `u` is taken out of its cycle, and the rest of the cycle is inserted after `w`, an element of another cycle. -/
theorem RootedOn.splice {M U : V → Prop} {t : Permutation V} {u w : V} (h : RootedOn (fun y => y = u ∨ M y) U t) (hu : ¬ M u)
    (hu' : ¬ U u) (hw : M w ∨ U w) (hr : M w ∨ M (t w)) : RootedOn M U ((swap u (t w)).mul (t.mul (swap u w))) := by
  obtain ⟨r, r1, r2⟩ := h.root
  have ru : r u = u := r2 u (.inl rfl)
  have rw' : r w ≠ u := by
    intro e
    rcases hr with a | a
    · rw [r2 w (.inr a)] at e; subst e; exact hu a
    · rw [← r1, r2 _ (.inr a)] at e; rw [e] at a; exact hu a
  have wu : w ≠ u := by intro e; subst e; exact rw' ru
  have twu : t w ≠ u := by intro e; rw [← r1, e] at rw'; exact rw' ru
  have e1 : ((swap u (t w)).mul (t.mul (swap u w))) u = u := by
    rw [mul_apply, mul_apply, swap_apply, swap_apply, sw_left, sw_right]
  have e2 : t u = u → ((swap u (t w)).mul (t.mul (swap u w))) w = t w := by
    intro e; rw [mul_apply, mul_apply, swap_apply, swap_apply, sw_right, e, sw_left]
  have e3 : t u ≠ u → ((swap u (t w)).mul (t.mul (swap u w))) w = t u := by
    intro e; rw [mul_apply, mul_apply, swap_apply, swap_apply, sw_right, sw_other e (fun e' => wu (t.inj e').symm)]
  have e4 : ∀ y, y ≠ u → y ≠ w → t y = u → ((swap u (t w)).mul (t.mul (swap u w))) y = t w := by
    intro y h1 h2 e; rw [mul_apply, mul_apply, swap_apply, swap_apply, sw_other h1 h2, e, sw_left]
  have e5 : ∀ y, y ≠ u → y ≠ w → t y ≠ u → ((swap u (t w)).mul (t.mul (swap u w))) y = t y := by
    intro y h1 h2 e
    rw [mul_apply, mul_apply, swap_apply, swap_apply, sw_other h1 h2, sw_other e (fun e' => h2 (t.inj e'))]
  have ne : ∀ {y}, M y ∨ U y → y ≠ u := by intro y hy e; subst e; exact hy.elim hu hu'
  refine ⟨?_, ?_, ?_⟩
  · intro y h1 h2
    by_cases hy : y = u
    · subst hy; exact e1
    · have : t y = y := h.fix y (fun a => a.elim hy h1) h2
      rw [e5 y hy (by intro e; subst e; exact hw.elim h1 h2) (by rw [this]; exact hy), this]
  · refine ⟨fun y => if y = u then u else if r y = u then r w else r y, ?_, ?_⟩
    · intro y
      by_cases hy : y = u
      · subst hy; rw [e1]
      · by_cases hyw : y = w
        · subst hyw
          by_cases htu : t u = u
          · rw [e2 htu]; simp only [twu, hy, r1, rw', ite_false]
          · rw [e3 htu]; simp only [htu, hy, r1, rw', ru, ite_true, ite_false]
        · by_cases hty : t y = u
          · have : r y = u := by rw [← r1, hty, ru]
            rw [e4 y hy hyw hty]; simp only [twu, hy, r1, rw', this, ite_true, ite_false]
          · rw [e5 y hy hyw hty]; simp only [hty, hy, r1, ite_false]
    · intro m hm
      have h1 : m ≠ u := ne (.inl hm)
      simp only [h1, r2 m (.inr hm), ite_false]
  · -- elements of the cycle of `u`
    have B : Down M ((swap u (t w)).mul (t.mul (swap u w))) (t w) → ∀ y, Down (fun y => y = u ∨ M y) t y → r y = u → y ≠ u →
        Down M ((swap u (t w)).mul (t.mul (swap u w))) y := by
      intro base y hy
      induction hy with
      | @mark y h1 =>
        intro h2 h3
        rw [r2 y h1] at h2; exact absurd h2 h3
      | @step y h1 ih =>
        intro h2 h3
        have hyw : y ≠ w := by intro e; subst e; exact rw' h2
        by_cases hty : t y = u
        · exact .step (by rw [e4 y h3 hyw hty]; exact base)
        · exact .step (by rw [e5 y h3 hyw hty]; exact ih (by rw [r1]; exact h2) hty)
    -- elements of the other cycles
    have A : ∀ y, Down (fun y => y = u ∨ M y) t y → r y ≠ u → Down M ((swap u (t w)).mul (t.mul (swap u w))) y := by
      intro y hy
      induction hy with
      | @mark y h1 =>
        intro h2
        exact .mark (h1.elim (fun e => absurd (by rw [e]; exact ru) h2) id)
      | @step y h1 ih =>
        intro h2
        have hy : y ≠ u := by intro e; subst e; exact h2 ru
        have i := ih (by rw [r1]; exact h2)
        by_cases hyw : y = w
        · subst hyw
          by_cases htu : t u = u
          · exact .step (by rw [e2 htu]; exact i)
          · refine .step ?_
            rw [e3 htu]
            exact B i (t u) (h.down _ (h.act (.inl (.inl rfl)))) (by rw [r1]; exact ru) htu
        · by_cases hty : t y = u
          · exact absurd (by rw [← r1, hty]; exact ru) h2
          · exact .step (by rw [e5 y hy hyw hty]; exact i)
    intro y hy
    have hyu := ne hy
    have dy := h.down y (hy.elim (fun a => .inl (.inr a)) .inr)
    by_cases hry : r y = u
    · have dw := h.down (t w) (h.act (hw.elim (fun a => .inl (.inr a)) .inr))
      exact B (A _ dw (by rw [r1]; exact rw')) y dy hry hyu
    · exact A y dy hry

/-- A new cycle with a root `u` and another element `x`. -/
theorem RootedOn.pair {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {u x : V} (hu : ¬ M u) (hu' : ¬ U u) (hx : ¬ M x)
    (hx' : ¬ U x) (hux : u ≠ x) : RootedOn (fun y => y = u ∨ M y) (fun y => y = x ∨ U y) (t.mul (swap u x)) := by
  have tu : t u = u := h.fix u hu hu'
  have tx : t x = x := h.fix x hx hx'
  have e1 : (t.mul (swap u x)) u = x := by rw [mul_apply, swap_apply, sw_left, tx]
  have e2 : (t.mul (swap u x)) x = u := by rw [mul_apply, swap_apply, sw_right, tu]
  have e3 : ∀ y, y ≠ u → y ≠ x → (t.mul (swap u x)) y = t y := by
    intro y h1 h2; rw [mul_apply, swap_apply, sw_other h1 h2]
  have nu : ∀ y, y ≠ u → t y ≠ u := by intro y hy e; exact hy (t.inj (e.trans tu.symm))
  have nx : ∀ y, y ≠ x → t y ≠ x := by intro y hy e; exact hy (t.inj (e.trans tx.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro y h1 h2
    rw [e3 y (fun e => h1 (.inl e)) (fun e => h2 (.inl e))]
    exact h.fix y (fun a => h1 (.inr a)) (fun a => h2 (.inr a))
  · obtain ⟨r, r1, r2⟩ := h.root
    refine ⟨fun y => if y = u ∨ y = x then u else r y, ?_, ?_⟩
    · intro y
      by_cases h1 : y = u
      · subst h1; rw [e1]; simp
      · by_cases h2 : y = x
        · subst h2; rw [e2]; simp
        · rw [e3 y h1 h2]; simp only [nu y h1, nx y h2, h1, h2, or_self, ite_false, r1]
    · intro m hm
      by_cases h1 : m = u
      · simp [h1]
      · have hm' : M m := hm.elim (fun a => absurd a h1) id
        have : m ≠ x := by intro e; subst e; exact hx hm'
        simp only [h1, this, or_self, ite_false, r2 m hm']
  · have old : ∀ y, Down M t y → Down (fun y => y = u ∨ M y) (t.mul (swap u x)) y := by
      intro y hy
      induction hy with
      | mark h => exact .mark (.inr h)
      | @step y h ih =>
        by_cases h1 : y = u
        · exact .mark (.inl h1)
        · by_cases h2 : y = x
          · subst h2; exact .step (by rw [e2]; exact .mark (.inl rfl))
          · exact .step (by rw [e3 y h1 h2]; exact ih)
    intro y hy
    by_cases h1 : y = u
    · exact .mark (.inl h1)
    · by_cases h2 : y = x
      · subst h2; exact .step (by rw [e2]; exact .mark (.inl rfl))
      · exact old y (h.down y (hy.elim (fun a => a.elim (fun b => absurd b h1) .inl) (fun a => a.elim (fun b => absurd b h2) .inr)))

/-- The element `v` comes into a new cycle with the new root `u`, and the new element `x` takes the place of `v`. -/
theorem RootedOn.replace {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {u x v q : V} (hu : ¬ M u) (hu' : ¬ U u) (hx : ¬ M x)
    (hx' : ¬ U x) (hux : u ≠ x) (hv : U v) (hv' : ¬ M v) (hq : t q = v) :
    ∃ t' : Permutation V, t' q = x ∧ t' u = v ∧ t' v = u ∧ t' x = t v ∧ (∀ y, y ≠ q → y ≠ u → y ≠ v → y ≠ x → t' y = t y) ∧
      RootedOn (fun y => y = u ∨ M y) (fun y => y = x ∨ U y) t' := by
  have tu : t u = u := h.fix u hu hu'
  have tx : t x = x := h.fix x hx hx'
  have nu : ∀ y, y ≠ u → t y ≠ u := by intro y hy e; exact hy (t.inj (e.trans tu.symm))
  have nx : ∀ y, y ≠ x → t y ≠ x := by intro y hy e; exact hy (t.inj (e.trans tx.symm))
  have vu : v ≠ u := by intro e; subst e; exact hu' hv
  have vx : v ≠ x := by intro e; subst e; exact hx' hv
  have qu : q ≠ u := by intro e; subst e; exact vu (hq.symm.trans tu)
  have qx : q ≠ x := by intro e; subst e; exact vx (hq.symm.trans tx)
  have tv : t v ≠ v := h.move hv hv'
  have qv : q ≠ v := by intro e; subst e; exact tv hq
  refine ⟨t.mul ((swap u x).mul ((swap q u).mul (swap v x))), ?_⟩
  have e1 : (t.mul ((swap u x).mul ((swap q u).mul (swap v x)))) q = x := by
    simp only [mul_apply, swap_apply]; rw [sw_other qv qx, sw_left, sw_left, tx]
  have e2 : (t.mul ((swap u x).mul ((swap q u).mul (swap v x)))) u = v := by
    simp only [mul_apply, swap_apply]; rw [sw_other vu.symm hux, sw_right, sw_other qu qx, hq]
  have e3 : (t.mul ((swap u x).mul ((swap q u).mul (swap v x)))) v = u := by
    simp only [mul_apply, swap_apply]; rw [sw_left, sw_other qx.symm hux.symm, sw_right, tu]
  have e4 : (t.mul ((swap u x).mul ((swap q u).mul (swap v x)))) x = t v := by
    simp only [mul_apply, swap_apply]; rw [sw_right, sw_other qv.symm vu, sw_other vu vx]
  have e5 : ∀ y, y ≠ q → y ≠ u → y ≠ v → y ≠ x → (t.mul ((swap u x).mul ((swap q u).mul (swap v x)))) y = t y := by
    intro y h1 h2 h3 h4
    simp only [mul_apply, swap_apply]; rw [sw_other h3 h4, sw_other h1 h2, sw_other h2 h4]
  refine ⟨e1, e2, e3, e4, e5, ?_⟩
  generalize t.mul ((swap u x).mul ((swap q u).mul (swap v x))) = t' at e1 e2 e3 e4 e5
  have ny : ∀ y, y ≠ q → t y ≠ v := by intro y hy e; exact hy (t.inj (e.trans hq.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro y h1 h2
    have a1 : ¬ M y := fun a => h1 (.inr a)
    have a2 : ¬ U y := fun a => h2 (.inr a)
    have a3 : y ≠ v := by intro e; subst e; exact a2 hv
    have ty := h.fix y a1 a2
    rw [e5 y (by intro e; subst e; exact a3 (ty.symm.trans hq)) (fun e => h1 (.inl e)) a3 (fun e => h2 (.inl e))]
    exact ty
  · obtain ⟨r, r1, r2⟩ := h.root
    refine ⟨fun y => if y = u ∨ y = v then u else if y = x then r v else r y, ?_, ?_⟩
    · intro y
      by_cases h1 : y = q
      · subst h1; rw [e1]; simp only [hux.symm, vx.symm, qu, qv, qx, or_self, ite_false, ite_true]; rw [← hq, r1]
      · by_cases h2 : y = u
        · subst h2; rw [e2]; simp
        · by_cases h3 : y = v
          · subst h3; rw [e3]; simp
          · by_cases h4 : y = x
            · subst h4; rw [e4]; simp only [nu v vu, tv, nx v vx, h2, h3, or_self, ite_false, ite_true, r1]
            · rw [e5 y h1 h2 h3 h4]; simp only [nu y h2, ny y h1, nx y h4, h2, h3, h4, or_self, ite_false, r1]
    · intro m hm
      by_cases h1 : m = u
      · simp [h1]
      · have hm' : M m := hm.elim (fun a => absurd a h1) id
        have h2 : m ≠ v := by intro e; subst e; exact hv' hm'
        have h3 : m ≠ x := by intro e; subst e; exact hx hm'
        simp only [h1, h2, h3, or_self, ite_false, r2 m hm']
  · have dv : Down (fun y => y = u ∨ M y) t' v := .step (by rw [e3]; exact .mark (.inl rfl))
    have old : ∀ y, Down M t y → Down (fun y => y = u ∨ M y) t' y ∧ (y = v → Down (fun y => y = u ∨ M y) t' (t v)) := by
      intro y hy
      induction hy with
      | @mark y h1 => exact ⟨.mark (.inr h1), fun e => absurd (e ▸ h1) hv'⟩
      | @step y h1 ih =>
        refine ⟨?_, fun e => by subst e; exact ih.1⟩
        by_cases h2 : y = q
        · subst h2; exact .step (by rw [e1]; exact .step (by rw [e4]; exact ih.2 hq))
        · by_cases h3 : y = u
          · exact .mark (.inl h3)
          · by_cases h4 : y = v
            · subst h4; exact dv
            · by_cases h5 : y = x
              · subst h5; rw [tx] at ih; exact ih.1
              · exact .step (by rw [e5 y h2 h3 h4 h5]; exact ih.1)
    intro y hy
    by_cases h1 : y = u
    · exact .mark (.inl h1)
    · by_cases h2 : y = x
      · subst h2; exact .step (by rw [e4]; exact (old v (h.down v (.inr hv))).2 rfl)
      · exact (old y (h.down y (hy.elim (fun a => a.elim (fun b => absurd b h1) .inl)
          (fun a => a.elim (fun b => absurd b h2) .inr)))).1

/-! ### Cycles as lists -/

/-- `f` maps `x` to the first element of `l`, each element of `l` to the next one, and the last one to `y`. -/
def Path (f : V → V) : V → List V → V → Prop
  | x, [], y => f x = y
  | x, z :: l, y => f x = z ∧ Path f z l y

/-- The list `l` is a cycle of `f`: each element is mapped to the next one, and the last one to the first one. -/
def Cycle (f : V → V) : List V → Prop
  | [] => False
  | x :: l => Path f x l x

theorem path_append {f : V → V} (q : V) (B : List V) (y : V) : ∀ (A : List V) (x : V),
    Path f x (A ++ q :: B) y ↔ Path f x A q ∧ Path f q B y
  | [], x => Iff.rfl
  | a :: A, x => by
    show (f x = a ∧ Path f a (A ++ q :: B) y) ↔ (f x = a ∧ Path f a A q) ∧ Path f q B y
    rw [path_append q B y A a, and_assoc]

theorem path_congr {f g : V → V} {y : V} : ∀ {l : List V} {x x' : V}, g x' = f x → (∀ z ∈ l, g z = f z) → Path f x l y →
    Path g x' l y
  | [], _, _, h, _, p => h.trans p
  | z :: _, _, _, h, h', p => ⟨h.trans p.1, path_congr (h' z (.head _)) (fun w hw => h' w (.tail _ hw)) p.2⟩

theorem path_mem {f : V → V} {y : V} : ∀ {l : List V} {x : V}, Path f x l y → ∀ z, z = x ∨ z ∈ l → f z ∈ l ∨ f z = y
  | [], x, p, z, h => .inr (by rcases h with h | h; · rw [h]; exact p
                               · cases h)
  | a :: l, x, p, z, h => by
    rcases h with h | h
    · rw [h, p.1]; exact .inl (.head _)
    · exact (path_mem p.2 z (by simpa using h)).elim (fun a => .inl (.tail _ a)) .inr

/-- The last arrow goes to `p` instead of `u`. -/
theorem path_end {f g : V → V} {u p : V} : ∀ {l : List V} {x : V}, Path f x l u → u ∉ l →
    (∀ z, z = x ∨ z ∈ l → (f z = u → g z = p) ∧ (f z ≠ u → g z = f z)) → Path g x l p
  | [], x, h, _, h' => (h' x (.inl rfl)).1 h
  | a :: l, x, h, hu, h' => by
    refine ⟨((h' x (.inl rfl)).2 ?_).trans h.1, path_end h.2 (fun m => hu (.tail _ m)) (fun z hz => h' z (.inr ?_))⟩
    · rw [h.1]; intro e; subst e; exact hu (.head _)
    · simpa using hz

theorem path_const {f g : V → V} (hg : ∀ x, g (f x) = g x) {y : V} : ∀ {l : List V} {x : V}, Path f x l y → ∀ z ∈ l, g z = g x
  | [], _, _, _, h => by cases h
  | a :: l, x, p, z, h => by
    have ha : g a = g x := by rw [← p.1, hg]
    rcases List.mem_cons.mp h with h | h
    · rw [h, ha]
    · rw [path_const hg p.2 z h, ha]

theorem cycle_const {f g : V → V} (hg : ∀ x, g (f x) = g x) {l : List V} (h : Cycle f l) {x y : V} (hx : x ∈ l) (hy : y ∈ l) :
    g x = g y := by
  cases l with
  | nil => cases hx
  | cons a l =>
    have : ∀ z ∈ a :: l, g z = g a := by
      intro z hz
      rcases List.mem_cons.mp hz with h' | h'
      · rw [h']
      · exact path_const hg h z h'
    rw [this x hx, this y hy]

theorem cycle_mem {f : V → V} {l : List V} (h : Cycle f l) {x : V} (hx : x ∈ l) : f x ∈ l := by
  cases l with
  | nil => cases hx
  | cons a l =>
    rcases path_mem h x (List.mem_cons.mp hx) with h' | h'
    · exact .tail _ h'
    · rw [h']; exact .head _

theorem cycle_congr {f g : V → V} {l : List V} (h : Cycle f l) (h' : ∀ z ∈ l, g z = f z) : Cycle g l := by
  cases l with
  | nil => exact h
  | cons a l => exact path_congr (h' a (.head _)) (fun z hz => h' z (.tail _ hz)) h

theorem cycle_rotate {f : V → V} {q : V} {A B : List V} (h : Cycle f (A ++ q :: B)) : Cycle f (q :: (B ++ A)) := by
  cases A with
  | nil => rw [List.append_nil]; exact h
  | cons a A => exact (path_append a A q B q).mpr ((path_append q B a A a).mp h).symm

/-! ### Taking out one element -/

/-- The effect of taking out `u`, where `f q = p`: now `q` is mapped to the old image of `u`, and the old preimage of `u` to `p`. -/
structure Cut (f g : V → V) (u p q : V) : Prop where
  pu : p ≠ u
  qu : q ≠ u
  im : f q = p
  at_q : f u ≠ u → g q = f u
  at_q' : f u = u → g q = p
  pre : ∀ z, z ≠ u → z ≠ q → f z = u → g z = p
  other : ∀ z, z ≠ u → z ≠ q → f z ≠ u → g z = f z

theorem Cut.cycle {f g : V → V} {u p q : V} (c : Cut f g u p q) {l : List V} (h : Cycle f l) (hu : u ∉ l) (hq : q ∉ l) :
    Cycle g l :=
  cycle_congr h (fun z hz => c.other z (fun e => hu (e ▸ hz)) (fun e => hq (e ▸ hz)) (fun e => hu (e ▸ cycle_mem h hz)))

/-- If `u` and `q` belong to the same cycle, then this cycle is divided. -/
theorem Cut.split {f g : V → V} {u p q : V} (c : Cut f g u p q) {A B : List V} (h : Cycle f (u :: (A ++ q :: B)))
    (hn : (u :: (A ++ q :: B)).Nodup) : ∃ B', B = p :: B' ∧ Cycle g (A ++ [q]) ∧ Cycle g B := by
  obtain ⟨h1, h2⟩ := (path_append q B u A u).mp h
  have nu : ∀ z ∈ A ++ q :: B, z ≠ u := by intro z hz e; subst e; exact (List.nodup_cons.mp hn).1 hz
  obtain ⟨_, nB, nAB⟩ := List.nodup_append.mp (List.nodup_cons.mp hn).2
  cases B with
  | nil => exact absurd (c.im.symm.trans h2) c.pu
  | cons b B =>
    have hb : b = p := h2.1.symm.trans c.im
    subst hb
    refine ⟨B, rfl, ?_, ?_⟩
    · cases A with
      | nil => exact (c.at_q (by rw [show f u = q from h1]; exact c.qu)).trans h1
      | cons a A =>
        refine (path_append q [] a A a).mpr ⟨path_congr ?_ ?_ h1.2, ?_⟩
        · have ha : a ∈ (a :: A) := .head _
          refine c.other a (nu a (List.mem_append_left _ ha)) (nAB a ha q (.head _)) ?_
          rcases path_mem h1.2 a (.inl rfl) with h' | h'
          · exact nu _ (List.mem_append_left _ (.tail _ h'))
          · rw [h']; exact c.qu
        · intro z hz
          have ha : z ∈ (a :: A) := .tail _ hz
          refine c.other z (nu z (List.mem_append_left _ ha)) (nAB z ha q (.head _)) ?_
          rcases path_mem h1.2 z (.inr hz) with h' | h'
          · exact nu _ (List.mem_append_left _ (.tail _ h'))
          · rw [h']; exact c.qu
        · exact (c.at_q (by rw [h1.1]; exact nu a (.head _))).trans h1.1
    · refine path_end h2.2 (fun m => nu u (List.mem_append_right _ (.tail _ (.tail _ m))) rfl) ?_
      intro z hz
      have hz' : z ∈ b :: B := List.mem_cons.mpr hz
      have hzu : z ≠ u := nu z (List.mem_append_right _ (.tail _ hz'))
      have hzq : z ≠ q := by intro e; subst e; exact (List.nodup_cons.mp nB).1 hz'
      exact ⟨c.pre z hzu hzq, c.other z hzu hzq⟩

/-- If `u` and `q` belong to different cycles, then these cycles are joined. -/
theorem Cut.join {f g : V → V} {u p q : V} (c : Cut f g u p q) {A B : List V} (hA : A ≠ []) (h : Cycle f (u :: A))
    (h' : Cycle f (q :: B)) (hn : (u :: A).Nodup) (hq : q ∉ A) (hu : u ∉ B) (hn' : (q :: B).Nodup) :
    Cycle g (q :: (A ++ B)) ∧ p ∈ q :: (A ++ B) := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a A =>
    have uA := (List.nodup_cons.mp hn).1
    have gq : g q = a := (c.at_q (by rw [h.1]; intro e; subst e; exact uA (.head _))).trans h.1
    have e1 : Path g q (a :: A) p := by
      refine ⟨gq, path_end h.2 (fun m => uA (.tail _ m)) ?_⟩
      intro z hz
      have hz' : z ∈ a :: A := List.mem_cons.mpr hz
      have hzu : z ≠ u := fun e => uA (e ▸ hz')
      have hzq : z ≠ q := fun e => hq (e ▸ hz')
      exact ⟨c.pre z hzu hzq, c.other z hzu hzq⟩
    cases B with
    | nil =>
      have : q = p := h'.symm.trans c.im
      subst this
      rw [List.append_nil]; exact ⟨e1, .head _⟩
    | cons b B =>
      have hb : b = p := h'.1.symm.trans c.im
      subst hb
      refine ⟨(path_append b B q (a :: A) q).mpr ⟨e1, ?_⟩, .tail _ (List.mem_append_right _ (.head _))⟩
      have key : ∀ z ∈ b :: B, g z = f z := by
        intro z hz
        refine c.other z (fun e => hu (e ▸ hz)) (fun e => (List.nodup_cons.mp hn').1 (e ▸ hz)) ?_
        rcases path_mem h'.2 z (List.mem_cons.mp hz) with h'' | h''
        · intro e; rw [e] at h''; exact hu (.tail _ h'')
        · rw [h'']; exact c.qu
      exact path_congr (key b (.head _)) (fun z hz => key z (.tail _ hz)) h'.2

/-! ### Counting -/

/-- The number of entries of a list with the property `p`. -/
noncomputable def num {A : Type} (p : A → Prop) : List A → Nat
  | [] => 0
  | x :: l => (if p x then 1 else 0) + num p l

theorem num_append {A : Type} (p : A → Prop) (l' : List A) : ∀ l : List A, num p (l ++ l') = num p l + num p l'
  | [] => (Nat.zero_add _).symm
  | x :: l => by show _ + num p (l ++ l') = _ + _ + _; rw [num_append p l' l, Nat.add_assoc]

theorem num_perm {A : Type} (p : A → Prop) {l l' : List A} (h : l.Perm l') : num p l = num p l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => show _ + _ = _ + _; rw [ih]
  | swap x y l => show _ + (_ + _) = _ + (_ + _); omega
  | trans _ _ ih ih' => rw [ih, ih']

theorem num_congr {A : Type} {p q : A → Prop} : ∀ {l : List A}, (∀ x ∈ l, p x ↔ q x) → num p l = num q l
  | [], _ => rfl
  | x :: l, h => by
    show _ + _ = _ + _
    rw [num_congr (fun y hy => h y (.tail _ hy))]
    have := h x (.head _)
    by_cases hp : p x
    · rw [ite_eq_left hp, ite_eq_left (this.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun a => hp (this.mpr a))]

theorem num_or {A : Type} {p q r : A → Prop} : ∀ {l : List A}, (∀ x ∈ l, (p x ↔ q x ∨ r x) ∧ ¬ (q x ∧ r x)) →
    num p l = num q l + num r l
  | [], _ => rfl
  | x :: l, h => by
    show _ + _ = (_ + _) + (_ + _)
    rw [num_or (fun y hy => h y (.tail _ hy))]
    obtain ⟨h1, h2⟩ := h x (.head _)
    by_cases hq : q x
    · have hr : ¬ r x := fun a => h2 ⟨hq, a⟩
      rw [ite_eq_left (h1.mpr (.inl hq)), ite_eq_left hq, ite_eq_right hr]; omega
    · by_cases hr : r x
      · rw [ite_eq_left (h1.mpr (.inr hr)), ite_eq_right hq, ite_eq_left hr]; omega
      · rw [ite_eq_right (fun a => (h1.mp a).elim hq hr), ite_eq_right hq, ite_eq_right hr]; omega

theorem num_none {A : Type} {p : A → Prop} : ∀ {l : List A}, (∀ x ∈ l, ¬ p x) → num p l = 0
  | [], _ => rfl
  | x :: l, h => by
    show _ + _ = 0
    rw [ite_eq_right (h x (.head _)), num_none (fun y hy => h y (.tail _ hy))]

theorem num_nodup {A : Type} (c : A) : ∀ {l : List A}, l.Nodup → num (fun x => x = c) l ≤ 1
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    show _ + _ ≤ 1
    by_cases hx : x = c
    · rw [num_none (l := l) (fun y hy e => (List.nodup_cons.mp h).1 (by rw [hx, ← e]; exact hy))]; split <;> omega
    · rw [ite_eq_right hx, Nat.zero_add]; exact num_nodup c (List.nodup_cons.mp h).2

/-- The first element of the list has the label `c`. -/
def Label (f : V → V) (c : V) : List V → Prop
  | [] => False
  | x :: _ => f x = c

theorem label_iff {f g : V → V} (hg : ∀ x, g (f x) = g x) {l : List V} (h : Cycle f l) {x : V} (hx : x ∈ l) (c : V) :
    Label g c l ↔ g x = c := by
  cases l with
  | nil => cases hx
  | cons a l => show g a = c ↔ _; rw [cycle_const hg h (.head _) hx]


/-! ### The cycles in one group -/

/-- The product, with the right factor first. -/
def prod (t₁ t₂ : Permutation V) (x : V) : V := t₁ (t₂ x)

theorem RootedOn.congr {M U M' U' : V → Prop} {t : Permutation V} (h : RootedOn M U t) (hM : ∀ x, M x ↔ M' x) (hU : ∀ x, U x ↔ U' x) :
    RootedOn M' U' t := by
  have e1 : M = M' := funext fun x => propext (hM x)
  have e2 : U = U' := funext fun x => propext (hU x)
  subst e1; subst e2; exact h

/-- The cycle with `u` can be written as the first cycle, beginning with `u`. -/
theorem bring {f : V → V} {C : List (List V)} {S : List V} (hP : C.flatten.Perm S) (hc : ∀ l ∈ C, Cycle f l) {u : V}
    (hu : u ∈ S) : ∃ A R, ((u :: A) :: R).flatten.Perm S ∧ (∀ l ∈ (u :: A) :: R, Cycle f l) ∧
      ∀ (g : V → V) (c : V), (∀ x ∈ A, g x = g u) → num (Label g c) C = num (Label g c) ((u :: A) :: R) := by
  obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp (hP.mem_iff.mpr hu)
  obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem hl
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hul
  have hl' := hc _ hl
  have hr := cycle_rotate hl'
  refine ⟨Y ++ X, C₁ ++ C₂, ?_, ?_, ?_⟩
  · refine List.Perm.trans ?_ hP
    have h1 : ((X ++ u :: Y) :: (C₁ ++ C₂)).flatten.Perm (C₁ ++ (X ++ u :: Y) :: C₂).flatten :=
      (List.perm_middle.symm).flatten
    refine List.Perm.trans ?_ h1
    rw [List.flatten_cons, List.flatten_cons]
    exact List.Perm.append_right _ ((List.perm_append_comm.cons u).trans List.perm_middle.symm)
  · intro l' h
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hr
    · rcases List.mem_append.mp h with h | h
      · exact hc _ (List.mem_append_left _ h)
      · exact hc _ (List.mem_append_right _ (.tail _ h))
  · intro g c hg
    rw [num_append]
    show _ + (_ + _) = _ + num _ (C₁ ++ C₂)
    rw [num_append]
    have e : Label g c (X ++ u :: Y) ↔ Label g c (u :: (Y ++ X)) := by
      cases X with
      | nil => rw [List.append_nil]; exact Iff.rfl
      | cons x X =>
        show g x = c ↔ g u = c
        rw [hg x (List.mem_append_right _ (.head _))]
    have : (if Label g c (X ++ u :: Y) then 1 else 0) = (if Label g c (u :: (Y ++ X)) then 1 else 0) := by
      by_cases h : Label g c (X ++ u :: Y)
      · rw [ite_eq_left h, ite_eq_left (e.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun a => h (e.mpr a))]
    rw [this]; omega

/-- Counting after the label `b` is replaced by `a`. -/
theorem merge_count {A : Type} {P Q : V → A → Prop} {X : List A} {a b : V} (hP : ∀ x ∈ X, ∀ c c', P c x → P c' x → c = c')
    (hQ : ∀ x ∈ X, ∀ c, Q c x ↔ (a = c ∧ P b x) ∨ (c ≠ b ∧ P c x)) (c : V) :
    num (Q c) X = if a = b then num (P c) X else if c = a then num (P a) X + num (P b) X else if c = b then 0 else num (P c) X := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    refine num_congr (fun x hx => (hQ x hx c).trans ⟨?_, ?_⟩)
    · rintro (⟨h, h'⟩ | ⟨_, h'⟩)
      · subst h; exact h'
      · exact h'
    · intro h
      by_cases hc : a = c
      · subst hc; exact .inl ⟨rfl, h⟩
      · exact .inr ⟨Ne.symm hc, h⟩
  · rw [ite_eq_right hab]
    by_cases hc : c = a
    · subst hc
      rw [ite_eq_left rfl]
      refine num_or (fun x hx => ⟨(hQ x hx c).trans ⟨?_, ?_⟩, fun h => hab (hP x hx _ _ h.1 h.2)⟩)
      · rintro (⟨_, h'⟩ | ⟨_, h'⟩)
        · exact .inr h'
        · exact .inl h'
      · rintro (h | h)
        · exact .inr ⟨hab, h⟩
        · exact .inl ⟨rfl, h⟩
    · rw [ite_eq_right hc]
      by_cases hc' : c = b
      · rw [ite_eq_left hc']
        refine num_none (fun x hx h => ?_)
        rcases (hQ x hx c).mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hc h.symm
        · exact h hc'
      · rw [ite_eq_right hc']
        refine num_congr (fun x hx => (hQ x hx c).trans ⟨?_, fun h => .inr ⟨hc', h⟩⟩)
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h.symm hc
        · exact h

/-- The label `b` is replaced by `a`, and `u` gets the label `a`. -/
noncomputable def relabel (f : V → V) (u a b x : V) : V := if x = u then a else if f x = b then a else f x

theorem relabel_iff {f : V → V} {u a b x : V} (h : x ≠ u) (c : V) :
    relabel f u a b x = c ↔ (a = c ∧ f x = b) ∨ (c ≠ b ∧ f x = c) := by
  unfold relabel
  rw [ite_eq_right h]
  by_cases h' : f x = b
  · rw [ite_eq_left h']
    exact ⟨fun e => .inl ⟨e, h'⟩, fun a => a.elim (fun b => b.1) (fun b => absurd (b.2.symm.trans h') b.1)⟩
  · rw [ite_eq_right h']
    exact ⟨fun e => .inr ⟨fun e' => h' (e.trans e'), e⟩, fun a => a.elim (fun b => absurd b.2 h') (fun b => b.2)⟩

theorem relabel_num (f : V → V) (u a b : V) {X : List V} (hX : u ∉ X) (c : V) :
    num (fun x => relabel f u a b x = c) X = if a = b then num (fun x => f x = c) X else
      if c = a then num (fun x => f x = a) X + num (fun x => f x = b) X else if c = b then 0 else num (fun x => f x = c) X :=
  merge_count (P := fun c x => f x = c) (Q := fun c x => relabel f u a b x = c) (fun _ _ _ _ h h' => h.symm.trans h')
    (fun x hx c => relabel_iff (fun e : x = u => hX (e ▸ hx)) c) c

theorem relabel_num' (f : V → V) (u a b : V) {X : List (List V)} (hX : ∀ l ∈ X, u ∉ l) (c : V) :
    num (Label (relabel f u a b) c) X = if a = b then num (Label f c) X else
      if c = a then num (Label f a) X + num (Label f b) X else if c = b then 0 else num (Label f c) X := by
  refine merge_count (P := fun c l => Label f c l) (Q := fun c l => Label (relabel f u a b) c l) ?_ ?_ c
  · intro l _ c c' h h'
    cases l with
    | nil => cases h
    | cons x l => exact h.symm.trans h'
  · intro l hl c
    cases l with
    | nil => exact ⟨fun a => a.elim, fun a => a.elim (fun b => b.2) (fun b => b.2)⟩
    | cons x l => exact relabel_iff (fun e : x = u => hX _ hl (e ▸ List.mem_cons_self)) c

theorem rooted_none {L : List V} {t : Permutation V} (h : RootedOn (· ∈ L) (· ∈ ([] : List V)) t) (x : V) : t x = x := by
  by_cases hx : x ∈ L
  · obtain ⟨r, r1, r2⟩ := h.root
    rcases h.act (.inl hx) with h' | h'
    · rw [← r2 _ h', r1, r2 _ hx]
    · cases h'
  · exact h.fix x hx List.not_mem_nil

theorem singles {f : V → V} (hf : ∀ x, f x = x) (c : V) : ∀ {C : List (List V)}, (∀ l ∈ C, Cycle f l) → C.flatten.Nodup →
    num (Label (fun x => x) c) C = num (fun x => x = c) C.flatten
  | [], _, _ => rfl
  | l :: C, h, hn => by
    rw [List.flatten_cons] at hn ⊢
    obtain ⟨n1, n2, _⟩ := List.nodup_append.mp hn
    rw [num_append]
    show _ + _ = _
    rw [singles hf c (fun l' h' => h l' (.tail _ h')) n2]
    have hl := h l (.head _)
    cases l with
    | nil => cases hl
    | cons x l =>
      cases l with
      | nil => rfl
      | cons y l =>
        have : x = y := (hf x).symm.trans hl.1
        subst this
        exact absurd (.head _) (List.nodup_cons.mp n1).1

/-- The elements can be divided into groups such that `t₁` and `t₂` map each group to itself. In each group the number of cycles
of the product `t₁ t₂` and the number of roots add up to at most the number of the other elements plus two, and the sum
of the three numbers is even. The groups are given by labels `f x`. -/
theorem groups (L : List V) : ∀ (U : List V) (t₁ t₂ : Permutation V) (C : List (List V)), (L ++ U).Nodup →
    RootedOn (· ∈ L) (· ∈ U) t₁ → RootedOn (· ∈ L) (· ∈ U) t₂ → C.flatten.Perm (L ++ U) → (∀ l ∈ C, Cycle (prod t₁ t₂) l) →
    ∃ f : V → V, (∀ x, f (t₁ x) = f x) ∧ (∀ x, f (t₂ x) = f x) ∧ ∀ c,
      num (Label f c) C + num (fun x => f x = c) L ≤ num (fun x => f x = c) U + 2 ∧
      (num (Label f c) C + num (fun x => f x = c) L + num (fun x => f x = c) U) % 2 = 0
  | [], t₁, t₂, C, hn, h₁, h₂, hP, hc => by
    have e₁ := rooted_none h₁
    have e₂ := rooted_none h₂
    refine ⟨fun x => x, e₁, e₂, fun c => ?_⟩
    rw [singles (fun x => by show t₁ (t₂ x) = x; rw [e₂, e₁]) c hc (hP.nodup_iff.mpr hn), num_perm _ hP, List.append_nil]
    rw [List.append_nil] at hn
    have := num_nodup c hn
    show num (fun x => x = c) L + num (fun x => x = c) L ≤ 0 + 2 ∧
      (num (fun x => x = c) L + num (fun x => x = c) L + 0) % 2 = 0
    omega
  | u :: U, t₁, t₂, C, hn, h₁, h₂, hP, hc => by
    have hn' : (u :: (L ++ U)).Nodup := List.perm_middle.nodup_iff.mp hn
    obtain ⟨huLU, nLU⟩ := List.nodup_cons.mp hn'
    have uL : u ∉ L := fun h => huLU (List.mem_append_left _ h)
    have uU : u ∉ U := fun h => huLU (List.mem_append_right _ h)
    have pu : t₁ u ≠ u := h₁.move (.head _) uL
    have t₂q : t₂ (t₂.inv u) = u := t₂.to_inv u
    have qu : t₂.inv u ≠ u := by intro e; rw [e] at t₂q; exact h₂.move (.head _) uL t₂q
    have m₁ := ((h₁.congr (fun _ => Iff.rfl) (fun x => List.mem_cons)).delete uL uU).1
    have m₂ := ((h₂.congr (fun _ => Iff.rfl) (fun x => List.mem_cons)).delete uL uU).2
    -- the products before and after `u` is taken out
    have s₂u : (t₂.mul (swap u (t₂.inv u))) u = u := by rw [mul_apply, swap_apply, sw_left, t₂q]
    have s₂q : (t₂.mul (swap u (t₂.inv u))) (t₂.inv u) = t₂ u := by rw [mul_apply, swap_apply, sw_right]
    have s₂o : ∀ z, z ≠ u → z ≠ t₂.inv u → (t₂.mul (swap u (t₂.inv u))) z = t₂ z := by
      intro z h h'; rw [mul_apply, swap_apply, sw_other h h']
    have s₁u : ((swap u (t₁ u)).mul t₁) u = u := by rw [mul_apply, swap_apply, sw_right]
    have s₁p : ∀ z, t₁ z = u → ((swap u (t₁ u)).mul t₁) z = t₁ u := by intro z h; rw [mul_apply, swap_apply, h, sw_left]
    have s₁o : ∀ z, z ≠ u → t₁ z ≠ u → ((swap u (t₁ u)).mul t₁) z = t₁ z := by
      intro z h h'; rw [mul_apply, swap_apply, sw_other h' (fun e => h (t₁.inj e))]
    generalize hs₁ : (swap u (t₁ u)).mul t₁ = s₁ at m₁ s₁u s₁p s₁o
    generalize hs₂ : t₂.mul (swap u (t₂.inv u)) = s₂ at m₂ s₂u s₂q s₂o
    generalize hp : t₁ u = p at pu s₁p
    generalize hq : t₂.inv u = q at t₂q qu s₂q s₂o
    have t₂u : t₂ u ≠ u := fun e => qu (t₂.inj (t₂q.trans e.symm))
    have cut : Cut (prod t₁ t₂) (prod s₁ s₂) u p q := by
      refine ⟨pu, qu, ?_, ?_, ?_, ?_, ?_⟩
      · show t₁ (t₂ q) = p; rw [t₂q, hp]
      · intro h; show s₁ (s₂ q) = t₁ (t₂ u); rw [s₂q, s₁o _ t₂u h]
      · intro h; show s₁ (s₂ q) = p; rw [s₂q, s₁p _ h]
      · intro z h1 h2 h; show s₁ (s₂ z) = p; rw [s₂o z h1 h2, s₁p _ h]
      · intro z h1 h2 h
        show s₁ (s₂ z) = t₁ (t₂ z)
        rw [s₂o z h1 h2, s₁o _ (fun e => h2 (t₂.inj (e.trans t₂q.symm))) h]
    -- new labels
    have relab : ∀ f' : V → V, (∀ x, f' (s₁ x) = f' x) → (∀ x, f' (s₂ x) = f' x) →
        (∀ x, relabel f' u (f' p) (f' q) (t₁ x) = relabel f' u (f' p) (f' q) x) ∧
        (∀ x, relabel f' u (f' p) (f' q) (t₂ x) = relabel f' u (f' p) (f' q) x) := by
      intro f' i₁ i₂
      constructor
      · intro x
        by_cases hx : x = u
        · subst hx; simp only [relabel, hp, pu, ite_true, ite_false]; split <;> rfl
        · by_cases hx' : t₁ x = u
          · have : f' p = f' x := by rw [← s₁p x hx', i₁]
            simp only [relabel, hx, hx', ite_true, ite_false, ← this]; split <;> rfl
          · have : f' (t₁ x) = f' x := by rw [← s₁o x hx hx', i₁]
            simp only [relabel, hx, hx', ite_false, this]
      · intro x
        by_cases hx : x = u
        · subst hx
          have : f' (t₂ x) = f' q := by rw [← s₂q, i₂]
          simp only [relabel, t₂u, this, ite_true, ite_false]
        · by_cases hx' : x = q
          · subst hx'; simp only [relabel, t₂q, hx, ite_true, ite_false]
          · have h' : t₂ x ≠ u := fun e => hx' (t₂.inj (e.trans t₂q.symm))
            have : f' (t₂ x) = f' x := by rw [← s₂o x hx hx', i₂]
            simp only [relabel, hx, h', ite_false, this]
    -- the cycle of `u`
    obtain ⟨A, R, hP', hc', hnum⟩ := bring hP hc (u := u) (List.mem_append_right _ (.head _))
    have nd : ((u :: A) ++ R.flatten).Nodup := hP'.nodup_iff.mpr hn
    obtain ⟨nuA, nR, dAR⟩ := List.nodup_append.mp nd
    have uR : ∀ l ∈ R, u ∉ l := fun l hl h => dAR u (.head _) u (List.mem_flatten.mpr ⟨l, hl, h⟩) rfl
    have hAR : (A ++ R.flatten).Perm (L ++ U) := (hP'.trans List.perm_middle).cons_inv
    have finish : ∀ f' : V → V, (∀ x, f' (s₁ x) = f' x) → (∀ x, f' (s₂ x) = f' x) →
        (∀ c, (if f' p = c then 1 else 0) + (if f' p = f' q then num (Label f' c) R else if c = f' p then
          num (Label f' (f' p)) R + num (Label f' (f' q)) R else if c = f' q then 0 else num (Label f' c) R) +
          (if f' p = f' q then num (fun x => f' x = c) L else if c = f' p then num (fun x => f' x = f' p) L +
          num (fun x => f' x = f' q) L else if c = f' q then 0 else num (fun x => f' x = c) L) ≤
          (if f' p = c then 1 else 0) + (if f' p = f' q then num (fun x => f' x = c) U else if c = f' p then
          num (fun x => f' x = f' p) U + num (fun x => f' x = f' q) U else if c = f' q then 0 else
          num (fun x => f' x = c) U) + 2 ∧
          ((if f' p = f' q then num (Label f' c) R else if c = f' p then
          num (Label f' (f' p)) R + num (Label f' (f' q)) R else if c = f' q then 0 else num (Label f' c) R) +
          (if f' p = f' q then num (fun x => f' x = c) L else if c = f' p then num (fun x => f' x = f' p) L +
          num (fun x => f' x = f' q) L else if c = f' q then 0 else num (fun x => f' x = c) L) +
          (if f' p = f' q then num (fun x => f' x = c) U else if c = f' p then
          num (fun x => f' x = f' p) U + num (fun x => f' x = f' q) U else if c = f' q then 0 else
          num (fun x => f' x = c) U)) % 2 = 0) →
        ∃ f : V → V, (∀ x, f (t₁ x) = f x) ∧ (∀ x, f (t₂ x) = f x) ∧ ∀ c,
          num (Label f c) C + num (fun x => f x = c) L ≤ num (fun x => f x = c) (u :: U) + 2 ∧
          (num (Label f c) C + num (fun x => f x = c) L + num (fun x => f x = c) (u :: U)) % 2 = 0 := by
      intro f' i₁ i₂ h
      obtain ⟨j₁, j₂⟩ := relab f' i₁ i₂
      refine ⟨relabel f' u (f' p) (f' q), j₁, j₂, fun c => ?_⟩
      have fu : relabel f' u (f' p) (f' q) u = f' p := ite_eq_left rfl
      have e1 := hnum (relabel f' u (f' p) (f' q)) c (fun x hx => cycle_const (g := relabel f' u (f' p) (f' q))
        (fun x => (j₁ (t₂ x)).trans (j₂ x)) (hc' _ (.head _)) (.tail _ hx) (.head _))
      have h1 : num (Label (relabel f' u (f' p) (f' q)) c) ((u :: A) :: R) =
          (if f' p = c then 1 else 0) + num (Label (relabel f' u (f' p) (f' q)) c) R := by
        show (if relabel f' u (f' p) (f' q) u = c then 1 else 0) + _ = _
        rw [fu]
      have h2 : num (fun x => relabel f' u (f' p) (f' q) x = c) (u :: U) =
          (if f' p = c then 1 else 0) + num (fun x => relabel f' u (f' p) (f' q) x = c) U := by
        show (if relabel f' u (f' p) (f' q) u = c then 1 else 0) + _ = _
        rw [fu]
      have := h c
      rw [e1, h1, h2, relabel_num' f' u _ _ uR c, relabel_num f' u _ _ uL c, relabel_num f' u _ _ uU c]
      omega
    -- the three cases
    by_cases hA : A = []
    · subst hA
      have πu : prod t₁ t₂ u = u := hc' _ (.head _)
      obtain ⟨f', i₁, i₂, ih⟩ := groups L U s₁ s₂ R nLU m₁ m₂ hAR (by
        intro l hl
        have hl' := hc' l (.tail _ hl)
        refine cycle_congr hl' (fun z hz => ?_)
        have hzu : z ≠ u := fun e => uR l hl (e ▸ hz)
        by_cases hzq : z = q
        · subst hzq; exact (cut.at_q' πu).trans cut.im.symm
        · exact cut.other z hzu hzq (fun e => uR l hl (e ▸ cycle_mem hl' hz)))
      have same : f' p = f' q := by
        have : s₁ (s₂ q) = p := cut.at_q' πu
        rw [← this, i₁, i₂]
      refine finish f' i₁ i₂ (fun c => ?_)
      have := ih c
      rw [ite_eq_left same, ite_eq_left same, ite_eq_left same]
      omega
    · by_cases hqA : q ∈ A
      · obtain ⟨X, Y, rfl⟩ := List.append_of_mem hqA
        obtain ⟨Y', rfl, c₁, c₂⟩ := cut.split (hc' _ (.head _)) nuA
        have qR : ∀ l ∈ R, q ∉ l := fun l hl h => dAR q (.tail _ hqA) q (List.mem_flatten.mpr ⟨l, hl, h⟩) rfl
        obtain ⟨f', i₁, i₂, ih⟩ := groups L U s₁ s₂ ((X ++ [q]) :: (p :: Y') :: R) nLU m₁ m₂ (by
          rw [List.flatten_cons, List.flatten_cons]; simpa using hAR) (by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact c₁
          · rcases List.mem_cons.mp hl with rfl | hl
            · exact c₂
            · exact cut.cycle (hc' l (.tail _ hl)) (uR l hl) (qR l hl))
        have inv : ∀ x, f' (prod s₁ s₂ x) = f' x := fun x => (i₁ _).trans (i₂ x)
        have count : ∀ c, num (Label f' c) ((X ++ [q]) :: (p :: Y') :: R) =
            (if f' q = c then 1 else 0) + ((if f' p = c then 1 else 0) + num (Label f' c) R) := by
          intro c
          show (if Label f' c (X ++ [q]) then 1 else 0) + _ = _
          rw [show Label f' c (X ++ [q]) = (f' q = c) from propext (label_iff inv c₁ (List.mem_append_right _ (.head _)) c)]
          rfl
        refine finish f' i₁ i₂ (fun c => ?_)
        have h1 := ih c
        have h2 := ih (f' p)
        have h3 := ih (f' q)
        rw [count] at h1 h2 h3
        by_cases hpq : f' p = f' q
        · rw [ite_eq_left hpq, ite_eq_left hpq, ite_eq_left hpq]
          rw [hpq] at h1 ⊢
          by_cases hc : f' q = c
          · rw [ite_eq_left hc] at h1 ⊢; omega
          · rw [ite_eq_right hc] at h1 ⊢; omega
        · rw [ite_eq_right hpq, ite_eq_right hpq, ite_eq_right hpq]
          rw [ite_eq_right (Ne.symm hpq), ite_eq_left rfl] at h2
          rw [ite_eq_right hpq, ite_eq_left rfl] at h3
          by_cases hc : c = f' p
          · rw [ite_eq_left hc.symm, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]; omega
          · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
            by_cases hc' : c = f' q
            · rw [ite_eq_left hc', ite_eq_left hc', ite_eq_left hc']; omega
            · rw [ite_eq_right hc', ite_eq_right hc', ite_eq_right hc']
              rw [ite_eq_right (Ne.symm hc'), ite_eq_right (Ne.symm hc)] at h1; omega
      · have qLU : q ∈ L ++ u :: U := by
          apply byContradiction
          intro h
          have := h₂.fix q (fun a => h (List.mem_append_left _ a)) (fun a => h (List.mem_append_right _ a))
          exact qu (this.symm.trans t₂q)
        have hqR : q ∈ R.flatten := by
          rcases List.mem_append.mp (hP'.mem_iff.mpr qLU) with h | h
          · exact (List.mem_cons.mp h).elim (fun e => absurd e qu) (fun e => absurd e hqA)
          · exact h
        obtain ⟨B, R', hP'', hc'', hnum'⟩ := bring (List.Perm.refl R.flatten) (fun l hl => hc' l (.tail _ hl)) hqR
        have nd' : ((q :: B) ++ R'.flatten).Nodup := hP''.nodup_iff.mpr nR
        obtain ⟨nqB, nR', dBR⟩ := List.nodup_append.mp nd'
        have uF : u ∉ R.flatten := fun h => dAR u (.head _) u h rfl
        have uB : u ∉ B := fun h => uF (hP''.mem_iff.mp (List.mem_append_left _ (.tail _ h)))
        obtain ⟨c₁, pm⟩ := cut.join hA (hc' _ (.head _)) (hc'' _ (.head _)) nuA hqA uB nqB
        obtain ⟨f', i₁, i₂, ih⟩ := groups L U s₁ s₂ ((q :: (A ++ B)) :: R') nLU m₁ m₂ (by
          refine List.Perm.trans ?_ hAR
          refine List.Perm.trans ?_ (hP''.append_left A)
          rw [List.flatten_cons, List.flatten_cons]
          show (q :: (A ++ B ++ R'.flatten)).Perm (A ++ q :: (B ++ R'.flatten))
          rw [List.append_assoc]; exact List.perm_middle.symm) (by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact c₁
          · refine cut.cycle (hc'' l (.tail _ hl)) (fun h => uF (hP''.mem_iff.mp ?_)) (fun h => ?_)
            · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, h⟩)
            · exact dBR q (.head _) q (List.mem_flatten.mpr ⟨l, hl, h⟩) rfl)
        have inv : ∀ x, f' (prod s₁ s₂ x) = f' x := fun x => (i₁ _).trans (i₂ x)
        have same : f' p = f' q := cycle_const inv c₁ pm (.head _)
        refine finish f' i₁ i₂ (fun c => ?_)
        have h1 := ih c
        have h2 : num (Label f' c) R = (if f' q = c then 1 else 0) + num (Label f' c) R' := hnum' f' c (fun x hx =>
          cycle_const inv c₁ (.tail _ (List.mem_append_right _ hx)) (.head _))
        have h3 : num (Label f' c) ((q :: (A ++ B)) :: R') = (if f' q = c then 1 else 0) + num (Label f' c) R' := rfl
        rw [ite_eq_left same, ite_eq_left same, ite_eq_left same]
        omega


/-! ### Building examples -/

theorem Down.mono {M M' : V → Prop} {t : V → V} (h : ∀ x, M x → M' x) {x : V} (d : Down M t x) : Down M' t x := by
  induction d with
  | mark a => exact .mark (h _ a)
  | step _ ih => exact .step ih

/-- A new root that is fixed. -/
theorem RootedOn.fixed {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {u : V} (hu : ¬ M u) (hu' : ¬ U u) :
    RootedOn (fun y => y = u ∨ M y) U t := by
  have tu : t u = u := h.fix u hu hu'
  refine ⟨fun x h1 h2 => h.fix x (fun a => h1 (.inr a)) h2, ?_, ?_⟩
  · obtain ⟨r, r1, r2⟩ := h.root
    refine ⟨fun y => if y = u then u else r y, ?_, ?_⟩
    · intro y
      by_cases hy : y = u
      · subst hy; rw [tu]
      · have : t y ≠ u := fun e => hy (t.inj (e.trans tu.symm))
        simp only [this, hy, ite_false, r1]
    · intro m hm
      by_cases h1 : m = u
      · simp [h1]
      · simp only [h1, ite_false, r2 m (hm.elim (fun a => absurd a h1) id)]
  · intro x hx
    by_cases h1 : x = u
    · exact .mark (.inl h1)
    · exact (h.down x (hx.elim (fun a => a.elim (fun b => absurd b h1) .inl) .inr)).mono (fun _ => .inr)

/-- The elements of the list `X` are inserted after `w`, one after the other. -/
noncomputable def chain (t : Permutation V) : V → List V → Permutation V
  | _, [] => t
  | w, x :: X => chain (t.mul (swap x w)) x X

theorem chain_spec {M : V → Prop} : ∀ (X : List V) {U : V → Prop} {t : Permutation V} (w : V), RootedOn M U t → M w ∨ U w →
    X.Nodup → (∀ x ∈ X, ¬ M x ∧ ¬ U x) → RootedOn M (fun y => y ∈ X ∨ U y) (chain t w X) ∧ Path (chain t w X) w X (t w) ∧
      ∀ y, y ≠ w → y ∉ X → chain t w X y = t y
  | [], U, t, w, h, _, _, _ =>
    ⟨h.congr (fun _ => Iff.rfl) (fun _ => ⟨.inr, fun a => a.elim (fun b => nomatch b) id⟩), rfl, fun _ _ _ => rfl⟩
  | x :: X, U, t, w, h, hw, hn, hX => by
    obtain ⟨nM, nU⟩ := hX x (.head _)
    obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
    have hwx : w ≠ x := by intro e; subst e; exact hw.elim nM nU
    have tx : t x = x := h.fix x nM nU
    obtain ⟨i1, i2, i3⟩ := chain_spec X x (h.insert nM nU hw) (.inr (.inl rfl)) hn' (fun y hy =>
      ⟨(hX y (.tail _ hy)).1, fun a => a.elim (fun e => hx (e ▸ hy)) (hX y (.tail _ hy)).2⟩)
    have e1 : (t.mul (swap x w)) x = t w := by rw [mul_apply, swap_apply, sw_left]
    have e2 : (t.mul (swap x w)) w = x := by rw [mul_apply, swap_apply, sw_right, tx]
    refine ⟨i1.congr (fun _ => Iff.rfl) (fun y => ?_), ⟨?_, ?_⟩, ?_⟩
    · constructor
      · rintro (a | a | a)
        · exact .inl (.tail _ a)
        · exact .inl (a ▸ .head _)
        · exact .inr a
      · rintro (a | a)
        · exact (List.mem_cons.mp a).elim (fun b => .inr (.inl b)) .inl
        · exact .inr (.inr a)
    · show chain _ x X w = x
      rw [i3 w hwx (fun a => hw.elim (hX w (.tail _ a)).1 (hX w (.tail _ a)).2), e2]
    · rw [← e1]; exact i2
    · intro y h1 h2
      have h3 : y ≠ x := fun e => h2 (e ▸ .head _)
      show chain _ x X y = t y
      rw [i3 y h3 (fun a => h2 (.tail _ a)), mul_apply, swap_apply, sw_other h3 h1]

/-- The permutations `t₁` and `t₂` of the natural numbers fix all numbers that do not occur in the lists of `C` and `D`. The lists
of `C` and `D` are the cycles of the product `t₁ t₂` on the other numbers, and each cycle of `t₁` and of `t₂` on these numbers
contains exactly one number from `C`. -/
structure Config (C D : List (List Nat)) (t₁ t₂ : Permutation Nat) : Prop where
  nodup : (C.flatten ++ D.flatten).Nodup
  left : ∀ l ∈ C, Cycle (prod t₁ t₂) l
  right : ∀ l ∈ D, Cycle (prod t₁ t₂) l
  roots₁ : RootedOn (· ∈ C.flatten) (· ∈ D.flatten) t₁
  roots₂ : RootedOn (· ∈ C.flatten) (· ∈ D.flatten) t₂

theorem Config.perm {C D C' D' : List (List Nat)} {t₁ t₂ : Permutation Nat} (h : Config C D t₁ t₂) (hC : C.Perm C')
    (hD : D.Perm D') : Config C' D' t₁ t₂ where
  nodup := ((hC.flatten.append hD.flatten).nodup_iff).mp h.nodup
  left l hl := h.left l (hC.mem_iff.mpr hl)
  right l hl := h.right l (hD.mem_iff.mpr hl)
  roots₁ := h.roots₁.congr (fun _ => hC.flatten.mem_iff) (fun _ => hD.flatten.mem_iff)
  roots₂ := h.roots₂.congr (fun _ => hC.flatten.mem_iff) (fun _ => hD.flatten.mem_iff)

/-- There is a configuration with cycles of roots of the lengths `a` and other cycles of the lengths `b`. -/
def Good (a b : List Nat) : Prop :=
  ∃ C D t₁ t₂, Config C D t₁ t₂ ∧ (C.map List.length).Perm a ∧ (D.map List.length).Perm b

theorem Good.perm {a b a' b' : List Nat} (h : Good a b) (ha : a.Perm a') (hb : b.Perm b') : Good a' b' := by
  obtain ⟨C, D, t₁, t₂, h, h1, h2⟩ := h
  exact ⟨C, D, t₁, t₂, h, h1.trans ha, h2.trans hb⟩

theorem front {A B : Type} {f : A → B} {C : List A} {e : B} {a : List B} (h : (C.map f).Perm (e :: a)) :
    ∃ l C', C.Perm (l :: C') ∧ f l = e ∧ (C'.map f).Perm a := by
  obtain ⟨l, hl, he⟩ := List.mem_map.mp (h.mem_iff.mpr (.head _))
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hl
  refine ⟨l, X ++ Y, List.perm_middle, he, ?_⟩
  have := (List.perm_middle (a := l) (l₁ := X) (l₂ := Y)).map f
  rw [List.map_cons, he] at this
  exact (this.symm.trans h).cons_inv

theorem bounded : ∀ S : List Nat, ∃ b, ∀ x ∈ S, x < b
  | [] => ⟨0, fun _ h => nomatch h⟩
  | y :: S => by
    obtain ⟨b, hb⟩ := bounded S
    refine ⟨b + y + 1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with h | h
    · omega
    · have := hb x h; omega

/-- There are arbitrarily many new numbers. -/
theorem fresh (S : List Nat) : ∃ b, ∀ i, b + i ∉ S := by
  obtain ⟨b, hb⟩ := bounded S
  exact ⟨b, fun i h => by have := hb _ h; omega⟩

/-- The identity. -/
def one : Permutation V := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

theorem good_nil : Good [] [] := by
  have : RootedOn (· ∈ ([] : List (List Nat)).flatten) (· ∈ ([] : List (List Nat)).flatten) one :=
    ⟨fun _ _ _ => rfl, ⟨fun x => x, fun _ => rfl, fun _ _ => rfl⟩, fun _ h => h.elim (fun a => nomatch a) (fun a => nomatch a)⟩
  exact ⟨[], [], one, one, ⟨List.nodup_nil, fun _ h => (nomatch h), fun _ h => (nomatch h), this, this⟩, .nil, .nil⟩

/-- A new root, which is a cycle of length one. -/
theorem Good.one {a b : List Nat} (h : Good a b) : Good (1 :: a) b := by
  obtain ⟨C, D, t₁, t₂, h, h1, h2⟩ := h
  obtain ⟨u, hu⟩ := fresh (C.flatten ++ D.flatten)
  have hu : u ∉ C.flatten ++ D.flatten := hu 0
  have uC : u ∉ C.flatten := fun a => hu (List.mem_append_left _ a)
  have uD : u ∉ D.flatten := fun a => hu (List.mem_append_right _ a)
  refine ⟨[u] :: C, D, t₁, t₂, ⟨List.nodup_cons.mpr ⟨hu, h.nodup⟩, ?_, h.right, ?_, ?_⟩, h1.cons 1, h2⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · show t₁ (t₂ u) = u
      rw [h.roots₂.fix u uC uD, h.roots₁.fix u uC uD]
    · exact h.left l hl
  · exact (h.roots₁.fixed uC uD).congr (fun x => List.mem_cons.symm) (fun _ => Iff.rfl)
  · exact (h.roots₂.fixed uC uD).congr (fun x => List.mem_cons.symm) (fun _ => Iff.rfl)

/-- New elements `X` are inserted into `t₂` after `w`, and the same elements in the order `Y` into `t₁` after `t₂ w`. -/
theorem Config.insert {C D D' : List (List Nat)} {t₁ t₂ : Permutation Nat} (h : Config C D t₁ t₂) {w : Nat} (hw : w ∈ C.flatten ++ D.flatten)
    {X Y : List Nat} (hX : X.Nodup) (hXY : X.Perm Y) (hn : ∀ x ∈ X, x ∉ C.flatten ++ D.flatten)
    (hD : D'.flatten.Perm (X ++ D.flatten)) (hc : ∀ l ∈ C, Cycle (prod (chain t₁ (t₂ w) Y) (chain t₂ w X)) l)
    (hd : ∀ l ∈ D', Cycle (prod (chain t₁ (t₂ w) Y) (chain t₂ w X)) l) :
    Config C D' (chain t₁ (t₂ w) Y) (chain t₂ w X) := by
  have hn' : ∀ x ∈ X, x ∉ C.flatten ∧ x ∉ D.flatten :=
    fun x hx => ⟨fun a => hn x hx (List.mem_append_left _ a), fun a => hn x hx (List.mem_append_right _ a)⟩
  have m₂ := (chain_spec X w h.roots₂ (List.mem_append.mp hw) hX hn').1
  have m₁ := (chain_spec Y (t₂ w) h.roots₁ (h.roots₂.act (List.mem_append.mp hw)) (hXY.nodup_iff.mp hX)
    (fun x hx => hn' x (hXY.mem_iff.mpr hx))).1
  refine ⟨?_, hc, hd, m₁.congr (fun _ => Iff.rfl) (fun x => ?_), m₂.congr (fun _ => Iff.rfl) (fun x => ?_)⟩
  · refine (hD.append_left C.flatten).nodup_iff.mpr ?_
    have : (C.flatten ++ (X ++ D.flatten)).Perm (X ++ (C.flatten ++ D.flatten)) := by
      rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _
    rw [this.nodup_iff, List.nodup_append]
    exact ⟨hX, h.nodup, fun a ha b hb e => hn a ha (e ▸ hb)⟩
  · rw [hD.mem_iff, List.mem_append, hXY.mem_iff]
  · rw [hD.mem_iff, List.mem_append]

/-- The values of the new product. -/
theorem Config.values {C D : List (List Nat)} {t₁ t₂ : Permutation Nat} (h : Config C D t₁ t₂) {w : Nat} (hw : w ∈ C.flatten ++ D.flatten)
    {X Y : List Nat} (hX : X.Nodup) (hXY : X.Perm Y) (hn : ∀ x ∈ X, x ∉ C.flatten ++ D.flatten) :
    Path (chain t₂ w X) w X (t₂ w) ∧ Path (chain t₁ (t₂ w) Y) (t₂ w) Y (prod t₁ t₂ w) ∧
      ∀ y, y ≠ w → y ∉ X → prod (chain t₁ (t₂ w) Y) (chain t₂ w X) y = prod t₁ t₂ y := by
  have hn' : ∀ x ∈ X, x ∉ C.flatten ∧ x ∉ D.flatten :=
    fun x hx => ⟨fun a => hn x hx (List.mem_append_left _ a), fun a => hn x hx (List.mem_append_right _ a)⟩
  obtain ⟨_, p₂, o₂⟩ := chain_spec X w h.roots₂ (List.mem_append.mp hw) hX hn'
  obtain ⟨_, p₁, o₁⟩ := chain_spec Y (t₂ w) h.roots₁ (h.roots₂.act (List.mem_append.mp hw)) (hXY.nodup_iff.mp hX)
    (fun x hx => hn' x (hXY.mem_iff.mpr hx))
  refine ⟨p₂, p₁, fun y h1 h2 => ?_⟩
  show (chain t₁ (t₂ w) Y) (chain t₂ w X y) = t₁ (t₂ y)
  rw [o₂ y h1 h2, o₁ _ (fun e => h1 (t₂.inj e)) (fun a => ?_)]
  have hx := hXY.mem_iff.mpr a
  have := h.roots₂.fix _ (hn' _ hx).1 (hn' _ hx).2
  exact h2 (t₂.inj this ▸ hx)

/-- Two new elements in a cycle without roots. -/
theorem Good.add {a b : List Nat} {m : Nat} (h : Good a (m :: b)) (hm : 0 < m) : Good a ((m + 2) :: b) := by
  obtain ⟨C, D, t₁, t₂, h, h1, h2⟩ := h
  obtain ⟨l, D', p, hl, h3⟩ := front h2
  have h := h.perm (.refl _) p
  cases l with
  | nil => exact absurd hl (by simp; omega)
  | cons z A =>
  obtain ⟨x, hx⟩ := fresh (C.flatten ++ ((z :: A) :: D').flatten)
  have hz : z ∈ C.flatten ++ ((z :: A) :: D').flatten := List.mem_append_right _ (.head _)
  have nz : ∀ i, x + i ≠ z := fun i e => hx i (e ▸ hz)
  have hX : [x + 1, x].Nodup := by simp
  have hn : ∀ y ∈ [x + 1, x], y ∉ C.flatten ++ ((z :: A) :: D').flatten := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx 1
    · rw [List.mem_singleton.mp hy]; exact hx 0
  obtain ⟨p₂, p₁, o⟩ := h.values hz hX (.refl _) hn
  have ca : Cycle (prod t₁ t₂) (z :: A) := h.right _ (.head _)
  have old : ∀ l, z ∉ l → (∀ y ∈ l, y ∈ C.flatten ++ ((z :: A) :: D').flatten) → Cycle (prod t₁ t₂) l →
      Cycle (prod (chain t₁ (t₂ z) [x + 1, x]) (chain t₂ z [x + 1, x])) l :=
    fun l h1 h2 h3 => cycle_congr h3 (fun y hy => o y (fun e => h1 (e ▸ hy)) (fun a => hn y a (h2 y hy)))
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp h.nodup
  obtain ⟨n4, n5, n6⟩ := List.nodup_append.mp (List.flatten_cons ▸ n2)
  refine ⟨C, (z :: x :: (x + 1) :: A) :: D', _, _, h.insert (D' := (z :: x :: (x + 1) :: A) :: D') hz hX (.refl _) hn ?_ ?_ ?_,
    h1, ?_⟩
  · show (z :: x :: (x + 1) :: (A ++ D'.flatten)).Perm ((x + 1) :: x :: z :: (A ++ D'.flatten))
    exact ((List.Perm.swap x z _).trans ((List.Perm.swap (x + 1) z _).cons x)).trans (List.Perm.swap (x + 1) x _)
  · intro l hl
    exact old l (fun a => n3 z (List.mem_flatten.mpr ⟨l, hl, a⟩) z (.head _) rfl)
      (fun y hy => List.mem_append_left _ (List.mem_flatten.mpr ⟨l, hl, hy⟩)) (h.left l hl)
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · refine ⟨?_, ?_, ?_⟩
      · show (chain t₁ (t₂ z) [x + 1, x]) (chain t₂ z [x + 1, x] z) = x
        rw [p₂.1]; exact p₁.2.1
      · show (chain t₁ (t₂ z) [x + 1, x]) (chain t₂ z [x + 1, x] x) = x + 1
        rw [show chain t₂ z [x + 1, x] x = t₂ z from p₂.2.2]; exact p₁.1
      · refine path_congr (x := z) ?_ ?_ ca
        · show (chain t₁ (t₂ z) [x + 1, x]) (chain t₂ z [x + 1, x] (x + 1)) = _
          rw [p₂.2.1]; exact p₁.2.2
        · intro y hy
          exact o y (fun e => (List.nodup_cons.mp n4).1 (e ▸ hy))
            (fun a => hn y a (List.mem_append_right _ (.tail _ (List.mem_append_left _ hy))))
    · exact old l (fun a => n6 z (.head _) z (List.mem_flatten.mpr ⟨l, hl, a⟩) rfl)
        (fun y hy => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, hy⟩)))
        (h.right l (.tail _ hl))
  · show ((A.length + 1 + 1 + 1) :: D'.map List.length).Perm _
    have : A.length + 1 = m := hl
    rw [show A.length + 1 + 1 + 1 = m + 2 from by omega]; exact h3.cons _

/-- Two new cycles of length two without roots. -/
theorem Good.pair {a b : List Nat} {e : Nat} (h : Good (e :: a) b) (he : 0 < e) : Good (e :: a) (2 :: 2 :: b) := by
  obtain ⟨C, D, t₁, t₂, h, h1, h2⟩ := h
  obtain ⟨l, C', p, hl, h3⟩ := front h1
  cases l with
  | nil => exact absurd hl (by simp; omega)
  | cons w A =>
  obtain ⟨x, hx⟩ := fresh (C.flatten ++ D.flatten)
  have hw : w ∈ C.flatten ++ D.flatten := List.mem_append_left _ (p.flatten.mem_iff.mpr (.head _))
  have hX : [x, x + 1, x + 2, x + 3].Nodup := by simp
  have hXY : [x, x + 1, x + 2, x + 3].Perm [x + 1, x + 2, x + 3, x] :=
    ((List.Perm.swap (x + 1) x _).trans ((List.Perm.swap (x + 2) x _).cons _)).trans (((List.Perm.swap (x + 3) x _).cons _).cons _)
  have hn : ∀ y ∈ [x, x + 1, x + 2, x + 3], y ∉ C.flatten ++ D.flatten := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact hx 3
  obtain ⟨p₂, p₁, o⟩ := h.values hw hX hXY hn
  -- the product is the same on the old elements
  have ew : prod (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3]) w = prod t₁ t₂ w := by
    show (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3] w) = _
    rw [p₂.1]; exact p₁.2.2.2.2
  have old : ∀ l, (∀ y ∈ l, y ∈ C.flatten ++ D.flatten) → Cycle (prod t₁ t₂) l →
      Cycle (prod (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3])) l := by
    refine fun l h1 h2 => cycle_congr h2 (fun y hy => ?_)
    by_cases hyw : y = w
    · rw [hyw]; exact ew
    · exact o y hyw (fun a => hn y a (h1 y hy))
  refine ⟨C, [x, x + 2] :: [x + 1, x + 3] :: D, _, _, h.insert (D' := [x, x + 2] :: [x + 1, x + 3] :: D) hw hX hXY hn ?_ ?_ ?_,
    h1, (h2.cons 2).cons 2⟩
  · exact (List.Perm.swap (x + 1) (x + 2) _).cons x
  · exact fun l hl => old l (fun y hy => List.mem_append_left _ (List.mem_flatten.mpr ⟨l, hl, hy⟩)) (h.left l hl)
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · refine ⟨?_, ?_⟩
      · show (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3] x) = x + 2
        rw [p₂.2.1]; exact p₁.2.1
      · show (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3] (x + 2)) = x
        rw [p₂.2.2.2.1]; exact p₁.2.2.2.1
    · rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨?_, ?_⟩
        · show (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3] (x + 1)) = x + 3
          rw [p₂.2.2.1]; exact p₁.2.2.1
        · show (chain t₁ (t₂ w) [x + 1, x + 2, x + 3, x]) (chain t₂ w [x, x + 1, x + 2, x + 3] (x + 3)) = x + 1
          rw [show chain t₂ w [x, x + 1, x + 2, x + 3] (x + 3) = t₂ w from p₂.2.2.2.2]; exact p₁.1
      · exact old l (fun y hy => List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, hy⟩)) (h.right l hl)

/-- There is a configuration as in `Good (e :: a) ((d + 1) :: b)`, in which `t₂` maps an element `q` of the first cycle of
roots to an element `v` of the first cycle without roots. -/
def Near (a b : List Nat) (e d : Nat) : Prop :=
  ∃ q A C v B D t₁ t₂, Config ((q :: A) :: C) ((v :: B) :: D) t₁ t₂ ∧ t₂ q = v ∧ A.length + 1 = e ∧ B.length = d ∧
    (C.map List.length).Perm a ∧ (D.map List.length).Perm b

theorem Near.good {a b : List Nat} {e d : Nat} (h : Near a b e d) : Good (e :: a) ((d + 1) :: b) := by
  obtain ⟨q, A, C, v, B, D, t₁, t₂, h, _, h1, h2, h3, h4⟩ := h
  subst h1; subst h2
  exact ⟨_, _, t₁, t₂, h, h3.cons _, h4.cons _⟩

/-- A new fixed point next to a cycle of roots. -/
theorem Good.near {a b : List Nat} {e : Nat} (h : Good (e :: a) b) (he : 0 < e) : Near a b e 0 := by
  obtain ⟨C, D, t₁, t₂, h, h1, h2⟩ := h
  obtain ⟨l, C', p, hl, h3⟩ := front h1
  have h := h.perm p (.refl _)
  cases l with
  | nil => exact absurd hl (by simp; omega)
  | cons q A =>
  obtain ⟨x, hx⟩ := fresh (((q :: A) :: C').flatten ++ D.flatten)
  have hq : q ∈ ((q :: A) :: C').flatten ++ D.flatten := .head _
  have hn : ∀ y ∈ [x], y ∉ ((q :: A) :: C').flatten ++ D.flatten := by
    intro y hy; rw [List.mem_singleton.mp hy]; exact hx 0
  have hX : [x].Nodup := by simp
  obtain ⟨p₂, p₁, o⟩ := h.values hq hX (.refl _) hn
  have eq' : prod (chain t₁ (t₂ q) [x]) (chain t₂ q [x]) q = prod t₁ t₂ q := by
    show (chain t₁ (t₂ q) [x]) (chain t₂ q [x] q) = _
    rw [p₂.1]; exact p₁.2
  have old : ∀ l, (∀ y ∈ l, y ∈ ((q :: A) :: C').flatten ++ D.flatten) → Cycle (prod t₁ t₂) l →
      Cycle (prod (chain t₁ (t₂ q) [x]) (chain t₂ q [x])) l := by
    refine fun l h1 h2 => cycle_congr h2 (fun y hy => ?_)
    by_cases hyq : y = q
    · rw [hyq]; exact eq'
    · exact o y hyq (fun a => hn y a (h1 y hy))
  refine ⟨q, A, C', x, [], D, _, _, h.insert (D' := [x] :: D) hq hX (.refl _) hn (.refl _) ?_ ?_, p₂.1, hl,
    rfl, h3, h2⟩
  · exact fun l hl => old l (fun y hy => List.mem_append_left _ (List.mem_flatten.mpr ⟨l, hl, hy⟩)) (h.left l hl)
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · show (chain t₁ (t₂ q) [x]) (chain t₂ q [x] x) = x
      rw [show chain t₂ q [x] x = t₂ q from p₂.2]; exact p₁.1
    · exact old l (fun y hy => List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, hy⟩)) (h.right l hl)

/-- Both cycles become longer by one. -/
theorem Near.step {a b : List Nat} {e d : Nat} (h : Near a b e d) : Near a b (e + 1) (d + 1) := by
  obtain ⟨q, A, C, v, B, D, t₁, t₂, h, hv, h1, h2, h3, h4⟩ := h
  obtain ⟨u, hu⟩ := fresh (((q :: A) :: C).flatten ++ ((v :: B) :: D).flatten)
  have fu : u ∉ ((q :: A) :: C).flatten ++ ((v :: B) :: D).flatten := hu 0
  have fx : u + 1 ∉ ((q :: A) :: C).flatten ++ ((v :: B) :: D).flatten := hu 1
  obtain ⟨uC, uD⟩ : u ∉ ((q :: A) :: C).flatten ∧ u ∉ ((v :: B) :: D).flatten :=
    ⟨fun a => fu (List.mem_append_left _ a), fun a => fu (List.mem_append_right _ a)⟩
  obtain ⟨xC, xD⟩ : u + 1 ∉ ((q :: A) :: C).flatten ∧ u + 1 ∉ ((v :: B) :: D).flatten :=
    ⟨fun a => fx (List.mem_append_left _ a), fun a => fx (List.mem_append_right _ a)⟩
  have hq : q ∈ ((q :: A) :: C).flatten := .head _
  have hvD : v ∈ ((v :: B) :: D).flatten := .head _
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp h.nodup
  have vC : v ∉ ((q :: A) :: C).flatten := fun a => n3 v a v hvD rfl
  have hux : u ≠ u + 1 := by omega
  have tu₁ : t₁ u = u := h.roots₁.fix u uC uD
  have tx₁ : t₁ (u + 1) = u + 1 := h.roots₁.fix _ xC xD
  have tu₂ : t₂ u = u := h.roots₂.fix u uC uD
  have tx₂ : t₂ (u + 1) = u + 1 := h.roots₂.fix _ xC xD
  obtain ⟨t', f1, f2, f3, f4, f5, m₂⟩ := h.roots₂.replace uC uD xC xD hux hvD vC hv
  have m₁ := h.roots₁.pair uC uD xC xD hux
  have g1 : (t₁.mul (swap u (u + 1))) u = u + 1 := by rw [mul_apply, swap_apply, sw_left, tx₁]
  have g2 : (t₁.mul (swap u (u + 1))) (u + 1) = u := by rw [mul_apply, swap_apply, sw_right, tu₁]
  have g3 : ∀ y, y ≠ u → y ≠ u + 1 → (t₁.mul (swap u (u + 1))) y = t₁ y := by
    intro y h1 h2; rw [mul_apply, swap_apply, sw_other h1 h2]
  have ne : ∀ {y}, y ∈ ((q :: A) :: C).flatten ++ ((v :: B) :: D).flatten → y ≠ u ∧ y ≠ u + 1 :=
    fun hy => ⟨fun e => fu (e ▸ hy), fun e => fx (e ▸ hy)⟩
  have qv : q ≠ v := fun e => vC (e ▸ hq)
  generalize ht : t₁.mul (swap u (u + 1)) = t at m₁ g1 g2 g3
  -- the new product
  have e1 : prod t t' q = u := by show t (t' q) = u; rw [f1, g2]
  have e2 : prod t t' u = prod t₁ t₂ q := by
    show t (t' u) = t₁ (t₂ q); rw [f2, hv, g3 v (ne (List.mem_append_right _ hvD)).1 (ne (List.mem_append_right _ hvD)).2]
  have e3 : prod t t' v = u + 1 := by show t (t' v) = _; rw [f3, g1]
  have nt : ∀ y, y ≠ u → y ≠ u + 1 → t₂ y ≠ u ∧ t₂ y ≠ u + 1 :=
    fun y h1 h2 => ⟨fun e => h1 (t₂.inj (e.trans tu₂.symm)), fun e => h2 (t₂.inj (e.trans tx₂.symm))⟩
  have nv := ne (List.mem_append_right _ hvD)
  have e4 : prod t t' (u + 1) = prod t₁ t₂ v := by
    show t (t' (u + 1)) = t₁ (t₂ v); rw [f4, g3 _ (nt v nv.1 nv.2).1 (nt v nv.1 nv.2).2]
  have e5 : ∀ y, y ≠ q → y ≠ u → y ≠ v → y ≠ u + 1 → prod t t' y = prod t₁ t₂ y := by
    intro y h1 h2 h3 h4
    show t (t' y) = t₁ (t₂ y); rw [f5 y h1 h2 h3 h4, g3 _ (nt y h2 h4).1 (nt y h2 h4).2]
  have old : ∀ l, q ∉ l → v ∉ l → (∀ y ∈ l, y ∈ ((q :: A) :: C).flatten ++ ((v :: B) :: D).flatten) → Cycle (prod t₁ t₂) l →
      Cycle (prod t t') l := fun l h1 h2 h3 h4 => cycle_congr h4 (fun y hy =>
        e5 y (fun e => h1 (e ▸ hy)) (ne (h3 y hy)).1 (fun e => h2 (e ▸ hy)) (ne (h3 y hy)).2)
  obtain ⟨n4, n5, n6⟩ := List.nodup_append.mp (List.flatten_cons ▸ n1)
  obtain ⟨n7, n8, n9⟩ := List.nodup_append.mp (List.flatten_cons ▸ n2)
  refine ⟨q, u :: A, C, u + 1, B ++ [v], D, t, t', ⟨?_, ?_, ?_, m₁.congr ?_ ?_, m₂.congr ?_ ?_⟩, f1, by simp [← h1],
    by simp [← h2], h3, h4⟩
  · have p1 : (((q :: u :: A) :: C).flatten).Perm (u :: ((q :: A) :: C).flatten) := List.Perm.swap u q _
    have p2 : ((((u + 1) :: (B ++ [v])) :: D).flatten).Perm ((u + 1) :: ((v :: B) :: D).flatten) := by
      refine List.Perm.cons _ ?_
      exact (List.perm_append_comm (l₁ := B) (l₂ := [v])).append_right _
    refine (p1.append p2).nodup_iff.mpr ?_
    refine (List.Perm.cons u List.perm_middle).nodup_iff.mpr ?_
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fx, h.nodup⟩⟩
    intro a
    exact (List.mem_cons.mp a).elim hux fu
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · refine ⟨e1, path_congr e2 ?_ (h.left _ (.head _))⟩
      intro z hz
      have hz' : z ∈ ((q :: A) :: C).flatten := .tail _ (List.mem_append_left _ hz)
      exact e5 z (fun e => (List.nodup_cons.mp n4).1 (e ▸ hz)) (ne (List.mem_append_left _ hz')).1 (fun e => vC (e ▸ hz'))
        (ne (List.mem_append_left _ hz')).2
    · have hl' : ∀ y ∈ l, y ∈ C.flatten := fun y hy => List.mem_flatten.mpr ⟨l, hl, hy⟩
      exact old l (fun a => n6 q (.head _) q (hl' q a) rfl) (fun a => vC (List.mem_append_right _ (hl' v a)))
        (fun y hy => List.mem_append_left _ (List.mem_append_right _ (hl' y hy))) (h.left l (.tail _ hl))
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · refine cycle_rotate (A := [v]) ⟨e3, path_congr e4 ?_ (h.right _ (.head _))⟩
      intro z hz
      have hz' : z ∈ ((v :: B) :: D).flatten := .tail _ (List.mem_append_left _ hz)
      exact e5 z (fun e => n3 q hq q (e ▸ hz') rfl) (ne (List.mem_append_right _ hz')).1
        (fun e => (List.nodup_cons.mp n7).1 (e ▸ hz)) (ne (List.mem_append_right _ hz')).2
    · have hl' : ∀ y ∈ l, y ∈ D.flatten := fun y hy => List.mem_flatten.mpr ⟨l, hl, hy⟩
      exact old l (fun a => n3 q hq q (List.mem_append_right _ (hl' q a)) rfl) (fun a => n9 v (.head _) v (hl' v a) rfl)
        (fun y hy => List.mem_append_right _ (List.mem_append_right _ (hl' y hy))) (h.right l (.tail _ hl))
  all_goals intro x
  · simp only [List.flatten_cons, List.mem_append, List.mem_cons]; grind
  · simp only [List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind
  · simp only [List.flatten_cons, List.mem_append, List.mem_cons]; grind
  · simp only [List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind

/-- A new cycle of length `d + 1` without roots, while the first cycle of roots becomes longer by `d`. -/
theorem Good.grow {a b : List Nat} {e : Nat} (h : Good (e :: a) b) (he : 0 < e) (d : Nat) : Good ((e + d) :: a) ((d + 1) :: b) := by
  have : ∀ d, Near a b (e + d) d := by
    intro d
    induction d with
    | zero => exact h.near he
    | succ d ih => exact ih.step
  exact (this d).good

/-- A cycle of `m + n + 1` roots is divided into cycles of the lengths `m` and `n`, and one root disappears. -/
theorem Good.split {a b : List Nat} {m n : Nat} (h : Good ((m + n + 1) :: a) b) (hm : 0 < m) (hn : 0 < n) :
    Good (m :: n :: a) b := by
  obtain ⟨C, D, t₁, t₂, h, h1, h2⟩ := h
  obtain ⟨l, C', p, hl, h3⟩ := front h1
  have h := h.perm p (.refl _)
  cases l with
  | nil => exact absurd hl (by simp)
  | cons u A' =>
  have hA' : A'.length = m + n := by simpa using hl
  obtain ⟨A, B, rfl, hA, hB⟩ : ∃ A B, A' = A ++ B ∧ A.length = m ∧ B.length = n :=
    ⟨A'.take m, A'.drop m, (List.take_append_drop m A').symm, by simp; omega, by simp; omega⟩
  rcases List.eq_nil_or_concat A with rfl | ⟨A₀, q, rfl⟩
  · exact absurd hA (by simp; omega)
  rw [List.concat_eq_append] at hA h
  have eA : ((u :: ((A₀ ++ [q]) ++ B)) :: C') = ((u :: (A₀ ++ q :: B)) :: C') := by simp
  rw [eA] at h
  have nd : (u :: ((A₀ ++ [q]) :: B :: C').flatten ++ D.flatten).Nodup := by
    have := h.nodup; simpa using this
  have eM : ∀ x, x ∈ ((u :: (A₀ ++ q :: B)) :: C').flatten ↔ x = u ∨ x ∈ ((A₀ ++ [q]) :: B :: C').flatten := by
    intro x; simp [List.mem_append, List.mem_cons]
  obtain ⟨hu, nd'⟩ := List.nodup_cons.mp nd
  have uM : u ∉ ((A₀ ++ [q]) :: B :: C').flatten := fun a => hu (List.mem_append_left _ a)
  have uD : u ∉ D.flatten := fun a => hu (List.mem_append_right _ a)
  have qM : q ∈ ((A₀ ++ [q]) :: B :: C').flatten := by simp
  have qu : q ≠ u := fun e => uM (e ▸ qM)
  have m₁ := h.roots₁.congr eM (fun _ => Iff.rfl)
  have m₂ := h.roots₂.congr eM (fun _ => Iff.rfl)
  have cu := h.left _ (.head _)
  obtain ⟨c1, c2⟩ := (path_append q B u A₀ u).mp cu
  -- the image of `q`
  have pM : prod t₁ t₂ q ∈ ((A₀ ++ [q]) :: B :: C').flatten := by
    cases B with
    | nil => exact absurd hB (by simp; omega)
    | cons b B => rw [c2.1]; simp
  have vu : t₂ q ≠ u := by
    intro e
    obtain ⟨r, r1, r2⟩ := m₂.root
    have := r1 q
    rw [e, r2 u (.inl rfl), r2 q (.inr qM)] at this
    exact qu this.symm
  have vA : t₂ q ∈ ((A₀ ++ [q]) :: B :: C').flatten ∨ t₂ q ∈ D.flatten :=
    (m₂.act (.inl (.inr qM))).elim (fun a => a.elim (fun e => absurd e vu) .inl) .inr
  have s₁ := m₁.splice uM uD vA (.inr pM)
  have s₂ := m₂.splice uM uD (.inl qM) (.inl qM)
  have val : ∀ y, prod ((swap u (t₁ (t₂ q))).mul (t₁.mul (swap u (t₂ q)))) ((swap u (t₂ q)).mul (t₂.mul (swap u q))) y =
      sw u (prod t₁ t₂ q) (prod t₁ t₂ (sw u q y)) := by
    intro y
    show sw u (t₁ (t₂ q)) (t₁ (sw u (t₂ q) (sw u (t₂ q) (t₂ (sw u q y))))) = _
    rw [sw_sw]; rfl
  have inj : ∀ x y, prod t₁ t₂ x = prod t₁ t₂ y → x = y := fun x y e => t₂.inj (t₁.inj e)
  generalize (swap u (t₁ (t₂ q))).mul (t₁.mul (swap u (t₂ q))) = t₁' at s₁ val
  generalize (swap u (t₂ q)).mul (t₂.mul (swap u q)) = t₂' at s₂ val
  have cut : Cut (prod t₁ t₂) (prod t₁' t₂') u (prod t₁ t₂ q) q := by
    refine ⟨fun e => uM (e ▸ pM), qu, rfl, ?_, ?_, ?_, ?_⟩
    · intro e; rw [val, sw_right, sw_other e (fun e' => qu (inj _ _ e').symm)]
    · intro e; rw [val, sw_right, e, sw_left]
    · intro z h1 h2 e; rw [val, sw_other h1 h2, e, sw_left]
    · intro z h1 h2 e; rw [val, sw_other h1 h2, sw_other e (fun e' => h2 (inj _ _ e'))]
  have nA : (u :: (A₀ ++ q :: B)).Nodup := (List.nodup_append.mp (List.flatten_cons ▸ (List.nodup_append.mp h.nodup).1)).1
  have dA := (List.nodup_append.mp (List.flatten_cons ▸ (List.nodup_append.mp h.nodup).1)).2.2
  obtain ⟨_, _, k₁, k₂⟩ := cut.split cu nA
  refine ⟨(A₀ ++ [q]) :: B :: C', D, t₁', t₂', ⟨nd', ?_, ?_, s₁, s₂⟩, ?_, h2⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact k₁
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact k₂
      · refine cut.cycle (h.left l (.tail _ hl)) (fun a => ?_) (fun a => ?_)
        · exact dA u (.head _) u (List.mem_flatten.mpr ⟨l, hl, a⟩) rfl
        · exact dA q (by simp) q (List.mem_flatten.mpr ⟨l, hl, a⟩) rfl
  · intro l hl
    refine cut.cycle (h.right l hl) (fun a => uD (List.mem_flatten.mpr ⟨l, hl, a⟩)) (fun a => ?_)
    exact (List.nodup_append.mp nd').2.2 q qM q (List.mem_flatten.mpr ⟨l, hl, a⟩) rfl
  · rw [List.map_cons, List.map_cons, hA, hB]; exact (h3.cons n).cons m

/-! ### All possible lengths -/

/-- The sum of all `x + 1`. -/
def up (l : List Nat) : Nat := (l.map (· + 1)).sum
/-- The sum of all `x - 1`. -/
def down (l : List Nat) : Nat := (l.map (· - 1)).sum

theorem up_cons (x : Nat) (l : List Nat) : up (x :: l) = x + 1 + up l := by simp [up]
theorem down_cons (x : Nat) (l : List Nat) : down (x :: l) = x - 1 + down l := by simp [down]

theorem Good.adds {a b : List Nat} {m : Nat} (h : Good a (m :: b)) (hm : 0 < m) : ∀ j, Good a ((m + 2 * j) :: b)
  | 0 => h
  | j + 1 => (Good.adds h hm j).add (by omega)

/-- One root, which is fixed. -/
theorem good_start {a c : List Nat} (h : Good a c) : ∀ (b : List Nat), (∀ m ∈ b, 0 < m) →
    (down b % 2 = 0 → Good (1 :: a) (b ++ c)) ∧
    (down b % 2 = 1 → ∀ m, 0 < m → m % 2 = 0 → Good (1 :: a) (m :: (b ++ c)))
  | [], _ => ⟨fun _ => h.one, fun h' => absurd h' (by simp [down])⟩
  | m :: b, hb => by
    obtain ⟨i1, i2⟩ := good_start h b (fun x hx => hb x (.tail _ hx))
    have hm := hb m (.head _)
    rw [down_cons]
    constructor
    · intro h'
      by_cases hp : m % 2 = 0
      · exact i2 (by omega) m hm hp
      · have := ((i1 (by omega)).grow (by omega) 0).adds (by omega) (m / 2)
        rwa [show 0 + 1 + 2 * (m / 2) = m from by omega] at this
    · intro h' m' hm' hp'
      by_cases hp : m % 2 = 0
      · have := ((i1 (by omega)).pair (by omega)).adds (by omega) (m / 2 - 1)
        rw [show 2 + 2 * (m / 2 - 1) = m from by omega] at this
        have := (this.perm (.refl _) (List.Perm.swap 2 m _)).adds (by omega) (m' / 2 - 1)
        rwa [show 2 + 2 * (m' / 2 - 1) = m' from by omega] at this
      · have := ((i2 (by omega) m' hm' hp').grow (by omega) 0).adds (by omega) (m / 2)
        rw [show 0 + 1 + 2 * (m / 2) = m from by omega] at this
        exact this.perm (.refl _) (List.Perm.swap m' m _)

/-- One cycle of roots. -/
theorem good_cycle {a c : List Nat} (h : Good a c) : ∀ (b : List Nat), (∀ m ∈ b, 0 < m) → ∀ n, 0 < n → n ≤ down b + 1 →
    (n + down b) % 2 = 1 → Good (n :: a) (b ++ c)
  | [], _, n, h1, h2, _ => by
    have : n = 1 := by simp [down] at h2; omega
    subst this; exact h.one
  | m :: b, hb, n, h1, h2, h3 => by
    have hb' : ∀ x ∈ b, 0 < x := fun x hx => hb x (.tail _ hx)
    have hm := hb m (.head _)
    by_cases hn : n = 1
    · subst hn; exact (good_start h (m :: b) hb).1 (by omega)
    · rw [down_cons] at h2 h3
      obtain ⟨d, d1, d2, d3, d4⟩ : ∃ d, d ≤ m - 1 ∧ (m - 1 - d) % 2 = 0 ∧ d < n ∧ n - d ≤ down b + 1 := by
        by_cases ht : n ≤ down b + 1
        · by_cases hp : m % 2 = 0
          · exact ⟨1, by omega, by omega, by omega, by omega⟩
          · exact ⟨0, by omega, by omega, by omega, by omega⟩
        · exact ⟨n - 1 - down b, by omega, by omega, by omega, by omega⟩
      have i := good_cycle h b hb' (n - d) (by omega) d4 (by omega)
      have := (i.grow (by omega) d).adds (by omega) ((m - 1 - d) / 2)
      rwa [show n - d + d = n from by omega, show d + 1 + 2 * ((m - 1 - d) / 2) = m from by omega] at this

/-- One cycle of roots is divided into many. -/
theorem good_many {b : List Nat} : ∀ (r : List Nat) (a : List Nat), r ≠ [] → (∀ m ∈ r, 0 < m) → Good ((up r - 1) :: a) b →
    Good (r ++ a) b
  | [], _, h, _, _ => absurd rfl h
  | [x], a, _, _, h => by
    rw [up_cons] at h; simpa [up] using h
  | x :: y :: r, a, _, hr, h => by
    have hx := hr x (.head _)
    have hy := hr y (.tail _ (.head _))
    rw [up_cons, up_cons, show x + 1 + (y + 1 + up r) - 1 = x + (y + up r) + 1 from by omega] at h
    have h' := h.split hx (by omega)
    have := good_many (y :: r) (x :: a) (by simp) (fun m hm => hr m (.tail _ hm)) (by
      rw [up_cons, show y + 1 + up r - 1 = y + up r from by omega]
      exact h'.perm (List.Perm.swap _ _ _) (.refl _))
    exact this.perm List.perm_middle (.refl _)

/-- The cycles with the lengths `a` and `b` can be divided into groups. Each group contains at least one cycle from `a`. For the
lengths `a₁, …, a_s` and `b₁, …, b_t` of the cycles in one group, `(a₁ + 1) + ⋯ + (a_s + 1) - 2` is at most
`(b₁ - 1) + ⋯ + (b_t - 1)`, and the two numbers have the same parity. -/
def Fits (a b : List Nat) : Prop :=
  ∃ G : List (List Nat × List Nat), (G.map Prod.fst).flatten.Perm a ∧ (G.map Prod.snd).flatten.Perm b ∧
    ∀ g ∈ G, g.1 ≠ [] ∧ up g.1 ≤ down g.2 + 2 ∧ (up g.1 + down g.2) % 2 = 0

theorem good_groups : ∀ G : List (List Nat × List Nat), (∀ g ∈ G, g.1 ≠ [] ∧ up g.1 ≤ down g.2 + 2 ∧ (up g.1 + down g.2) % 2 = 0) →
    (∀ m ∈ (G.map Prod.fst).flatten, 0 < m) → (∀ m ∈ (G.map Prod.snd).flatten, 0 < m) →
    Good (G.map Prod.fst).flatten (G.map Prod.snd).flatten
  | [], _, _, _ => good_nil
  | (a, b) :: G, h, h1, h2 => by
    obtain ⟨g1, g2, g3⟩ := h _ (.head _)
    have i := good_groups G (fun g hg => h g (.tail _ hg)) (fun m hm => h1 m (List.mem_append_right _ hm))
      (fun m hm => h2 m (List.mem_append_right _ hm))
    have pa : ∀ m ∈ a, 0 < m := fun m hm => h1 m (List.mem_append_left _ hm)
    have pb : ∀ m ∈ b, 0 < m := fun m hm => h2 m (List.mem_append_left _ hm)
    have ha : 2 ≤ up a := by
      cases a with
      | nil => exact absurd rfl g1
      | cons x a => have := pa x (.head _); rw [up_cons]; omega
    exact good_many a _ g1 pa (good_cycle i b pb (up a - 1) (by omega) (by simp only at g2; omega) (by simp only at g3; omega))

theorem Fits.good {a b : List Nat} (h : Fits a b) (ha : ∀ m ∈ a, 0 < m) (hb : ∀ m ∈ b, 0 < m) : Good a b := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact (good_groups G h3 (fun m hm => ha m (h1.mem_iff.mp hm)) (fun m hm => hb m (h2.mem_iff.mp hm))).perm h1 h2

/-! ### The main theorem -/

/-- The `k`-th iterate of `f`. -/
def iter (f : V → V) : Nat → V → V
  | 0, x => x
  | k + 1, x => iter f k (f x)

/-- Every cycle of `t` contains exactly one element with the property `M`: from every `x` one reaches exactly one such element
by applying `t` repeatedly. -/
def Rooted (M : V → Prop) (t : V → V) : Prop :=
  ∀ x, ∃ m, (M m ∧ ∃ k, iter t k x = m) ∧ ∀ m', (M m' ∧ ∃ k, iter t k x = m') → m' = m

theorem down_of_iter {M : V → Prop} {t : V → V} : ∀ (k : Nat) (x : V), M (iter t k x) → Down M t x
  | 0, _, h => .mark h
  | k + 1, x, h => .step (down_of_iter k (t x) h)

theorem Rooted.on {M U : V → Prop} {t : Permutation V} (h : Rooted M t) (hV : ∀ x, M x ∨ U x) : RootedOn M U t := by
  refine ⟨fun x h1 h2 => ((hV x).elim h1 h2).elim, ⟨fun x => (h x).choose, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨⟨h1, k, h2⟩, _⟩ := (h (t x)).choose_spec
    exact (h x).choose_spec.2 _ ⟨h1, k + 1, h2⟩
  · intro m hm
    exact ((h m).choose_spec.2 m ⟨hm, 0, rfl⟩).symm
  · intro x _
    obtain ⟨m, ⟨h1, k, h2⟩, _⟩ := h x
    exact down_of_iter k x (h2 ▸ h1)

theorem exists_dedup {A : Type} : ∀ S : List A, ∃ K : List A, K.Nodup ∧ ∀ x, x ∈ K ↔ x ∈ S
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | y :: S => by
    obtain ⟨K, h1, h2⟩ := exists_dedup S
    by_cases h : y ∈ S
    · refine ⟨K, h1, fun x => (h2 x).trans ⟨.tail _, fun a => ?_⟩⟩
      rcases List.mem_cons.mp a with rfl | a
      · exact h
      · exact a
    · refine ⟨y :: K, List.nodup_cons.mpr ⟨fun a => h ((h2 y).mp a), h1⟩, fun x => ?_⟩
      rw [List.mem_cons, List.mem_cons, h2]

theorem label_unique {f : V → V} {c c' : V} {l : List V} (h : Label f c l) (h' : Label f c' l) : c = c' := by
  cases l with
  | nil => cases h
  | cons x l => exact h.symm.trans h'

/-- The lists with the label `c`. -/
noncomputable def part (f : V → V) (X : List (List V)) (c : V) : List (List V) := X.filter (fun l => decide (Label f c l))

theorem mem_part {f : V → V} {X : List (List V)} {c : V} {l : List V} : l ∈ part f X c ↔ l ∈ X ∧ Label f c l := by
  simp [part, List.mem_filter]

theorem parts_perm {f : V → V} : ∀ (K : List V) (X : List (List V)), K.Nodup → (∀ l ∈ X, ∃ c ∈ K, Label f c l) →
    (K.map (part f X)).flatten.Perm X
  | [], X, _, h => by
    cases X with
    | nil => exact .nil
    | cons l X => obtain ⟨c, hc, _⟩ := h l (.head _); cases hc
  | c :: K, X, hK, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hK
    have ih := parts_perm (f := f) K (X.filter (fun l => !decide (Label f c l))) n2 (by
      intro l hl
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hl
      obtain ⟨c', h3, h4⟩ := h l h1
      rcases List.mem_cons.mp h3 with rfl | h3
      · simp [h4] at h2
      · exact ⟨c', h3, h4⟩)
    have e : K.map (part f (X.filter (fun l => !decide (Label f c l)))) = K.map (part f X) := by
      refine List.map_congr_left (fun c' hc' => ?_)
      show List.filter _ (List.filter _ X) = List.filter _ X
      rw [List.filter_filter]
      refine List.filter_congr (fun l _ => ?_)
      by_cases h1 : Label f c' l
      · have : ¬ Label f c l := fun a => n1 (label_unique a h1 ▸ hc')
        simp [h1, this]
      · simp [h1]
    rw [e] at ih
    rw [List.map_cons, List.flatten_cons]
    exact (ih.append_left _).trans (List.filter_append_perm _ X)

theorem num_part {f : V → V} {c : V} : ∀ X : List (List V), num (Label f c) X = (part f X c).length
  | [] => rfl
  | l :: X => by
    show _ + _ = _
    rw [num_part X]
    unfold part
    by_cases h : Label f c l
    · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h, List.length_cons]; omega
    · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h]; omega

theorem num_all {A : Type} {p : A → Prop} : ∀ {l : List A}, (∀ x ∈ l, p x) → num p l = l.length
  | [], _ => rfl
  | x :: l, h => by
    show _ + _ = _
    rw [ite_eq_left (h x (.head _)), num_all (fun y hy => h y (.tail _ hy)), List.length_cons]; omega

/-- The number of elements with the label `c`. -/
theorem num_elements {f g : V → V} (hg : ∀ x, g (f x) = g x) {c : V} : ∀ {X : List (List V)}, (∀ l ∈ X, Cycle f l) →
    num (fun x => g x = c) X.flatten = ((part g X c).map List.length).sum
  | [], _ => rfl
  | l :: X, h => by
    have hl := h l (.head _)
    rw [List.flatten_cons, num_append, num_elements hg (fun l' hl' => h l' (.tail _ hl'))]
    unfold part
    by_cases h1 : Label g c l
    · rw [List.filter_cons_of_pos (by simpa using h1), List.map_cons, List.sum_cons,
        num_all (fun x hx => (label_iff hg hl hx c).mp h1)]
    · rw [List.filter_cons_of_neg (by simpa using h1),
        num_none (fun x hx a => h1 ((label_iff hg hl hx c).mpr a)), Nat.zero_add]

theorem up_eq : ∀ l : List Nat, up l = l.sum + l.length
  | [] => rfl
  | x :: l => by rw [up_cons, up_eq l, List.sum_cons, List.length_cons]; omega

theorem down_eq : ∀ {l : List Nat}, (∀ x ∈ l, 0 < x) → down l + l.length = l.sum
  | [], _ => rfl
  | x :: l, h => by
    have h1 := h x (.head _)
    have h2 := down_eq (l := l) (fun y hy => h y (.tail _ hy))
    rw [down_cons, List.sum_cons, List.length_cons]; omega

theorem cycle_pos {f : V → V} {X : List (List V)} (h : ∀ l ∈ X, Cycle f l) : ∀ m ∈ X.map List.length, 0 < m := by
  intro m hm
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  cases l with
  | nil => exact (h _ hl).elim
  | cons x l => exact Nat.succ_pos _

/-- The condition is necessary. -/
theorem fits_of_rooted {π : V → V} {C D : List (List V)} (hn : (C.flatten ++ D.flatten).Nodup) (hV : ∀ x, x ∈ C.flatten ∨ x ∈ D.flatten)
    (hC : ∀ l ∈ C, Cycle π l) (hD : ∀ l ∈ D, Cycle π l) {t₁ t₂ : Permutation V} (h : ∀ x, t₁ (t₂ x) = π x)
    (h₁ : Rooted (· ∈ C.flatten) t₁) (h₂ : Rooted (· ∈ C.flatten) t₂) : Fits (C.map List.length) (D.map List.length) := by
  have e : π = prod t₁ t₂ := funext fun x => (h x).symm
  subst e
  have m₁ := h₁.on hV
  obtain ⟨f, i₁, i₂, count⟩ := groups C.flatten D.flatten t₁ t₂ (C ++ D) hn m₁ (h₂.on hV)
    (by rw [List.flatten_append]) (fun l hl => (List.mem_append.mp hl).elim (hC l) (hD l))
  have inv : ∀ x, f (prod t₁ t₂ x) = f x := fun x => (i₁ _).trans (i₂ x)
  have has : ∀ {X : List (List V)}, (∀ l ∈ X, Cycle (prod t₁ t₂) l) → ∀ {l}, l ∈ X → ∃ x ∈ l, Label f (f x) l := by
    intro X hX l hl
    cases l with
    | nil => exact (hX _ hl).elim
    | cons x l => exact ⟨x, .head _, rfl⟩
  obtain ⟨K, hK, hK'⟩ := exists_dedup (C.flatten.map f)
  have inK : ∀ x, f x ∈ K := by
    intro x
    have : ∀ y, Down (· ∈ C.flatten) t₁ y → f y ∈ K := by
      intro y hy
      induction hy with
      | mark a => exact (hK' _).mpr (List.mem_map.mpr ⟨_, a, rfl⟩)
      | step _ ih => rwa [i₁] at ih
    exact this x (m₁.down x (hV x))
  have pC := parts_perm (f := f) K C hK (fun l hl => by obtain ⟨x, _, a⟩ := has hC hl; exact ⟨f x, inK x, a⟩)
  have pD := parts_perm (f := f) K D hK (fun l hl => by obtain ⟨x, _, a⟩ := has hD hl; exact ⟨f x, inK x, a⟩)
  refine ⟨K.map (fun c => ((part f C c).map List.length, (part f D c).map List.length)), ?_, ?_, ?_⟩
  · have : (K.map (fun c => ((part f C c).map List.length, (part f D c).map List.length))).map Prod.fst =
        (K.map (part f C)).map (List.map List.length) := by simp [List.map_map, Function.comp_def]
    rw [this, ← List.map_flatten]; exact pC.map _
  · have : (K.map (fun c => ((part f C c).map List.length, (part f D c).map List.length))).map Prod.snd =
        (K.map (part f D)).map (List.map List.length) := by simp [List.map_map, Function.comp_def]
    rw [this, ← List.map_flatten]; exact pD.map _
  · intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx, hxc⟩ := List.mem_map.mp ((hK' c).mp hc)
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
      have : l ∈ part f C c := mem_part.mpr ⟨hl, (label_iff inv (hC l hl) hxl c).mpr hxc⟩
      intro e
      rw [List.map_eq_nil_iff.mp e] at this; cases this
    · have k := count c
      rw [num_append, num_part, num_part, num_elements inv hC, num_elements inv hD] at k
      have u := up_eq ((part f C c).map List.length)
      have d := down_eq (l := (part f D c).map List.length) (cycle_pos (fun l hl => hD l (mem_part.mp hl).1))
      rw [List.length_map] at u d
      show up ((part f C c).map List.length) ≤ down ((part f D c).map List.length) + 2 ∧
        (up ((part f C c).map List.length) + down ((part f D c).map List.length)) % 2 = 0
      omega

/-! ### Transfer to the given permutation -/

theorem perm_map {A B : Type} {f : A → B} : ∀ (M : List B) (L : List A), (L.map f).Perm M → ∃ L', L.Perm L' ∧ L'.map f = M
  | [], L, h => ⟨L, .refl _, h.eq_nil⟩
  | m :: M, L, h => by
    obtain ⟨l, L', p, e, h'⟩ := front h
    obtain ⟨L'', p', e'⟩ := perm_map M L' h'
    exact ⟨l :: L'', p.trans (p'.cons l), by rw [List.map_cons, e, e']⟩

theorem exists_map {A B : Type} [Inhabited B] : ∀ (l : List A) (l' : List B), l.length = l'.length → l.Nodup → ∃ f : A → B, l.map f = l'
  | [], [], _, _ => ⟨fun _ => default, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: l', h, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    obtain ⟨f, hf⟩ := exists_map l l' (by simpa using h) h2
    refine ⟨fun z => if z = x then y else f z, ?_⟩
    rw [List.map_cons, ite_eq_left rfl, ← hf]
    congr 1
    refine List.map_congr_left (fun z hz => ite_eq_right (fun e : z = x => h1 (e ▸ hz)))

theorem map_lists {A B : Type} {f : A → B} : ∀ (X : List (List A)) (X' : List (List B)), X.map List.length = X'.map List.length →
    X.flatten.map f = X'.flatten → X.map (List.map f) = X'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | l :: X, l' :: X', h, h' => by
    rw [List.map_cons, List.map_cons] at h
    injection h with h1 h2
    rw [List.flatten_cons, List.flatten_cons, List.map_append] at h'
    obtain ⟨h3, h4⟩ := List.append_inj h' (by rw [List.length_map, h1])
    rw [List.map_cons, h3, map_lists X X' h2 h4]

theorem map_inj {A B : Type} {f : A → B} : ∀ {l : List A}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, h, _, _, _ => by cases h
  | a :: l, h, x, hx, y, hy, e => by
    rw [List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨y, hy', e.symm⟩) h1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd (List.mem_map.mpr ⟨x, hx', e⟩) h1
      · exact map_inj h2 x hx' y hy' e

theorem path_map {A B : Type} {f : A → A} {g : B → B} {φ : A → B} : ∀ {l : List A} {x y : A}, Path f x l y →
    Path g (φ x) (l.map φ) (φ y) → ∀ z, z = x ∨ z ∈ l → φ (f z) = g (φ z)
  | [], x, y, h, h', z, hz => by
    rcases hz with rfl | hz
    · rw [show f z = y from h, show g (φ z) = φ y from h']
    · cases hz
  | a :: l, x, y, h, h', z, hz => by
    rcases hz with rfl | hz
    · rw [h.1]; exact h'.1.symm
    · exact path_map h.2 h'.2 z (List.mem_cons.mp hz)

/-- A permutation of `V` that corresponds to a permutation of the numbers. -/
theorem pull {φ : V → Nat} {S : Nat → Prop} (hi : ∀ x y, φ x = φ y → x = y) (hS : ∀ n, S n ↔ ∃ x, φ x = n) (t : Permutation Nat)
    (h1 : ∀ n, S n → S (t n)) (h2 : ∀ n, S n → S (t.inv n)) : ∃ t' : Permutation V, ∀ x, φ (t' x) = t (φ x) := by
  have a : ∀ x, ∃ y, φ y = t (φ x) := fun x => (hS _).mp (h1 _ ((hS _).mpr ⟨x, rfl⟩))
  have b : ∀ x, ∃ y, φ y = t.inv (φ x) := fun x => (hS _).mp (h2 _ ((hS _).mpr ⟨x, rfl⟩))
  refine ⟨⟨fun x => (a x).choose, fun x => (b x).choose, ?_, ?_⟩, fun x => (a x).choose_spec⟩
  · intro x; apply hi; rw [(b _).choose_spec, (a x).choose_spec, t.inv_to]
  · intro x; apply hi; rw [(a _).choose_spec, (b x).choose_spec, t.to_inv]

theorem RootedOn.act_inv {M U : V → Prop} {t : Permutation V} (h : RootedOn M U t) {x : V} (hx : M x ∨ U x) : M (t.inv x) ∨ U (t.inv x) := by
  apply byContradiction
  intro h'
  have h1 : t (t.inv x) = t.inv x := h.fix _ (fun a => h' (.inl a)) (fun a => h' (.inr a))
  rw [t.to_inv] at h1
  rw [← h1] at h'
  exact h' hx

theorem pull_rooted {φ : V → Nat} (hi : ∀ x y, φ x = φ y → x = y) {M U : Nat → Prop} (hV : ∀ x, M (φ x) ∨ U (φ x)) {t : Permutation Nat}
    (h : RootedOn M U t) {t' : Permutation V} (ht : ∀ x, φ (t' x) = t (φ x)) : Rooted (fun x => M (φ x)) t' := by
  obtain ⟨r, r1, r2⟩ := h.root
  have reach : ∀ n, Down M t n → ∀ x, φ x = n → ∃ m, M (φ m) ∧ ∃ k, iter t' k x = m := by
    intro n hn
    induction hn with
    | mark a => exact fun x e => ⟨x, e ▸ a, 0, rfl⟩
    | step _ ih =>
      intro x e
      obtain ⟨m, h1, k, h2⟩ := ih (t' x) (by rw [ht, e])
      exact ⟨m, h1, k + 1, h2⟩
  have same : ∀ k x, r (φ (iter t' k x)) = r (φ x) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro x; show r (φ (iter t' k (t' x))) = _; rw [ih, ht, r1]
  intro x
  obtain ⟨m, h1, h2⟩ := reach _ (h.down _ (hV x)) x rfl
  refine ⟨m, ⟨h1, h2⟩, ?_⟩
  rintro m' ⟨h3, k', h4⟩
  obtain ⟨k, h2⟩ := h2
  apply hi
  rw [← r2 _ h3, ← r2 _ h1, ← h4, ← h2, same, same]

/-- **Existence of the factorization.** Let `π` be a permutation of a finite set `V`. The lists in `C` and `D` are the cycles of
`π`, and together they contain every element of `V` exactly once. The roots are the elements in the lists of `C`. Then `π` is a
product `t₁ t₂` of permutations such that every cycle of `t₁` and every cycle of `t₂` contains exactly one root, if and only if the
lengths of the cycles satisfy the condition `Fits`. -/
theorem factorization_iff (π : V → V) (C D : List (List V)) (hn : (C.flatten ++ D.flatten).Nodup)
    (hV : ∀ x, x ∈ C.flatten ∨ x ∈ D.flatten) (hC : ∀ l ∈ C, Cycle π l) (hD : ∀ l ∈ D, Cycle π l) :
    (∃ t₁ t₂ : Permutation V, (∀ x, t₁ (t₂ x) = π x) ∧ Rooted (· ∈ C.flatten) t₁ ∧ Rooted (· ∈ C.flatten) t₂) ↔
      Fits (C.map List.length) (D.map List.length) := by
  constructor
  · rintro ⟨t₁, t₂, h, h₁, h₂⟩
    exact fits_of_rooted hn hV hC hD h h₁ h₂
  · intro hf
    obtain ⟨C₀, D₀, t₁, t₂, h, p1, p2⟩ := hf.good (cycle_pos hC) (cycle_pos hD)
    obtain ⟨C₁, q1, e1⟩ := perm_map _ _ p1
    obtain ⟨D₁, q2, e2⟩ := perm_map _ _ p2
    have h := h.perm q1 q2
    have lC : C₁.flatten.length = C.flatten.length := by rw [List.length_flatten, List.length_flatten, e1]
    have lD : D₁.flatten.length = D.flatten.length := by rw [List.length_flatten, List.length_flatten, e2]
    obtain ⟨φ, hφ⟩ := exists_map (C.flatten ++ D.flatten) (C₁.flatten ++ D₁.flatten)
      (by rw [List.length_append, List.length_append, lC, lD]) hn
    rw [List.map_append] at hφ
    obtain ⟨φC, φD⟩ := List.append_inj hφ (by rw [List.length_map, lC])
    have hi : ∀ x y, φ x = φ y → x = y := by
      intro x y e
      have : ((C.flatten ++ D.flatten).map φ).Nodup := by rw [List.map_append, φC, φD]; exact h.nodup
      exact map_inj this x (List.mem_append.mpr (hV x)) y (List.mem_append.mpr (hV y)) e
    have eC := map_lists C C₁ e1.symm φC
    have eD := map_lists D D₁ e2.symm φD
    have inC : ∀ x, x ∈ C.flatten ↔ φ x ∈ C₁.flatten := by
      intro x
      rw [← φC, List.mem_map]
      exact ⟨fun a => ⟨x, a, rfl⟩, fun ⟨y, hy, e⟩ => hi _ _ e ▸ hy⟩
    have inD : ∀ x, x ∈ D.flatten ↔ φ x ∈ D₁.flatten := by
      intro x
      rw [← φD, List.mem_map]
      exact ⟨fun a => ⟨x, a, rfl⟩, fun ⟨y, hy, e⟩ => hi _ _ e ▸ hy⟩
    have hV' : ∀ x, φ x ∈ C₁.flatten ∨ φ x ∈ D₁.flatten := fun x => (hV x).imp (inC x).mp (inD x).mp
    have hS : ∀ n, (n ∈ C₁.flatten ∨ n ∈ D₁.flatten) ↔ ∃ x, φ x = n := by
      intro n
      constructor
      · rintro (a | a)
        · rw [← φC] at a; obtain ⟨x, _, e⟩ := List.mem_map.mp a; exact ⟨x, e⟩
        · rw [← φD] at a; obtain ⟨x, _, e⟩ := List.mem_map.mp a; exact ⟨x, e⟩
      · rintro ⟨x, rfl⟩; exact hV' x
    obtain ⟨s₁, hs₁⟩ := pull hi hS t₁ (fun n a => h.roots₁.act a) (fun n a => h.roots₁.act_inv a)
    obtain ⟨s₂, hs₂⟩ := pull hi hS t₂ (fun n a => h.roots₂.act a) (fun n a => h.roots₂.act_inv a)
    refine ⟨s₁, s₂, ?_, ?_, ?_⟩
    · intro x
      apply hi
      rw [hs₁, hs₂]
      have key : ∀ (X : List (List V)), (∀ l ∈ X, Cycle π l) → (∀ l ∈ X.map (List.map φ), Cycle (prod t₁ t₂) l) → x ∈ X.flatten →
          φ (π x) = prod t₁ t₂ (φ x) := by
        intro X h1 h2 hx
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
        have c1 := h1 l hl
        have c2 := h2 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
        cases l with
        | nil => cases hxl
        | cons y l => exact path_map (φ := φ) c1 c2 x (List.mem_cons.mp hxl)
      rcases hV x with a | a
      · exact (key C hC (by rw [eC]; exact h.left) a).symm
      · exact (key D hD (by rw [eD]; exact h.right) a).symm
    · have := pull_rooted hi hV' h.roots₁ hs₁
      rwa [show (fun x => φ x ∈ C₁.flatten) = (· ∈ C.flatten) from funext fun x => propext (inC x).symm] at this
    · have := pull_rooted hi hV' h.roots₂ hs₂
      rwa [show (fun x => φ x ∈ C₁.flatten) = (· ∈ C.flatten) from funext fun x => propext (inC x).symm] at this

/-! ### One cycle of roots, and a partition problem -/

theorem down_perm {l l' : List Nat} (h : l.Perm l') : down l = down l' := (h.map _).sum_nat

/-- If the roots form one cycle of length `n`, then the condition says that `n - 1` is at most the sum of all `x - 1`, and that the
two numbers have the same parity. -/
theorem fits_one (n : Nat) (b : List Nat) : Fits [n] b ↔ n ≤ down b + 1 ∧ (n + down b) % 2 = 1 := by
  constructor
  · rintro ⟨G, h1, h2, h3⟩
    have hl := h1.length_eq
    match G, h1, h2, h3, hl with
    | [], _, _, _, hl => simp at hl
    | [g], h1, h2, h3, _ =>
      obtain ⟨_, k1, k2⟩ := h3 g (.head _)
      have e1 : g.1 = [n] := by simpa using h1
      have e2 : down g.2 = down b := by have := down_perm h2; simpa using this
      rw [e1, e2] at k1 k2
      simp only [up_cons, show up [] = 0 from rfl] at k1 k2
      omega
    | g :: g' :: G, _, _, h3, hl =>
      have l1 := List.length_pos_iff.mpr (h3 g (.head _)).1
      have l2 := List.length_pos_iff.mpr (h3 g' (.tail _ (.head _))).1
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hl
      omega
  · intro ⟨h1, h2⟩
    refine ⟨[([n], b)], by simp, by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    refine ⟨by simp, ?_, ?_⟩
    · simp only [up_cons, show up [] = 0 from rfl]; omega
    · simp only [up_cons, show up [] = 0 from rfl]; omega

theorem down_append (l l' : List Nat) : down (l ++ l') = down l + down l' := by simp [down]

theorem down_succ : ∀ l : List Nat, down (l.map (· + 1)) = l.sum
  | [] => rfl
  | x :: l => by rw [List.map_cons, down_cons, down_succ l, List.sum_cons]; omega

theorem up_const {k : Nat} : ∀ l : List Nat, (∀ x ∈ l, x = k) → up l = l.length * (k + 1)
  | [], _ => by simp [up]
  | x :: l, h => by
    rw [up_cons, up_const l (fun y hy => h y (.tail _ hy)), h x (.head _), List.length_cons, Nat.succ_mul]; omega

theorem sharp {B : Nat} : ∀ G : List (List Nat × List Nat), (∀ g ∈ G, g.1 ≠ [] ∧ up g.1 ≤ down g.2 + 2 ∧ (up g.1 + down g.2) % 2 = 0) →
    (∀ x ∈ (G.map Prod.fst).flatten, x = B + 1) → G.length ≤ (G.map Prod.fst).flatten.length ∧
    (G.map Prod.fst).flatten.length * B + 2 * (G.map Prod.fst).flatten.length ≤ down (G.map Prod.snd).flatten + 2 * G.length ∧
    (down (G.map Prod.snd).flatten = (G.map Prod.fst).flatten.length * B →
      G.length = (G.map Prod.fst).flatten.length ∧ ∀ g ∈ G, down g.2 = B)
  | [], _, _ => ⟨Nat.le_refl _, by simp [down], fun _ => ⟨rfl, fun _ h => nomatch h⟩⟩
  | g :: G, h, hB => by
    obtain ⟨g1, g2, _⟩ := h g (.head _)
    obtain ⟨i1, i2, i3⟩ := sharp (B := B) G (fun g' hg' => h g' (.tail _ hg')) (fun x hx => hB x (List.mem_append_right _ hx))
    have l1 := List.length_pos_iff.mpr g1
    rw [up_const g.1 (fun x hx => hB x (List.mem_append_left _ hx))] at g2
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, down_append]
    generalize (G.map Prod.fst).flatten.length = T at i1 i2 i3
    generalize down (G.map Prod.snd).flatten = S at i2 i3
    generalize hk : g.1.length = k at l1 g2
    have e1 : k * (B + 1 + 1) = k * B + 2 * k := by rw [Nat.mul_add, Nat.mul_add]; omega
    rw [e1] at g2
    rw [Nat.add_mul]
    refine ⟨by omega, by omega, fun e => ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨j1, j2⟩ := i3 (by omega)
    refine ⟨by omega, fun g' hg' => ?_⟩
    rcases List.mem_cons.mp hg' with rfl | hg'
    · omega
    · exact j2 g' hg'

/-- If the roots form `q` cycles of length `B + 1`, and the other cycles have the lengths `x + 1` for the entries `x` of a list `r`
with sum `q * B`, then the condition says that `r` can be divided into `q` lists with sum `B`. -/
theorem fits_partition (r : List Nat) (q B : Nat) (hr : r.sum = q * B) :
    Fits (List.replicate q (B + 1)) (r.map (· + 1)) ↔
      ∃ G : List (List Nat), G.length = q ∧ G.flatten.Perm r ∧ ∀ g ∈ G, g.sum = B := by
  constructor
  · rintro ⟨G, h1, h2, h3⟩
    have hl : (G.map Prod.fst).flatten.length = q := by rw [h1.length_eq, List.length_replicate]
    obtain ⟨_, _, k⟩ := sharp (B := B) G h3 (fun x hx => List.eq_of_mem_replicate (h1.mem_iff.mp hx))
    obtain ⟨k1, k2⟩ := k (by rw [down_perm h2, down_succ, hl, hr])
    refine ⟨G.map (fun g => g.2.map (· - 1)), by rw [List.length_map, k1, hl], ?_, ?_⟩
    · have e : (G.map (fun g => g.2.map (· - 1))) = (G.map Prod.snd).map (List.map (· - 1)) := by
        rw [List.map_map]; rfl
      rw [e, ← List.map_flatten]
      have e' : (r.map (· + 1)).map (· - 1) = r := by
        rw [List.map_map]
        exact (List.map_congr_left (fun x _ => Nat.add_sub_cancel x 1)).trans (List.map_id r)
      rw [← e']; exact h2.map (· - 1)
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact k2 g' hg'
  · rintro ⟨G, h1, h2, h3⟩
    refine ⟨G.map (fun g => ([B + 1], g.map (· + 1))), ?_, ?_, ?_⟩
    · have : ∀ G : List (List Nat), ((G.map (fun g => ([B + 1], g.map (· + 1)))).map Prod.fst).flatten =
          List.replicate G.length (B + 1) := by
        intro G
        induction G with
        | nil => rfl
        | cons g G ih => rw [List.map_cons, List.map_cons, List.flatten_cons, ih]; rfl
      rw [this, h1]
    · have e : ((G.map (fun g => ([B + 1], g.map (· + 1)))).map Prod.snd) = G.map (List.map (· + 1)) := by
        rw [List.map_map]; rfl
      rw [e, ← List.map_flatten]; exact h2.map _
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      have e1 : up [B + 1] = B + 2 := by simp [up]
      have e2 := down_succ g'
      rw [h3 g' hg'] at e2
      exact ⟨by simp, by show up [B + 1] ≤ down (g'.map (· + 1)) + 2; omega,
        by show (up [B + 1] + down (g'.map (· + 1))) % 2 = 0; omega⟩

/-- Two cycles of two roots and a cycle of length three: there is no rooted factorization, although the signs and the numbers of
cycles would allow it. -/
theorem no_factorization : ¬ Fits [2, 2] [3] := by
  intro h
  obtain ⟨G, _, h2, h3⟩ := (fits_partition [2] 2 1 rfl).mp h
  obtain ⟨g, hg, h4⟩ := List.mem_flatten.mp (h2.mem_iff.mpr (.head _))
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h4
  have := h3 _ hg
  simp at this
  omega

end Factor

#print axioms Factor.factorization_iff
#print axioms Factor.fits_one
#print axioms Factor.fits_partition
#print axioms Factor.no_factorization
