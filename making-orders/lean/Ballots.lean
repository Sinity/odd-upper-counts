/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

Covering majority comparisons by few orders. Lean 4 core library only.

An order of candidates is a list without repetition. The multigraph of a list `L` of orders has an edge from `x` to
`y` if at least half of them place `x` before `y`, and a second one if all of them do. `edges L x y` is the number
of these edges.

* `no_two_nine`, `no_two_ge`: four orders of `n ≥ 9` candidates whose multigraph is not contained in that of two orders.
* `two_of_three`: for at most three orders two of them suffice.
* `no_two`: a counterexample with `K` orders for every `K ≥ 4`.
* `enough`, `general`: how many orders contain all comparisons that are made by at least `h` of `K` orders. The
  examples in `general` have `2 K! / h!` candidates, see `fall_mul`.
* `minimal`: `2 h` orders that can only be replaced by a multiple of `2 h` orders.
-/
set_option autoImplicit false
namespace Ballots

/-- Candidates are pairs: `(false, v)` is `a v` and `(true, v)` is `b v`. -/
abbrev Cand := Bool × List Nat

def push (j : Nat) (x : Cand) : Cand := (x.1, j :: x.2)

/-- `x` stands before `y` in the list `o`. -/
def Before {α : Type} (o : List α) (x y : α) : Prop := [x, y].Sublist o

instance {α : Type} [DecidableEq α] (o : List α) (x y : α) : Decidable (Before o x y) :=
  inferInstanceAs (Decidable ([x, y].Sublist o))

/-- Sequences of `d` different entries of `J`. -/
def verts : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, J => J.flatMap fun j => (verts d (J.erase j)).map (j :: ·)

/-- The entries of `J` in cyclic order after `i`. -/
def after (i : Nat) (J : List Nat) : List Nat :=
  (J.dropWhile (· != i)).tail ++ J.takeWhile (· != i)

def side (s : Bool) (d : Nat) (J : List Nat) : List Cand := (verts d J).map (s, ·)

/-- The ballot with number `i`. -/
def ballot : Nat → List Nat → Nat → List Cand
  | 0, J, i => if i ∈ J then [(true, []), (false, [])] else [(false, []), (true, [])]
  | d + 1, J, i =>
    if i ∈ J then
      (side false d (J.erase i)).map (push i) ++
        ((after i J).flatMap fun j => (ballot d (J.erase j) i).map (push j)) ++
      (side true d (J.erase i)).map (push i)
    else side false (d + 1) J ++ side true (d + 1) J

theorem ballot_out {d : Nat} {J : List Nat} {i : Nat} (h : i ∉ J) :
    ballot d J i = side false d J ++ side true d J := by
  cases d <;> simp [ballot, h, side, verts]

theorem side_succ (s : Bool) (d : Nat) (J : List Nat) :
    side s (d + 1) J = J.flatMap fun j => (side s d (J.erase j)).map (push j) := by
  simp [side, verts, List.map_flatMap, push, Function.comp_def]

theorem after_split {i : Nat} {X Y : List Nat} (h : i ∉ X) : after i (X ++ i :: Y) = Y ++ X := by
  have t : (X ++ i :: Y).takeWhile (· != i) = X := by
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro x hx; simp; rintro rfl; exact h hx
  have d : (X ++ i :: Y).dropWhile (· != i) = i :: Y := by
    rw [List.dropWhile_append_of_pos]
    · simp
    · intro x hx; simp; rintro rfl; exact h hx
  simp [after, t, d]

theorem after_perm {i : Nat} {J : List Nat} (h : i ∈ J) : J.Perm (i :: after i J) := by
  obtain ⟨X, Y, rfl, hX⟩ := List.eq_append_cons_of_mem h
  rw [after_split hX]
  exact List.perm_middle.trans (List.perm_append_comm.cons i)

theorem mem_after {i j : Nat} {J : List Nat} (h : i ∈ J) (hj : j ∈ J) (e : j ≠ i) : j ∈ after i J := by
  have := (after_perm h).mem_iff.1 hj
  simpa [e] using this

theorem sublist_flatMap {α β : Type} {f : α → List β} {l : List α} {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  obtain ⟨X, Y, rfl, -⟩ := List.eq_append_cons_of_mem h
  simp only [List.flatMap_append, List.flatMap_cons]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem before_append {α : Type} {A B : List α} {x y : α} (hx : x ∈ A) (hy : y ∈ B) :
    Before (A ++ B) x y :=
  (List.singleton_sublist.2 hx).append (List.singleton_sublist.2 hy)

theorem Before.mono {α : Type} {A B : List α} {x y : α} (h : Before A x y) (s : A.Sublist B) : Before B x y :=
  List.Sublist.trans h s

theorem before_flatMap {α β : Type} {f : α → List β} {l : List α} {a b : α} {x y : β}
    (h : Before l a b) (hx : x ∈ f a) (hy : y ∈ f b) : Before (l.flatMap f) x y := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    cases h with
    | cons _ h => exact (ih h).mono (by simp [List.flatMap_cons])
    | cons_cons _ h =>
      have : b ∈ l := List.singleton_sublist.1 h
      rw [List.flatMap_cons]
      exact before_append hx (List.mem_flatMap.2 ⟨b, this, hy⟩)

theorem perm_flatMap {α β : Type} {f g : α → List β} {l : List α} (h : ∀ a ∈ l, (f a).Perm (g a)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

theorem perm_flatMap_append {α β : Type} (f g : α → List β) (l : List α) :
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (ih.append_left _).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- Every ballot lists the same candidates. -/
theorem ballot_perm {d : Nat} {J : List Nat} (nd : J.Nodup) (i : Nat) :
    (ballot d J i).Perm (side false d J ++ side true d J) := by
  induction d generalizing J with
  | zero =>
    simp only [ballot, side, verts]
    split
    · exact List.Perm.swap _ _ _
    · exact .refl _
  | succ d ih =>
    by_cases h : i ∈ J
    · simp only [ballot, h, ite_true]
      have split : ∀ s, (side s (d + 1) J).Perm ((side s d (J.erase i)).map (push i) ++
          (after i J).flatMap fun j => (side s d (J.erase j)).map (push j)) := by
        intro s
        rw [side_succ]
        exact (after_perm h).flatMap_right _
      have mid : ((after i J).flatMap fun j => (ballot d (J.erase j) i).map (push j)).Perm
          (((after i J).flatMap fun j => (side false d (J.erase j)).map (push j)) ++
           ((after i J).flatMap fun j => (side true d (J.erase j)).map (push j))) := by
        refine (perm_flatMap fun j _ => ((ih (nd.erase j)).map (push j))).trans ?_
        simp only [List.map_append]
        exact perm_flatMap_append _ _ _
      refine ((mid.append_left _).append_right _).trans ?_
      refine List.Perm.trans ?_ ((split false).append (split true)).symm
      simp only [List.append_assoc]
      refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
      exact List.perm_append_comm
    · rw [ballot_out h]

theorem mem_ballot {d : Nat} {J : List Nat} (nd : J.Nodup) {i : Nat} {s : Bool} {v : List Nat} :
    (s, v) ∈ ballot d J i ↔ v ∈ verts d J := by
  rw [(ballot_perm nd i).mem_iff]
  cases s <;> simp [side]

/-- The part of a ballot in the block `j` is the ballot of this block. -/
theorem ballot_block {d : Nat} {J : List Nat} (nd : J.Nodup) (i : Nat) {j : Nat} (hj : j ∈ J) :
    ((ballot d (J.erase j) i).map (push j)).Sublist (ballot (d + 1) J i) := by
  by_cases h : i ∈ J
  · simp only [ballot, h, ite_true]
    by_cases e : j = i
    · subst e
      rw [ballot_out (fun m => (nd.mem_erase_iff.1 m).1 rfl), List.map_append]
      exact (List.sublist_append_left _ _).append (List.Sublist.refl _)
    · refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      exact sublist_flatMap (f := fun j => (ballot d (J.erase j) i).map (push j)) (mem_after h hj e)
  · rw [ballot_out h, ballot_out (fun m => h (List.mem_of_mem_erase m)), List.map_append, side_succ, side_succ]
    exact (sublist_flatMap (f := fun j => (side false d (J.erase j)).map (push j)) hj).append
      (sublist_flatMap (f := fun j => (side true d (J.erase j)).map (push j)) hj)

/-- `b v` stands before `a v` in every ballot whose number is not an entry of `v`. -/
theorem support {d : Nat} {J : List Nat} (nd : J.Nodup) {i : Nat} (hi : i ∈ J) {v : List Nat}
    (hv : v ∈ verts d J) (h : i ∉ v) : Before (ballot d J i) (true, v) (false, v) := by
  induction d generalizing J v with
  | zero =>
    simp only [verts, List.mem_singleton] at hv
    subst hv
    simp [ballot, hi, Before]
  | succ d ih =>
    simp only [verts, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨j, hj, w, hw, rfl⟩ := hv
    simp only [List.mem_cons, not_or] at h
    have := ih (nd.erase j) (nd.mem_erase_iff.2 ⟨h.1, hi⟩) hw h.2
    exact Before.mono (List.Sublist.map (push j) this) (ballot_block nd i hj)

/-- `k` follows `j` in the cyclic order of `J`. -/
def Next (J : List Nat) (j k : Nat) : Prop :=
  (∃ X Y, J = X ++ j :: k :: Y) ∨ ∃ Z, J = Z ++ [j] ∧ ∃ Y, J = k :: Y

theorem next_after {J : List Nat} {i j k : Nat} (h : Next J j k) (hi : i ∈ J)
    (e : j ≠ i) (f : k ≠ i) : Before (after i J) j k := by
  rcases h with ⟨X, Y, rfl⟩ | ⟨Z, hZ, Y, rfl⟩
  · by_cases m : i ∈ X
    · obtain ⟨A, B, rfl, hA⟩ := List.eq_append_cons_of_mem m
      rw [List.append_assoc, List.cons_append, after_split hA]
      refine Before.mono ?_ (List.sublist_append_left _ _)
      refine Before.mono ?_ (List.sublist_append_right _ _)
      exact ((List.nil_sublist Y).cons_cons k).cons_cons j
    · have : i ∈ Y := by
        simp only [List.mem_append, List.mem_cons] at hi
        rcases hi with h | h | h | h
        · exact absurd h m
        · exact absurd h.symm e
        · exact absurd h.symm f
        · exact h
      obtain ⟨A, B, rfl, hA⟩ := List.eq_append_cons_of_mem this
      have : X ++ j :: k :: (A ++ i :: B) = (X ++ j :: k :: A) ++ i :: B := by simp
      rw [this, after_split (by simp [m, hA, e.symm, f.symm])]
      refine Before.mono ?_ (List.sublist_append_right _ _)
      refine Before.mono ?_ (List.sublist_append_right _ _)
      exact ((List.nil_sublist A).cons_cons k).cons_cons j
  · have : i ∈ Y := by
      rcases List.mem_cons.1 hi with h | h
      · exact absurd h.symm f
      · exact h
    obtain ⟨A, B, rfl, hA⟩ := List.eq_append_cons_of_mem this
    have t : k :: (A ++ i :: B) = (k :: A) ++ i :: B := by simp
    rw [t, after_split (by simp [hA, f.symm])]
    refine before_append ?_ (by simp)
    rcases List.eq_nil_or_concat B with rfl | ⟨B, b, rfl⟩
    · have : (k :: A) ++ [i] = Z ++ [j] := by rw [← hZ]; simp
      exact absurd (List.append_inj' this rfl).2 (by simp [e.symm])
    · have : (k :: A ++ i :: B) ++ [b] = Z ++ [j] := by rw [← hZ]; simp
      have := (List.append_inj' this rfl).2
      simp at this
      simp [this]

/-- All ballots respect the comparisons between consecutive blocks. -/
theorem unanimous {d : Nat} {J : List Nat} (nd : J.Nodup) (i : Nat) {j k : Nat} (h : Next J j k)
    (hj : j ∈ J) (hk : k ∈ J) {v w : List Nat} (hv : v ∈ verts d (J.erase j)) (hw : w ∈ verts d (J.erase k)) :
    Before (ballot (d + 1) J i) (false, j :: v) (true, k :: w) := by
  have mv : ∀ s, (s, j :: v) ∈ (side s d (J.erase j)).map (push j) := by
    intro s; simp [side, push, hv]
  have mw : ∀ s, (s, k :: w) ∈ (side s d (J.erase k)).map (push k) := by
    intro s; simp [side, push, hw]
  have bv : ∀ s i, (s, j :: v) ∈ (ballot d (J.erase j) i).map (push j) := by
    intro s i; exact List.mem_map.2 ⟨(s, v), (mem_ballot (nd.erase j)).2 hv, rfl⟩
  have bw : ∀ s i, (s, k :: w) ∈ (ballot d (J.erase k) i).map (push k) := by
    intro s i; exact List.mem_map.2 ⟨(s, w), (mem_ballot (nd.erase k)).2 hw, rfl⟩
  by_cases hi : i ∈ J
  · simp only [ballot, hi, ite_true]
    by_cases f : k = i
    · subst f
      refine before_append ?_ (mw true)
      by_cases e : j = k
      · subst e; exact List.mem_append_left _ (mv false)
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨j, mem_after hi hj e, bv false k⟩)
    · refine Before.mono ?_ (List.sublist_append_left _ _)
      by_cases e : j = i
      · subst e
        exact before_append (mv false) (List.mem_flatMap.2 ⟨k, mem_after hi hk f, bw true j⟩)
      · refine Before.mono ?_ (List.sublist_append_right _ _)
        exact before_flatMap (f := fun j => (ballot d (J.erase j) i).map (push j)) (next_after h hi e f) (bv false i) (bw true i)
  · rw [ballot_out hi, side_succ, side_succ]
    exact before_append (List.mem_flatMap.2 ⟨j, hj, mv false⟩) (List.mem_flatMap.2 ⟨k, hk, mw true⟩)

theorem verts_ne {d : Nat} {J : List Nat} (h : d ≤ J.length) : ∃ v, v ∈ verts d J := by
  induction d generalizing J with
  | zero => exact ⟨[], by simp [verts]⟩
  | succ d ih =>
    cases J with
    | nil => simp at h
    | cons j J =>
      obtain ⟨v, hv⟩ := ih (J := J) (by simpa using h)
      exact ⟨j :: v, by simp [verts, hv]⟩

/-- A function that increases along a list does not decrease from the first to the last entry. -/
theorem chain (g : Nat → Nat) {Y Z : List Nat} {k l : Nat} (e : k :: Y = Z ++ [l])
    (h : ∀ X W i j, k :: Y = X ++ i :: j :: W → g i < g j) : g k ≤ g l := by
  induction Y generalizing k Z with
  | nil =>
    cases Z with
    | nil => simp at e; simp [e]
    | cons z Z => simp at e
  | cons y Y ih =>
    cases Z with
    | nil => simp at e
    | cons z Z =>
      simp only [List.cons_append, List.cons.injEq] at e
      have h1 := h [] Y k y rfl
      have h2 := ih e.2 fun X W i j t => h (k :: X) W i j (by simp [t])
      omega

/-- An order that respects the unanimous comparisons misses a block. -/
theorem missed {d : Nat} {J : List Nat} (nd : J.Nodup) (hJ : J ≠ []) (p : Cand → Nat)
    (hU : ∀ x y, (∀ i, Before (ballot (d + 1) J i) x y) → p x < p y) :
    ∃ j ∈ J, ∀ v ∈ verts d (J.erase j), ¬ p (true, j :: v) < p (false, j :: v) := by
  apply Classical.byContradiction
  intro hn
  have key : ∀ j, ∃ v, j ∈ J → v ∈ verts d (J.erase j) ∧ p (true, j :: v) < p (false, j :: v) := by
    intro j
    apply Classical.byContradiction
    intro h
    refine hn ⟨j, ?_, fun v hv lt => h ⟨v, fun _ => ⟨hv, lt⟩⟩⟩
    exact Classical.byContradiction fun hj => h ⟨[], fun t => absurd t hj⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice key
  have step : ∀ j k, j ∈ J → k ∈ J → Next J j k → p (true, j :: f j) < p (true, k :: f k) := by
    intro j k hj hk h
    have := hU _ _ fun i => unanimous nd i h hj hk (hf j hj).1 (hf k hk).1
    have := (hf j hj).2
    omega
  cases J with
  | nil => exact hJ rfl
  | cons k Y =>
    rcases List.eq_nil_or_concat (k :: Y) with h | ⟨Z, l, h⟩
    · cases h
    · rw [List.concat_eq_append] at h
      have h1 := chain (fun j => p (true, j :: f j)) h fun X W i j t =>
        step i j (by simp [t]) (by simp [t]) (Or.inl ⟨X, W, t⟩)
      have h2 := step l k (by simp [h]) (by simp) (Or.inr ⟨Z, h, Y, rfl⟩)
      omega

/-- The unanimous comparisons of a block are unanimous. -/
theorem block_unanimous {d : Nat} {J : List Nat} (nd : J.Nodup) {j : Nat} (hj : j ∈ J) {p : Cand → Nat}
    (hU : ∀ x y, (∀ i, Before (ballot (d + 1) J i) x y) → p x < p y) (x y : Cand)
    (h : ∀ i, Before (ballot d (J.erase j) i) x y) : p (push j x) < p (push j y) :=
  hU _ _ fun i => Before.mono (List.Sublist.map (push j) (h i)) (ballot_block nd i hj)

/-- More than `d` orders are needed. -/
theorem lower {d : Nat} {J : List Nat} (nd : J.Nodup) (hd : d ≤ J.length) (P : List (Cand → Nat))
    (hU : ∀ p ∈ P, ∀ x y, (∀ i, Before (ballot d J i) x y) → p x < p y)
    (hS : ∀ v ∈ verts d J, ∃ p ∈ P, p (true, v) < p (false, v)) : d < P.length := by
  induction d generalizing J P with
  | zero =>
    obtain ⟨p, hp, -⟩ := hS [] (by simp [verts])
    exact List.length_pos_of_mem hp
  | succ d ih =>
    cases P with
    | nil =>
      obtain ⟨v, hv⟩ := verts_ne hd
      obtain ⟨p, hp, -⟩ := hS v hv
      cases hp
    | cons p P =>
      obtain ⟨j, hj, miss⟩ := missed nd (by rintro rfl; simp at hd) p (hU p (by simp))
      have := ih (nd.erase j) (by rw [List.length_erase_of_mem hj]; omega) (P.map fun q => q ∘ push j) ?_ ?_
      · simpa using this
      · intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact block_unanimous nd hj (hU r (by simp [hr]))
      · intro v hv
        obtain ⟨q, hq, lt⟩ := hS (j :: v) (by simp [verts, hj, hv])
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd lt (miss v hv)
        · exact ⟨q ∘ push j, List.mem_map.2 ⟨q, hq, rfl⟩, lt⟩

/-- Double counting of the pairs of an order and a missed block. -/
theorem double_count {α : Type} (r : Nat → α → Bool) (J : List Nat) (P : List α) (h : ∀ p ∈ P, ∃ j ∈ J, r j p) :
    P.length ≤ (J.map fun j => P.countP (r j)).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have h1 := ih fun q hq => h q (by simp [hq])
    obtain ⟨j, hj, hr⟩ := h p (by simp)
    have h2 : (J.map fun j => P.countP (r j)).sum + 1 ≤ (J.map fun j => (p :: P).countP (r j)).sum := by
      clear h h1 ih
      have le : ∀ J : List Nat, (J.map fun j => P.countP (r j)).sum ≤ (J.map fun j => (p :: P).countP (r j)).sum := by
        intro J
        induction J with
        | nil => simp
        | cons k J ih =>
          have := (List.sublist_cons_self p P).countP_le (p := r k)
          simp only [List.map_cons, List.sum_cons]
          omega
      induction J with
      | nil => cases hj
      | cons k J ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hj with rfl | hj
        · have := le J
          have : (p :: P).countP (r j) = P.countP (r j) + 1 := by simp [hr]
          omega
        · have := ih hj
          have := (List.sublist_cons_self p P).countP_le (p := r k)
          omega
    simp only [List.length_cons]
    omega

theorem sum_le (m : Nat → Nat) {J : List Nat} {K N : Nat} (h : ∀ j ∈ J, m j * K ≤ N) :
    (J.map m).sum * K ≤ J.length * N := by
  induction J with
  | nil => simp
  | cons j J ih =>
    have h1 := h j (by simp)
    have h2 := ih fun k hk => h k (by simp [hk])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sum_lt (m : Nat → Nat) {J : List Nat} {K N : Nat} (h : ∀ j ∈ J, m j * K ≤ N) {k : Nat} (hk : k ∈ J)
    (lt : m k * K < N) : (J.map m).sum * K < J.length * N := by
  induction J with
  | nil => cases hk
  | cons j J ih =>
    have h1 := h j (by simp)
    have h3 : ∀ i ∈ J, m i * K ≤ N := fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rcases List.mem_cons.1 hk with rfl | hk
    · have := sum_le m h3
      omega
    · have := ih h3 hk
      omega

/-- The order `p` has `b v` before `a v` for some `v` in the block `j`. -/
def meets (d : Nat) (J : List Nat) (j : Nat) (p : Cand → Nat) : Bool :=
  (verts d (J.erase j)).any fun v => decide (p (true, j :: v) < p (false, j :: v))

def wins (P : List (Cand → Nat)) (v : List Nat) : Nat :=
  P.countP fun p => decide (p (true, v) < p (false, v))

theorem misses {d : Nat} {J : List Nat} (nd : J.Nodup) (hJ : J ≠ []) (P : List (Cand → Nat))
    (hU : ∀ p ∈ P, ∀ x y, (∀ i, Before (ballot (d + 1) J i) x y) → p x < p y) :
    P.length ≤ (J.map fun j => P.countP fun p => !meets d J j p).sum := by
  refine double_count (fun j p => !meets d J j p) J P fun p hp => ?_
  obtain ⟨j, hj, h⟩ := missed nd hJ p (hU p hp)
  refine ⟨j, hj, ?_⟩
  simpa [meets] using h

theorem split_count {d : Nat} {J : List Nat} (P : List (Cand → Nat)) (j : Nat) :
    P.length = (P.filter (meets d J j)).length + P.countP fun p => !meets d J j p := by
  have := List.length_eq_countP_add_countP (meets d J j) (l := P)
  rw [List.countP_eq_length_filter] at this
  simpa using this

theorem wins_block {d : Nat} {J : List Nat} (P : List (Cand → Nat)) {j : Nat} {v : List Nat}
    (hv : v ∈ verts d (J.erase j)) :
    wins P (j :: v) ≤ wins ((P.filter (meets d J j)).map fun q => q ∘ push j) v := by
  unfold wins
  rw [List.countP_map, List.countP_filter]
  refine List.countP_mono_left fun p _ h => ?_
  simp only [decide_eq_true_eq] at h
  have m : meets d J j p = true := List.any_eq_true.2 ⟨v, hv, by simpa using h⟩
  simp [push, h, m]

/-- Some vertex is won by at most the proportion `(K - d) / K` of the orders. -/
theorem sparse {d : Nat} {J : List Nat} (nd : J.Nodup) (hd : d ≤ J.length) (P : List (Cand → Nat))
    (hU : ∀ p ∈ P, ∀ x y, (∀ i, Before (ballot d J i) x y) → p x < p y) :
    ∃ v ∈ verts d J, wins P v * J.length ≤ P.length * (J.length - d) := by
  induction d generalizing J P with
  | zero => exact ⟨[], by simp [verts], Nat.mul_le_mul_right _ List.countP_le_length⟩
  | succ d ih =>
    have hJ : J ≠ [] := by rintro rfl; simp at hd
    have pig : ∃ j ∈ J, P.length ≤ (P.countP fun p => !meets d J j p) * J.length := by
      apply Classical.byContradiction
      intro hn
      cases J with
      | nil => exact hJ rfl
      | cons k Y =>
        have h1 : ∀ j ∈ k :: Y, (P.countP fun p => !meets d (k :: Y) j p) * (k :: Y).length ≤ P.length := by
          intro j hj
          exact Nat.le_of_lt (Nat.lt_of_not_le fun h => hn ⟨j, hj, h⟩)
        have h2 := sum_lt (fun j => P.countP fun p => !meets d (k :: Y) j p) h1 (k := k) (by simp)
          (Nat.lt_of_not_le fun h => hn ⟨k, by simp, h⟩)
        have h3 := Nat.mul_le_mul_right (k :: Y).length (misses nd hJ P hU)
        rw [Nat.mul_comm] at h3
        exact absurd h2 (Nat.not_lt.2 h3)
    obtain ⟨j, hj, hm⟩ := pig
    have hs := split_count (d := d) (J := J) P j
    obtain ⟨v, hv, hw⟩ := ih (nd.erase j) (by rw [List.length_erase_of_mem hj]; omega)
      ((P.filter (meets d J j)).map fun q => q ∘ push j) (by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact block_unanimous nd hj (hU r (List.mem_filter.1 hr).1))
    refine ⟨j :: v, by simp [verts, hj, hv], ?_⟩
    have hb := wins_block P hv
    have hc : wins ((P.filter (meets d J j)).map fun q => q ∘ push j) v ≤ (P.filter (meets d J j)).length :=
      Nat.le_trans List.countP_le_length (by simp)
    rw [List.length_erase_of_mem hj, List.length_map] at hw
    generalize (P.filter (meets d J j)).length = q at *
    generalize (P.countP fun p => !meets d J j p) = m at *
    generalize wins ((P.filter (meets d J j)).map fun q => q ∘ push j) v = c at *
    generalize P.length = N at *
    generalize wins P (j :: v) = w at *
    have hK : 1 ≤ J.length := by omega
    generalize J.length = K at *
    obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
    have e1 : L + 1 - (d + 1) = L - d := by omega
    have e2 : L + 1 - 1 = L := by omega
    rw [e1]
    rw [e2] at hw
    generalize L - d = t at *
    -- `q (L + 1) ≤ N L`
    have h1 : q * (L + 1) ≤ N * L := by
      have : N * (L + 1) = q * (L + 1) + m * (L + 1) := by rw [hs, Nat.add_mul]
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    cases L with
    | zero =>
      have : q = 0 := by simpa using h1
      omega
    | succ L =>
      have h2 : w * (L + 1 + 1) * (L + 1) ≤ N * t * (L + 1) :=
        calc w * (L + 1 + 1) * (L + 1) ≤ c * (L + 1 + 1) * (L + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
          _ = c * (L + 1) * (L + 1 + 1) := Nat.mul_right_comm _ _ _
          _ ≤ q * t * (L + 1 + 1) := Nat.mul_le_mul_right _ hw
          _ = q * (L + 1 + 1) * t := Nat.mul_right_comm _ _ _
          _ ≤ N * (L + 1) * t := Nat.mul_le_mul_right _ h1
          _ = N * t * (L + 1) := Nat.mul_right_comm _ _ _
      exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- If every vertex is won by at least the proportion `(K - d) / K` of the orders, then `K` divides their number. -/
theorem divides {d : Nat} {J : List Nat} (nd : J.Nodup) (hd : d + 1 < J.length) (P : List (Cand → Nat))
    (hU : ∀ p ∈ P, ∀ x y, (∀ i, Before (ballot (d + 1) J i) x y) → p x < p y)
    (hS : ∀ v ∈ verts (d + 1) J, P.length * (J.length - (d + 1)) ≤ wins P v * J.length) : J.length ∣ P.length := by
  have hJ : J ≠ [] := by rintro rfl; simp at hd
  have le : ∀ j ∈ J, (P.countP fun p => !meets d J j p) * J.length ≤ P.length := by
    intro j hj
    apply Classical.byContradiction
    intro hm
    have hs := split_count (d := d) (J := J) P j
    obtain ⟨v, hv, hw⟩ := sparse (nd.erase j) (d := d) (by rw [List.length_erase_of_mem hj]; omega)
      ((P.filter (meets d J j)).map fun q => q ∘ push j) (by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact block_unanimous nd hj (hU r (List.mem_filter.1 hr).1))
    have hb := wins_block P hv
    have hv' := hS (j :: v) (by simp [verts, hj, hv])
    rw [List.length_erase_of_mem hj, List.length_map] at hw
    generalize (P.filter (meets d J j)).length = q at *
    generalize (P.countP fun p => !meets d J j p) = m at *
    generalize wins ((P.filter (meets d J j)).map fun q => q ∘ push j) v = c at *
    generalize P.length = N at *
    generalize wins P (j :: v) = w at *
    generalize J.length = K at *
    obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 + 1 := ⟨K - 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, L + 1 - d = t + 1 := ⟨L - d, by omega⟩
    rw [show L + 1 + 1 - (d + 1) = t + 1 by omega] at hv'
    rw [show L + 1 + 1 - 1 - d = t + 1 by omega, show L + 1 + 1 - 1 = L + 1 by omega] at hw
    have h1 : q * (L + 1 + 1) < N * (L + 1) := by
      have : N * (L + 1 + 1) = q * (L + 1 + 1) + m * (L + 1 + 1) := by rw [hs, Nat.add_mul]
      rw [Nat.mul_add N, Nat.mul_one] at this
      omega
    have h2 : w * (L + 1 + 1) * (L + 1) < N * (t + 1) * (L + 1) :=
      calc w * (L + 1 + 1) * (L + 1) ≤ c * (L + 1 + 1) * (L + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
        _ = c * (L + 1) * (L + 1 + 1) := Nat.mul_right_comm _ _ _
        _ ≤ q * (t + 1) * (L + 1 + 1) := Nat.mul_le_mul_right _ hw
        _ = q * (L + 1 + 1) * (t + 1) := Nat.mul_right_comm _ _ _
        _ < N * (L + 1) * (t + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ = N * (t + 1) * (L + 1) := Nat.mul_right_comm _ _ _
    exact absurd (Nat.mul_le_mul_right (L + 1) hv') (Nat.not_le.2 h2)
  cases J with
  | nil => exact absurd rfl hJ
  | cons k Y =>
    have h1 := le k (by simp)
    by_cases h2 : (P.countP fun p => !meets d (k :: Y) k p) * (k :: Y).length = P.length
    · exact ⟨_, by rw [Nat.mul_comm]; exact h2.symm⟩
    · have h3 := sum_lt (fun j => P.countP fun p => !meets d (k :: Y) j p) le (k := k) (by simp)
        (Nat.lt_of_le_of_ne h1 h2)
      have h4 := Nat.mul_le_mul_right (k :: Y).length (misses nd hJ P hU)
      rw [Nat.mul_comm] at h4
      exact absurd h3 (Nat.not_lt.2 h4)

theorem mem_verts {d : Nat} {J v : List Nat} (h : v ∈ verts d J) : v.length = d := by
  induction d generalizing J v with
  | zero => simp [verts] at h; simp [h]
  | succ d ih =>
    simp only [verts, List.mem_flatMap, List.mem_map] at h
    obtain ⟨j, -, w, hw, rfl⟩ := h
    simp [ih hw]

theorem verts_nodup {d : Nat} {J : List Nat} (nd : J.Nodup) : (verts d J).Nodup := by
  induction d generalizing J with
  | zero => simp [verts]
  | succ d ih =>
    refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, ?_⟩
    · exact List.pairwise_map.2 ((ih (nd.erase j)).imp (by simp))
    · refine nd.imp ?_
      intro a b hab x hx y hy e
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
      simp at e
      exact hab e.1

theorem count_mem {I : List Nat} (nd : I.Nodup) (v : List Nat) : I.countP (fun a => decide (a ∈ v)) ≤ v.length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    have h1 : ∀ I : List Nat, I.countP (fun a => decide (a ∈ x :: v)) ≤
        I.countP (· == x) + I.countP (fun a => decide (a ∈ v)) := by
      intro I
      induction I with
      | nil => simp
      | cons a I ih =>
        simp only [List.countP_cons]
        have : (if decide (a ∈ x :: v) = true then 1 else 0) ≤
            (if (a == x) = true then 1 else 0) + (if decide (a ∈ v) = true then 1 else 0) := by
          by_cases h : a = x <;> by_cases h' : a ∈ v <;> simp [h, h']
        omega
    have h2 : I.countP (· == x) ≤ 1 := List.nodup_iff_count.1 nd x
    have := h1 I
    simp only [List.length_cons]
    omega

/-- Enough ballots have `b v` before `a v`. -/
theorem support_count {d : Nat} {J : List Nat} (nd : J.Nodup) {v : List Nat} (hv : v ∈ verts d J) :
    J.length ≤ J.countP (fun i => decide (Before (ballot d J i) (true, v) (false, v))) + d := by
  have h1 := List.length_eq_countP_add_countP (fun i => decide (i ∈ v)) (l := J)
  have h2 := count_mem nd v
  rw [mem_verts hv] at h2
  have h3 : J.countP (fun i => decide ¬ decide (i ∈ v) = true) ≤
      J.countP (fun i => decide (Before (ballot d J i) (true, v) (false, v))) := by
    refine List.countP_mono_left fun i hi h => ?_
    simp only [decide_eq_true_eq] at h
    simpa using support nd hi hv h
  omega

theorem map_idxOf {α : Type} [BEq α] [LawfulBEq α] {C : List α} (nd : C.Nodup) :
    C.map (fun x => C.idxOf x) = List.range C.length := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    have hc := List.nodup_cons.1 nd
    rw [List.length_cons, List.range_succ_eq_map, ← ih hc.2, List.map_cons, List.map_map]
    simp only [List.idxOf_cons_self, List.cons.injEq, true_and]
    refine List.map_congr_left fun x hx => ?_
    have : x ≠ c := by rintro rfl; exact hc.1 hx
    simp [List.idxOf_cons, this.symm]

theorem Before.idxOf {o : List Nat} (nd : o.Nodup) {x y : Nat} (h : Before o x y) : o.idxOf x < o.idxOf y := by
  induction o with
  | nil => cases h
  | cons c o ih =>
    have hc := List.nodup_cons.1 nd
    cases h with
    | cons _ h =>
      have hx : x ∈ o := h.subset (by simp)
      have hy : y ∈ o := h.subset (by simp)
      have ex : c ≠ x := by rintro rfl; exact hc.1 hx
      have ey : c ≠ y := by rintro rfl; exact hc.1 hy
      have := ih hc.2 h
      simp [List.idxOf_cons, ex, ey, this]
    | cons_cons _ h =>
      have hy : y ∈ o := List.singleton_sublist.1 h
      have ey : x ≠ y := by rintro rfl; exact hc.1 hy
      simp [List.idxOf_cons, ey]

/-- The candidates of the profile, and their numbers. -/
def cand (d K : Nat) : List Cand := side false d (List.range K) ++ side true d (List.range K)

def num (d K : Nat) (x : Cand) : Nat := (cand d K).idxOf x

/-- The profile of `K` ballots with candidates `0, 1, …`. -/
def profile (d K : Nat) : List (List Nat) :=
  (List.range K).map fun i => (ballot d (List.range K) i).map (num d K)

theorem cand_nodup (d K : Nat) : (cand d K).Nodup := by
  have h := verts_nodup (d := d) (List.nodup_range (n := K))
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 (h.imp (by simp)), List.pairwise_map.2 (h.imp (by simp)), ?_⟩
  intro x hx y hy e
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
  cases e

theorem profile_perm {d K : Nat} : ∀ o ∈ profile d K, o.Perm (List.range (cand d K).length) := by
  intro o ho
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ho
  have t : ((ballot d (List.range K) i).map (num d K)).Perm ((cand d K).map (num d K)) :=
    (ballot_perm (d := d) List.nodup_range i).map _
  rwa [show (cand d K).map (num d K) = List.range (cand d K).length from map_idxOf (cand_nodup d K)] at t

theorem profile_unanimous {d K : Nat} {x y : Cand}
    (h : ∀ i, Before (ballot d (List.range K) i) x y) : ∀ o ∈ profile d K, Before o (num d K x) (num d K y) := by
  intro o ho
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ho
  exact List.Sublist.map (num d K) (h i)

theorem profile_support {d K : Nat} {v : List Nat} (hv : v ∈ verts d (List.range K)) :
    K ≤ (profile d K).countP (fun o => decide (Before o (num d K (true, v)) (num d K (false, v)))) + d := by
  have h := support_count List.nodup_range hv
  rw [List.length_range] at h
  refine Nat.le_trans h (Nat.add_le_add_right ?_ d)
  rw [profile, List.countP_map]
  refine List.countP_mono_left fun i _ h => ?_
  simp only [decide_eq_true_eq] at h
  have t : Before ((ballot d (List.range K) i).map (num d K)) (num d K (true, v)) (num d K (false, v)) :=
    List.Sublist.map (num d K) h
  simpa using t

/-- The product `m (m - 1) ⋯ (m - d + 1)`. -/
def fall : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, m => m * fall d (m - 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `fall (K - h) K = K! / h!`. -/
theorem fall_mul {h K : Nat} (hK : h ≤ K) : fall (K - h) K * fact h = fact K := by
  obtain ⟨d, rfl⟩ : ∃ d, K = h + d := ⟨K - h, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [fall]
  | succ d ih =>
    have : h + (d + 1) - 1 = h + d := by omega
    rw [fall, this, Nat.mul_assoc, ih (by omega)]
    rfl

theorem verts_length (d : Nat) (J : List Nat) : (verts d J).length = fall d J.length := by
  induction d generalizing J with
  | zero => rfl
  | succ d ih =>
    rw [verts, fall, List.length_flatMap]
    have : J.map (fun j => ((verts d (J.erase j)).map (j :: ·)).length) = J.map fun _ => fall d (J.length - 1) :=
      List.map_congr_left fun j hj => by rw [List.length_map, ih, List.length_erase_of_mem hj]
    rw [this, List.map_const', List.sum_replicate_nat]

theorem cand_length (d K : Nat) : (cand d K).length = 2 * fall d K := by
  simp [cand, side, verts_length]
  omega

/-- Parts 2 and 3 of the theorem on the number of orders. For `1 ≤ h ≤ K` there are `K` ballots of `2 K! / h!`
candidates such that the following holds for every list `P` of orders that keep all unanimous comparisons.
* If each comparison made by at least `h` ballots holds in at least one order of `P`, then `P` has at least
  `K - h + 1` members.
* If `h < K` and each comparison made by at least `h` ballots holds in at least the proportion `h / K` of the
  orders of `P`, then `K` divides the length of `P`. -/
theorem general (K h : Nat) (h1 : 1 ≤ h) (hK : h ≤ K) : ∃ L : List (List Nat),
    L.length = K ∧ (∀ o ∈ L, o.Perm (List.range (2 * fall (K - h) K))) ∧
    ∀ P : List (List Nat), (∀ o ∈ P, o.Perm (List.range (2 * fall (K - h) K))) →
      (∀ x y, (∀ o ∈ L, Before o x y) → ∀ o ∈ P, Before o x y) →
      ((∀ x y, h ≤ L.countP (fun o => decide (Before o x y)) → ∃ o ∈ P, Before o x y) → K - h + 1 ≤ P.length) ∧
      (h < K → (∀ x y, h ≤ L.countP (fun o => decide (Before o x y)) →
        P.length * h ≤ P.countP (fun o => decide (Before o x y)) * K) → K ∣ P.length) := by
  rw [← cand_length]
  refine ⟨profile (K - h) K, by simp [profile], profile_perm, fun P hP hU => ⟨fun hS => ?_, fun lt hS => ?_⟩⟩
  all_goals have nd : ∀ o ∈ P, o.Nodup := fun o ho => (hP o ho).nodup_iff.2 List.nodup_range
  · have := lower (d := K - h) (J := List.range K) List.nodup_range (by simp)
      (P.map fun o x => o.idxOf (num (K - h) K x)) ?_ ?_
    · simpa [Nat.lt_iff_add_one_le] using this
    · intro p hp x y hxy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
      exact (hU _ _ (profile_unanimous hxy) o ho).idxOf (nd o ho)
    · intro v hv
      obtain ⟨o, ho, hb⟩ := hS (num (K - h) K (true, v)) (num (K - h) K (false, v))
        (by have := profile_support hv; omega)
      exact ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, hb.idxOf (nd o ho)⟩
  · obtain ⟨d, hd⟩ : ∃ d, K - h = d + 1 := ⟨K - h - 1, by omega⟩
    rw [hd] at hU hS
    have := divides (d := d) (J := List.range K) List.nodup_range (by simp; omega)
      (P.map fun o x => o.idxOf (num (d + 1) K x)) ?_ ?_
    · simpa using this
    · intro p hp x y hxy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
      exact (hU _ _ (profile_unanimous hxy) o ho).idxOf (nd o ho)
    · intro v hv
      have f := hS (num (d + 1) K (true, v)) (num (d + 1) K (false, v)) (by have := profile_support hv; omega)
      have g : P.countP (fun o => decide (Before o (num (d + 1) K (true, v)) (num (d + 1) K (false, v)))) ≤
          wins (P.map fun o x => o.idxOf (num (d + 1) K x)) v := by
        unfold wins
        rw [List.countP_map]
        refine List.countP_mono_left fun o ho hb => ?_
        simp only [decide_eq_true_eq] at hb
        simpa using hb.idxOf (nd o ho)
      rw [List.length_map, List.length_range, show K - (d + 1) = h by omega]
      exact Nat.le_trans f (Nat.mul_le_mul_right K g)

/-- Part 1 of the theorem: any `K - h + 1` of the ballots suffice. -/
theorem enough {L P : List (List Nat)} {h : Nat} (hP : P.Sublist L) (hl : L.length < P.length + h) {x y : Nat}
    (hs : h ≤ L.countP (fun o => decide (Before o x y))) : ∃ o ∈ P, Before o x y := by
  apply Classical.byContradiction
  intro hn
  have h1 : P.countP (fun o => decide ¬ decide (Before o x y) = true) = P.length :=
    List.countP_eq_length.2 fun o ho => by
      have : ¬ Before o x y := fun hb => hn ⟨o, ho, hb⟩
      simp [this]
  have h2 := hP.countP_le (p := fun o => decide ¬ decide (Before o x y) = true)
  have h3 := List.length_eq_countP_add_countP (fun o => decide (Before o x y)) (l := L)
  omega

/-- The number of edges from `x` to `y` in the multigraph of the ballots `L`. -/
def edges (L : List (List Nat)) (x y : Nat) : Nat :=
  (if L.length ≤ 2 * L.countP (fun o => decide (Before o x y)) then 1 else 0) +
    (if ∀ o ∈ L, Before o x y then 1 else 0)

theorem edges_all {L : List (List Nat)} {x y : Nat} : 2 ≤ edges L x y ↔ ∀ o ∈ L, Before o x y := by
  have : (∀ o ∈ L, Before o x y) → L.length ≤ 2 * L.countP (fun o => decide (Before o x y)) := by
    intro h
    have : L.countP (fun o => decide (Before o x y)) = L.length :=
      List.countP_eq_length.2 fun o ho => by simpa using h o ho
    omega
  unfold edges
  by_cases h : ∀ o ∈ L, Before o x y
  · refine ⟨fun _ => h, fun _ => ?_⟩
    rw [ite_eq_left (this h), ite_eq_left h]
    omega
  · refine ⟨fun t => ?_, fun t => absurd t h⟩
    rw [ite_eq_right h] at t
    split at t <;> omega

theorem edges_half {L : List (List Nat)} {x y : Nat} :
    1 ≤ edges L x y ↔ L.length ≤ 2 * L.countP (fun o => decide (Before o x y)) := by
  unfold edges
  by_cases h : L.length ≤ 2 * L.countP (fun o => decide (Before o x y))
  · refine ⟨fun _ => h, fun _ => ?_⟩
    rw [ite_eq_left h]
    omega
  · have : ¬ ∀ o ∈ L, Before o x y := by
      intro t
      have e : L.countP (fun o => decide (Before o x y)) = L.length :=
        List.countP_eq_length.2 fun o ho => by simpa using t o ho
      omega
    refine ⟨fun t => ?_, fun t => absurd t h⟩
    rw [ite_eq_right h, ite_eq_right this] at t
    omega

/-- For every `K ≥ 4` there are `K` permutations whose multigraph is not contained in the multigraph of any
two permutations. -/
theorem no_two (K : Nat) (hK : 4 ≤ K) : ∃ (n : Nat) (L : List (List Nat)),
    L.length = K ∧ (∀ o ∈ L, o.Perm (List.range n)) ∧
    ∀ p q : List Nat, p.Perm (List.range n) → q.Perm (List.range n) →
      ¬ ∀ x y, edges L x y ≤ edges [p, q] x y := by
  obtain ⟨L, hL, hp, H⟩ := general K ((K + 1) / 2) (by omega) (by omega)
  refine ⟨_, L, hL, hp, fun p q ph qh le => ?_⟩
  have := (H [p, q] (by simp [ph, qh]) fun x y h => edges_all.1 (Nat.le_trans (edges_all.2 h) (le x y))).1 ?_
  · simp at this; omega
  · intro x y h
    have h1 : 1 ≤ edges L x y := edges_half.2 (by omega)
    have h2 := edges_half.1 (Nat.le_trans h1 (le x y))
    have h3 : 0 < [p, q].countP (fun o => decide (Before o x y)) := by
      have : [p, q].length = 2 := rfl
      omega
    obtain ⟨o, ho, hb⟩ := List.countP_pos_iff.1 h3
    exact ⟨o, ho, by simpa using hb⟩

/-- For even `K ≥ 2` there are `K` permutations that cannot be replaced by fewer: if the multigraph of a list `P`
of permutations contains their multigraph, then `K` divides the length of `P`. -/
theorem minimal (h : Nat) (h1 : 1 ≤ h) : ∃ (n : Nat) (L : List (List Nat)),
    L.length = 2 * h ∧ (∀ o ∈ L, o.Perm (List.range n)) ∧
    ∀ P : List (List Nat), (∀ o ∈ P, o.Perm (List.range n)) →
      (∀ x y, edges L x y ≤ edges P x y) → 2 * h ∣ P.length := by
  obtain ⟨L, hL, hp, H⟩ := general (2 * h) h h1 (by omega)
  refine ⟨_, L, hL, hp, fun P hP le => ?_⟩
  refine (H P hP fun x y t => edges_all.1 (Nat.le_trans (edges_all.2 t) (le x y))).2 (by omega) fun x y t => ?_
  have f := edges_half.1 (Nat.le_trans (edges_half.2 (by omega)) (le x y))
  generalize P.countP (fun o => decide (Before o x y)) = c at *
  calc P.length * h ≤ 2 * c * h := Nat.mul_le_mul_right h f
    _ = c * (2 * h) := by rw [Nat.mul_comm 2 c, Nat.mul_assoc]

/-- For at most three permutations two of them suffice. -/
theorem two_of_three (L : List (List Nat)) (h0 : L ≠ []) (h3 : L.length ≤ 3) :
    ∃ p ∈ L, ∃ q ∈ L, ∀ x y, edges L x y ≤ edges [p, q] x y := by
  have main : ∀ p q, p ∈ L → q ∈ L →
      (∀ x y, L.length ≤ 2 * L.countP (fun o => decide (Before o x y)) → Before p x y ∨ Before q x y) →
      ∀ x y, edges L x y ≤ edges [p, q] x y := by
    intro p q hp hq h x y
    by_cases h2 : 2 ≤ edges L x y
    · have a := edges_all.1 h2
      have b : 2 ≤ edges [p, q] x y := edges_all.2 fun o ho => by
        rcases List.mem_cons.1 ho with rfl | ho
        · exact a _ hp
        · rw [List.mem_singleton.1 ho]; exact a _ hq
      have : edges L x y ≤ 2 := by unfold edges; split <;> (try split) <;> omega
      omega
    · by_cases h1 : 1 ≤ edges L x y
      · have a := h x y (edges_half.1 h1)
        have b : 1 ≤ edges [p, q] x y := edges_half.2 (by
          rcases a with a | a <;> simp [List.countP_cons, a] <;> omega)
        omega
      · omega
  match L, h0, h3 with
  | [o], _, _ =>
    refine ⟨o, by simp, o, by simp, main o o (by simp) (by simp) fun x y h => ?_⟩
    simp [List.countP_cons] at h
    by_cases t : Before o x y
    · exact Or.inl t
    · simp [t] at h
  | [o, r], _, _ =>
    refine ⟨o, by simp, r, by simp, main o r (by simp) (by simp) fun x y h => ?_⟩
    by_cases t : Before o x y
    · exact Or.inl t
    · by_cases u : Before r x y
      · exact Or.inr u
      · simp [t, u] at h
  | [o, r, s], _, _ =>
    refine ⟨o, by simp, r, by simp, main o r (by simp) (by simp) fun x y h => ?_⟩
    by_cases t : Before o x y
    · exact Or.inl t
    · by_cases u : Before r x y
      · exact Or.inr u
      · simp only [List.countP_cons, t, u, List.countP_nil, List.length_cons, List.length_nil] at h
        simp at h
        split at h <;> omega

/-- Four orders of nine candidates `u₁ u₂ u₃ o t v₁ v₂ v₃ c`, here numbered from 1 to 9. -/
def nine : List (List Nat) :=
  [[1,2,3,5,4,6,7,8,9], [1,4,6,9,2,7,3,5,8], [2,4,7,9,3,8,1,5,6], [3,4,8,9,1,6,2,5,7]]

theorem no_two_nine : (∀ o ∈ nine, o.Perm (List.range' 1 9)) ∧
    ∀ p q : List Nat, p.Nodup → q.Nodup → ¬ ∀ x y, edges nine x y ≤ edges [p, q] x y := by
  refine ⟨by decide, fun p q hp hq le => ?_⟩
  have all : ∀ x y, 2 ≤ edges nine x y → p.idxOf x < p.idxOf y ∧ q.idxOf x < q.idxOf y := fun x y h =>
    have a := edges_all.1 (Nat.le_trans h (le x y))
    ⟨(a p (by simp)).idxOf hp, (a q (by simp)).idxOf hq⟩
  have half : ∀ x y, 1 ≤ edges nine x y → p.idxOf x < p.idxOf y ∨ q.idxOf x < q.idxOf y := by
    intro x y h
    have a := edges_half.1 (Nat.le_trans h (le x y))
    have : 0 < [p, q].countP (fun o => decide (Before o x y)) := by
      have : [p, q].length = 2 := rfl
      omega
    obtain ⟨o, ho, hb⟩ := List.countP_pos_iff.1 this
    simp only [decide_eq_true_eq] at hb
    rcases List.mem_cons.1 ho with rfl | ho
    · exact Or.inl (hb.idxOf hp)
    · rw [List.mem_singleton.1 ho] at hb
      exact Or.inr (hb.idxOf hq)
  have r0 := all 4 9 (by decide)
  have r1 := all 4 6 (by decide)
  have r2 := all 4 7 (by decide)
  have r3 := all 4 8 (by decide)
  have r4 := all 1 6 (by decide)
  have r5 := all 2 7 (by decide)
  have r6 := all 3 8 (by decide)
  have r7 := all 1 5 (by decide)
  have r8 := all 2 5 (by decide)
  have r9 := all 3 5 (by decide)
  have a0 := half 1 4 (by decide)
  have a1 := half 6 9 (by decide)
  have a2 := half 5 8 (by decide)
  have a3 := half 9 1 (by decide)
  have a4 := half 8 1 (by decide)
  have a5 := half 2 4 (by decide)
  have a6 := half 7 9 (by decide)
  have a7 := half 5 6 (by decide)
  have a8 := half 9 2 (by decide)
  have a9 := half 6 2 (by decide)
  have a10 := half 3 4 (by decide)
  have a11 := half 8 9 (by decide)
  have a12 := half 5 7 (by decide)
  have a13 := half 9 3 (by decide)
  have a14 := half 7 3 (by decide)
  clear all half le
  omega

/-- The same with `n ≥ 9` candidates: four orders of `1, …, n` that cannot be replaced by two. -/
theorem no_two_ge (n : Nat) (hn : 9 ≤ n) : ∃ L : List (List Nat),
    L.length = 4 ∧ (∀ o ∈ L, o.Perm (List.range' 1 n)) ∧
    ∀ p q : List Nat, p.Perm (List.range' 1 n) → q.Perm (List.range' 1 n) →
      ¬ ∀ x y, edges L x y ≤ edges [p, q] x y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 9 + m := ⟨n - 9, by omega⟩
  have e : List.range' 1 (9 + m) = List.range' 1 9 ++ List.range' 10 m := by
    simpa using (List.range'_append (s := 1) (m := 9) (n := m) (step := 1)).symm
  refine ⟨nine.map (· ++ List.range' 10 m), by simp [nine], ?_, fun p q hp hq le => ?_⟩
  · intro o ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ho
    rw [e]
    exact (no_two_nine.1 r hr).append_right _
  · refine no_two_nine.2 p q (hp.nodup_iff.2 List.nodup_range') (hq.nodup_iff.2 List.nodup_range') fun x y => ?_
    refine Nat.le_trans ?_ (le x y)
    have up : ∀ o ∈ nine, Before o x y → Before (o ++ List.range' 10 m) x y := fun o _ h =>
      h.mono (List.sublist_append_left _ _)
    have cnt : nine.countP (fun o => decide (Before o x y)) ≤
        (nine.map (· ++ List.range' 10 m)).countP (fun o => decide (Before o x y)) := by
      rw [List.countP_map]
      refine List.countP_mono_left fun o ho h => ?_
      simp only [decide_eq_true_eq] at h
      simpa using up o ho h
    have len : (nine.map (· ++ List.range' 10 m)).length = nine.length := List.length_map _
    by_cases h2 : 2 ≤ edges nine x y
    · have a : 2 ≤ edges (nine.map (· ++ List.range' 10 m)) x y := edges_all.2 fun o ho => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ho
        exact up r hr (edges_all.1 h2 r hr)
      have : edges nine x y ≤ 2 := by unfold edges; split <;> (try split) <;> omega
      omega
    · by_cases h1 : 1 ≤ edges nine x y
      · have := edges_half.1 h1
        have : 1 ≤ edges (nine.map (· ++ List.range' 10 m)) x y := edges_half.2 (by omega)
        omega
      · omega

end Ballots

#print axioms Ballots.general
#print axioms Ballots.fall_mul
#print axioms Ballots.enough
#print axioms Ballots.no_two
#print axioms Ballots.two_of_three
#print axioms Ballots.minimal
#print axioms Ballots.no_two_nine
#print axioms Ballots.no_two_ge
