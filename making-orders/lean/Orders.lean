/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

All orders are realised by polynomials with coefficients 0 and 1. Lean 4 core library only.

* `poly a d x` is `a 1 * x + a 2 * x ^ 2 + ⋯ + a d * x ^ d`.
* `node T j = -(1 - 1 / T ^ (2 * j + 2))` are the numbers, with `T = 8 * N ^ 2`.
* `approx`: the values at `N` of these numbers approximate every vector of integers between `0` and `B` within `1/4`.
* `explicit`: for every permutation `r` of `0, …, N - 1` some polynomial of degree at most `T ^ (2 * N)` with
  coefficients in `{0, 1}` satisfies `p (s i) < p (s j) ↔ r i < r j` at the numbers `s i = node T i`.
* `all_orders`: the answer to the question, that such numbers exist for every `N`.
-/
namespace Orders

theorem lo (u : Rat) (h0 : 0 ≤ u) (h1 : u ≤ 1) (k : Nat) : 0 ≤ (1 - u) ^ k ∧ (1 - u) ^ k ≤ 1 ∧ 1 - k * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih
    have e : (1 - u) ^ (k + 1) = (1 - u) ^ k * (1 - u) := Rat.pow_succ ..
    generalize (1 - u) ^ k = z at *
    have k0 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    have h2 : 0 ≤ z * (1 - u) := Rat.mul_nonneg a (by grind)
    have h3 : 0 ≤ z * u := Rat.mul_nonneg a h0
    have h4 : 0 ≤ (1 - z) * u := Rat.mul_nonneg (by grind) h0
    have : ((k + 1 : Nat) : Rat) = k + 1 := by simp
    rw [e, this]
    refine ⟨h2, by grind, by grind⟩

theorem hi (u : Rat) (h0 : 0 ≤ u) (h1 : u ≤ 1) (k : Nat) : (1 - u) ^ k * (1 + k * u) ≤ 1 := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    have a := (lo u h0 h1 k).1
    have e : (1 - u) ^ (k + 1) = (1 - u) ^ k * (1 - u) := Rat.pow_succ ..
    generalize (1 - u) ^ k = z at *
    have k0 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    have : ((k + 1 : Nat) : Rat) = k + 1 := by simp
    rw [e, this]
    have h2 : 0 ≤ z * ((k + 1) * (u * u)) :=
      Rat.mul_nonneg a (Rat.mul_nonneg (by grind) (Rat.mul_nonneg h0 h0))
    grind

theorem neg_pow (u : Rat) (k : Nat) : (-(1 - u)) ^ (2 * k) = (1 - u) ^ (2 * k) ∧ (-(1 - u)) ^ (2 * k + 1) = -(1 - u) ^ (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := ih
    have e : ∀ (z : Rat) n, z ^ (n + 1) = z ^ n * z := fun z n => Rat.pow_succ ..
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h, e, e _ (2 * k + 1 + 1), e _ (2 * k + 1), e _ (2 * k + 1 + 1), e _ (2 * k + 1), b]
    constructor <;> grind

/-- The value at `x` of the polynomial that is the sum of the powers with exponents in `K`. -/
def eval (K : List Nat) (x : Rat) : Rat := (K.map fun k => x ^ k).sum

theorem eval_append (K L : List Nat) (x : Rat) : eval (K ++ L) x = eval K x + eval L x := by
  unfold eval
  induction K with
  | nil => simp; grind
  | cons k K ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih]; grind

theorem eval_near (K : List Nat) (x a ε : Rat) (h : ∀ k ∈ K, a - ε ≤ x ^ k ∧ x ^ k ≤ a + ε) :
    K.length * a - K.length * ε ≤ eval K x ∧ eval K x ≤ K.length * a + K.length * ε := by
  unfold eval
  induction K with
  | nil => simp; constructor <;> grind
  | cons k K ih =>
    have h1 := h k (by simp)
    have h2 := ih fun l hl => h l (by simp [hl])
    have : ((k :: K).length : Rat) = K.length + 1 := by simp
    simp only [List.map_cons, List.sum_cons, this]
    constructor <;> grind

/-- `|δ|` exponents of the parity given by the sign of `δ`, beginning at `T ^ (2 i + 1)`. -/
def block (T i : Nat) (δ : Int) : List Nat :=
  (List.range δ.natAbs).map fun h => T ^ (2 * i + 1) + 2 * h + if δ < 0 then 1 else 0

/-- The exponents for the values `vs`: block number `i` contributes the difference of two successive values. -/
def blocks (T : Nat) : Nat → Int → List Int → List Nat
  | _, _, [] => []
  | i, c, v :: vs => block T i (v - c) ++ blocks T (i + 1) v vs

/-- The sequence. -/
def node (T j : Nat) : Rat := -(1 - 1 / (T : Rat) ^ (2 * j + 2))

theorem unit {T : Nat} (hT : 1 ≤ T) (j : Nat) : 0 < 1 / (T : Rat) ^ (2 * j + 2) ∧ 1 / (T : Rat) ^ (2 * j + 2) ≤ 1 ∧
    (T : Rat) ^ (2 * j + 2) * (1 / (T : Rat) ^ (2 * j + 2)) = 1 := by
  have h : (1 : Rat) ≤ (T : Rat) ^ (2 * j + 2) := by
    have : 1 ≤ T ^ (2 * j + 2) := Nat.one_le_pow _ _ hT
    have : ((1 : Nat) : Rat) ≤ ((T ^ (2 * j + 2) : Nat) : Rat) := by exact_mod_cast this
    simpa using this
  generalize (T : Rat) ^ (2 * j + 2) = z at *
  have z0 : z ≠ 0 := by grind
  have e : z * (1 / z) = 1 := by grind
  have p : 0 < 1 / z := by
    apply Classical.byContradiction
    intro hn
    have : 0 ≤ z * -(1 / z) := Rat.mul_nonneg (by grind) (by grind)
    grind
  refine ⟨p, ?_, e⟩
  have : 0 ≤ (z - 1) * (1 / z) := Rat.mul_nonneg (by grind) (by grind)
  grind

/-- Small exponents: the power is close to the sign. -/
theorem early {T j k : Nat} (hT : 1 ≤ T) (hk : k ≤ 2 * T ^ (2 * j + 1)) :
    (k % 2 = 0 → 1 - 2 / (T : Rat) ≤ node T j ^ k ∧ node T j ^ k ≤ 1 + 2 / (T : Rat)) ∧
    (k % 2 = 1 → -1 - 2 / (T : Rat) ≤ node T j ^ k ∧ node T j ^ k ≤ -1 + 2 / (T : Rat)) := by
  obtain ⟨u0, u1, e⟩ := unit hT j
  unfold node
  generalize 1 / (T : Rat) ^ (2 * j + 2) = u at *
  have T0 : (1 : Rat) ≤ T := by exact_mod_cast hT
  have b : (k : Rat) * u ≤ 2 / (T : Rat) := by
    have h1 : (k : Rat) ≤ 2 * (T : Rat) ^ (2 * j + 1) := by exact_mod_cast hk
    have h2 : 0 ≤ (2 * (T : Rat) ^ (2 * j + 1) - k) * u := Rat.mul_nonneg (by grind) (by grind)
    have h3 : (T : Rat) ^ (2 * j + 2) = (T : Rat) ^ (2 * j + 1) * T := Rat.pow_succ ..
    rw [h3] at e
    have h4 : (T : Rat) ^ (2 * j + 1) * u = 1 / (T : Rat) := by grind
    have h5 : 2 / (T : Rat) = 2 * (1 / (T : Rat)) := by grind
    grind
  have p : 0 ≤ 2 / (T : Rat) := by
    have h0 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    exact Rat.le_trans (Rat.mul_nonneg h0 (by grind)) b
  have l := lo u (by grind) u1 k
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [(neg_pow u m).1]
    constructor <;> grind
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [(neg_pow u m).2]
    constructor <;> grind

/-- Large exponents: the power is close to zero. -/
theorem late {T j k : Nat} (hT : 1 ≤ T) (hk : T ^ (2 * j + 3) ≤ k) :
    0 - 2 / (T : Rat) ≤ node T j ^ k ∧ node T j ^ k ≤ 0 + 2 / (T : Rat) := by
  obtain ⟨u0, u1, e⟩ := unit hT j
  unfold node
  generalize 1 / (T : Rat) ^ (2 * j + 2) = u at *
  have T0 : (1 : Rat) ≤ T := by exact_mod_cast hT
  have b : (T : Rat) ≤ k * u := by
    have h1 : (T : Rat) ^ (2 * j + 3) ≤ k := by exact_mod_cast hk
    have h2 : 0 ≤ ((k : Rat) - (T : Rat) ^ (2 * j + 3)) * u := Rat.mul_nonneg (by grind) (by grind)
    have h3 : (T : Rat) ^ (2 * j + 3) = (T : Rat) ^ (2 * j + 2) * T := Rat.pow_succ ..
    have h4 : (T : Rat) ^ (2 * j + 2) * T * u = T := by
      rw [show (T : Rat) ^ (2 * j + 2) * T * u = (T : Rat) ^ (2 * j + 2) * u * T by grind, e, Rat.one_mul]
    rw [h3] at h2
    grind
  have l := lo u (by grind) u1 k
  have h := hi u (by grind) u1 k
  have c : (1 - u) ^ k ≤ 2 / (T : Rat) := by
    have h1 : 0 ≤ (1 - u) ^ k * (k * u - T) := Rat.mul_nonneg l.1 (by grind)
    generalize (1 - u) ^ k = z at *
    have h2 : z * T ≤ 1 := by grind
    have h3 : (2 / (T : Rat)) * T = 2 := by grind
    apply Classical.byContradiction
    intro hn
    have h4 : 0 ≤ (z - 2 / (T : Rat)) * T := Rat.mul_nonneg (by grind) (by grind)
    grind
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [(neg_pow u m).1]
    constructor <;> grind
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [(neg_pow u m).2]
    constructor <;> grind

theorem mem_block {T i k : Nat} {δ : Int} : k ∈ block T i δ ↔
    ∃ h < δ.natAbs, T ^ (2 * i + 1) + 2 * h + (if δ < 0 then 1 else 0) = k := by
  simp [block]

theorem length_block (T i : Nat) (δ : Int) : (block T i δ).length = δ.natAbs := by simp [block]

/-- The contribution of block `i` at a node `j ≥ i` is close to `δ`. -/
theorem block_early {T i j : Nat} {δ : Int} (hT : 1 ≤ T) (ev : T % 2 = 0) (ij : i ≤ j) (hδ : 2 * δ.natAbs ≤ T) :
    (δ : Rat) - δ.natAbs * (2 / (T : Rat)) ≤ eval (block T i δ) (node T j) ∧
    eval (block T i δ) (node T j) ≤ δ + δ.natAbs * (2 / (T : Rat)) := by
  have pe : T ^ (2 * i + 1) % 2 = 0 := by
    rw [Nat.pow_succ, Nat.mul_mod, ev]; simp
  have le : T ^ (2 * i + 1) ≤ T ^ (2 * j + 1) := Nat.pow_le_pow_right hT (by omega)
  have le' : T ≤ T ^ (2 * j + 1) := by
    calc T = T ^ 1 := (Nat.pow_one T).symm
      _ ≤ _ := Nat.pow_le_pow_right hT (by omega)
  have bd : ∀ k ∈ block T i δ, k ≤ 2 * T ^ (2 * j + 1) ∧ (k % 2 = if δ < 0 then 1 else 0) := by
    intro k hk
    obtain ⟨h, hh, rfl⟩ := mem_block.1 hk
    split <;> omega
  by_cases s : δ < 0
  · have := eval_near (block T i δ) (node T j) (-1) (2 / (T : Rat)) fun k hk =>
      have b := bd k hk
      (early hT b.1).2 (by simpa [s] using b.2)
    rw [length_block] at this
    have c : (δ : Rat) = -(δ.natAbs : Rat) := by
      have : δ = -(δ.natAbs : Int) := by omega
      have := congrArg (fun z : Int => (z : Rat)) this
      simpa only [Rat.intCast_neg, Rat.intCast_natCast] using this
    rw [c]
    constructor <;> grind
  · have := eval_near (block T i δ) (node T j) 1 (2 / (T : Rat)) fun k hk =>
      have b := bd k hk
      (early hT b.1).1 (by simpa [s] using b.2)
    rw [length_block] at this
    have c : (δ : Rat) = (δ.natAbs : Rat) := by
      have : δ = (δ.natAbs : Int) := by omega
      have := congrArg (fun z : Int => (z : Rat)) this
      simpa only [Rat.intCast_natCast] using this
    rw [c]
    constructor <;> grind

/-- The contribution of the blocks after `j` at node `j` is close to zero. -/
theorem blocks_late {T : Nat} (hT : 1 ≤ T) (vs : List Int) : ∀ (i : Nat) (c : Int) (j : Nat), j < i →
    -((blocks T i c vs).length * (2 / (T : Rat))) ≤ eval (blocks T i c vs) (node T j) ∧
    eval (blocks T i c vs) (node T j) ≤ (blocks T i c vs).length * (2 / (T : Rat)) := by
  intro i c j ij
  have ge : ∀ (vs : List Int) (i : Nat) (c : Int), ∀ k ∈ blocks T i c vs, T ^ (2 * i + 1) ≤ k := by
    intro vs
    induction vs with
    | nil => intro i c k hk; simp [blocks] at hk
    | cons v vs ih =>
      intro i c k hk
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨h, -, rfl⟩ := mem_block.1 hk; omega
      · exact Nat.le_trans (Nat.pow_le_pow_right hT (by omega)) (ih _ _ k hk)
  have := eval_near (blocks T i c vs) (node T j) 0 (2 / (T : Rat)) fun k hk =>
    late hT (Nat.le_trans (Nat.pow_le_pow_right hT (by omega)) (ge vs i c k hk))
  constructor <;> grind

/-- The value at node `j` is close to the value in position `j - i`. -/
theorem blocks_value {T : Nat} (hT : 1 ≤ T) (ev : T % 2 = 0) (B : Nat) (hB : 2 * B ≤ T) (vs : List Int) :
    ∀ (i : Nat) (c : Int) (j : Nat) (hj : j < vs.length), 0 ≤ c → c ≤ B → (∀ v ∈ vs, 0 ≤ v ∧ v ≤ B) →
    ((vs[j] : Int) : Rat) - c - (blocks T i c vs).length * (2 / (T : Rat)) ≤ eval (blocks T i c vs) (node T (i + j)) ∧
    eval (blocks T i c vs) (node T (i + j)) ≤ ((vs[j] : Int) : Rat) - c + (blocks T i c vs).length * (2 / (T : Rat)) := by
  induction vs with
  | nil => intro i c j hj; simp at hj
  | cons v vs ih =>
    intro i c j hj c0 cB hv
    have hv0 := hv v (by simp)
    have h1 := block_early (T := T) (i := i) (j := i + j) (δ := v - c) hT ev (by omega) (by omega)
    have h2 : (blocks T i c (v :: vs)).length = (v - c).natAbs + (blocks T (i + 1) v vs).length := by
      simp [blocks, length_block]
    have h3 : eval (blocks T i c (v :: vs)) (node T (i + j)) =
        eval (block T i (v - c)) (node T (i + j)) + eval (blocks T (i + 1) v vs) (node T (i + j)) := by
      rw [blocks, eval_append]
    have h4 : ((v - c : Int) : Rat) = v - c := by simp
    have h5 : (((v - c).natAbs + (blocks T (i + 1) v vs).length : Nat) : Rat) =
        ((v - c).natAbs : Rat) + (blocks T (i + 1) v vs).length := by simp
    rw [h2, h3, h5]
    rw [h4] at h1
    cases j with
    | zero =>
      have h6 := blocks_late hT vs (i + 1) v (i + 0) (by omega)
      simp only [List.getElem_cons_zero]
      constructor <;> grind
    | succ j =>
      have h6 := ih (i + 1) v j (by simpa using hj) hv0.1 hv0.2 fun w hw => hv w (by simp [hw])
      rw [show i + 1 + j = i + (j + 1) by omega] at h6
      simp only [List.getElem_cons_succ]
      constructor <;> grind

theorem length_blocks (T B : Nat) (vs : List Int) : ∀ (i : Nat) (c : Int), 0 ≤ c → c ≤ B → (∀ v ∈ vs, 0 ≤ v ∧ v ≤ B) →
    (blocks T i c vs).length ≤ vs.length * B := by
  induction vs with
  | nil => intro i c _ _ _; simp [blocks]
  | cons v vs ih =>
    intro i c c0 cB hv
    have hv0 := hv v (by simp)
    have := ih (i + 1) v hv0.1 hv0.2 fun w hw => hv w (by simp [hw])
    simp only [blocks, List.length_append, length_block, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The exponents are different and positive. -/
theorem blocks_nodup {T : Nat} (B : Nat) (hB : 2 * B + 2 ≤ T) (vs : List Int) :
    ∀ (i : Nat) (c : Int), 0 ≤ c → c ≤ B → (∀ v ∈ vs, 0 ≤ v ∧ v ≤ B) →
    (blocks T i c vs).Nodup ∧ ∀ k ∈ blocks T i c vs, T ^ (2 * i + 1) ≤ k := by
  induction vs with
  | nil => intro i c _ _ _; simp [blocks]
  | cons v vs ih =>
    intro i c c0 cB hv
    have hv0 := hv v (by simp)
    obtain ⟨nd, ge⟩ := ih (i + 1) v hv0.1 hv0.2 fun w hw => hv w (by simp [hw])
    have step : T ^ (2 * i + 1) + T ≤ T ^ (2 * (i + 1) + 1) := by
      have a : T ≤ T ^ (2 * i + 1) := by
        calc T = T ^ 1 := (Nat.pow_one T).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have b : T ^ (2 * i + 1) * 2 ≤ T ^ (2 * i + 1) * T := Nat.mul_le_mul_left _ (by omega)
      have c : T ^ (2 * i + 1) * T = T ^ (2 * i + 1 + 1) := (Nat.pow_succ ..).symm
      have d : T ^ (2 * i + 1 + 1) ≤ T ^ (2 * (i + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    constructor
    · refine List.nodup_append.2 ⟨?_, nd, ?_⟩
      · refine List.Pairwise.map _ ?_ List.nodup_range
        intro a b hab h
        omega
      · intro a ha b hb hab
        obtain ⟨h, hh, rfl⟩ := mem_block.1 ha
        have := ge b hb
        split at hab <;> omega
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨h, -, rfl⟩ := mem_block.1 hk; omega
      · have := ge k hk; omega

theorem blocks_le {T : Nat} (B : Nat) (hB : 2 * B + 2 ≤ T) (vs : List Int) :
    ∀ (i : Nat) (c : Int), 0 ≤ c → c ≤ B → (∀ v ∈ vs, 0 ≤ v ∧ v ≤ B) →
    ∀ k ∈ blocks T i c vs, k ≤ T ^ (2 * (i + vs.length)) := by
  induction vs with
  | nil => intro i c _ _ _ k hk; simp [blocks] at hk
  | cons v vs ih =>
    intro i c c0 cB hv k hk
    have hv0 := hv v (by simp)
    rw [List.length_cons]
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨h, hh, rfl⟩ := mem_block.1 hk
      have a : T ≤ T ^ (2 * i + 1) := by
        calc T = T ^ 1 := (Nat.pow_one T).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have b : T ^ (2 * i + 1) * 2 ≤ T ^ (2 * i + 1) * T := Nat.mul_le_mul_left _ (by omega)
      have c : T ^ (2 * i + 1) * T = T ^ (2 * i + 1 + 1) := (Nat.pow_succ ..).symm
      have d : T ^ (2 * i + 1 + 1) ≤ T ^ (2 * (i + (vs.length + 1))) := Nat.pow_le_pow_right (by omega) (by omega)
      split <;> omega
    · have := ih (i + 1) v hv0.1 hv0.2 (fun w hw => hv w (by simp [hw])) k hk
      rwa [show i + 1 + vs.length = i + (vs.length + 1) by omega] at this

/-- **Every integer vector with entries between 0 and `B` is approximated within 1/4.** -/
theorem approx (N B : Nat) (hN : 1 ≤ N) (hB : 1 ≤ B) (vs : List Int) (hl : vs.length = N) (hv : ∀ v ∈ vs, 0 ≤ v ∧ v ≤ B) :
    ∃ K : List Nat, K.Nodup ∧ (∀ k ∈ K, 1 ≤ k ∧ k ≤ (8 * (N * B)) ^ (2 * N)) ∧ ∀ (j : Nat) (hj : j < vs.length),
      ((vs[j] : Int) : Rat) - 1 / 4 ≤ eval K (node (8 * (N * B)) j) ∧ eval K (node (8 * (N * B)) j) ≤ ((vs[j] : Int) : Rat) + 1 / 4 := by
  have h1 : B ≤ N * B := Nat.le_mul_of_pos_left B hN
  obtain ⟨nd, ge⟩ := blocks_nodup (T := 8 * (N * B)) B (by omega) vs 0 0 (by omega) (by omega) hv
  have le := blocks_le (T := 8 * (N * B)) B (by omega) vs 0 0 (by omega) (by omega) hv
  rw [Nat.zero_add, hl] at le
  refine ⟨_, nd, fun k hk => ⟨Nat.le_trans (Nat.one_le_pow _ _ (by omega)) (ge k hk), le k hk⟩, fun j hj => ?_⟩
  have h := blocks_value (T := 8 * (N * B)) (by omega) (by omega) B (by omega) vs 0 0 j hj (by omega) (by omega) hv
  have len := length_blocks (8 * (N * B)) B vs 0 0 (by omega) (by omega) hv
  rw [hl] at len
  have small : ((blocks (8 * (N * B)) 0 0 vs).length : Rat) * (2 / ((8 * (N * B) : Nat) : Rat)) ≤ 1 / 4 := by
    generalize (blocks (8 * (N * B)) 0 0 vs).length = l at *
    have pos : 1 ≤ N * B := by omega
    generalize N * B = m at *
    have a : (l : Rat) ≤ m := by exact_mod_cast len
    have b : (1 : Rat) ≤ m := by exact_mod_cast pos
    have c : ((8 * m : Nat) : Rat) = 8 * m := by simp
    rw [c]
    have d : (2 / (8 * (m : Rat))) * m = 1 / 4 := by grind
    have e : 0 ≤ 2 / (8 * (m : Rat)) := by
      apply Classical.byContradiction
      intro hn
      have : 0 ≤ -(2 / (8 * (m : Rat))) * m := Rat.mul_nonneg (by grind) (by grind)
      grind
    have f : 0 ≤ ((m : Rat) - l) * (2 / (8 * (m : Rat))) := Rat.mul_nonneg (by grind) e
    grind
  rw [Nat.zero_add] at h
  have z : (((0 : Int)) : Rat) = 0 := by simp
  constructor <;> grind

theorem node_lt {T i j : Nat} (hT : 2 ≤ T) (ij : i < j) : node T j < node T i := by
  obtain ⟨a0, a1, ea⟩ := unit (T := T) (by omega) i
  obtain ⟨b0, b1, eb⟩ := unit (T := T) (by omega) j
  unfold node
  have h : ((T ^ (2 * i + 2) : Nat) : Rat) < ((T ^ (2 * j + 2) : Nat) : Rat) := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega)
  simp only [Rat.natCast_pow] at h
  generalize 1 / (T : Rat) ^ (2 * i + 2) = a at *
  generalize 1 / (T : Rat) ^ (2 * j + 2) = b at *
  generalize (T : Rat) ^ (2 * i + 2) = x at *
  generalize (T : Rat) ^ (2 * j + 2) = y at *
  have : b < a := by
    apply Classical.byContradiction
    intro hn
    have h1 : 0 ≤ (y - x) * b := Rat.mul_nonneg (by grind) (by grind)
    have h2 : 0 ≤ x * (b - a) := by
      have x0 : 0 ≤ x := by
        apply Classical.byContradiction
        intro hx
        have : 0 ≤ -x * a := Rat.mul_nonneg (by grind) (by grind)
        grind
      exact Rat.mul_nonneg x0 (by grind)
    have h3 : 0 < (y - x) * b := Rat.mul_pos (by grind) b0
    grind
  grind

/-- The polynomial `a 1 * x + a 2 * x ^ 2 + ⋯ + a d * x ^ d`. -/
def poly (a : Nat → Nat) (d : Nat) (x : Rat) : Rat := ((List.range d).map fun k => (a (k + 1) : Rat) * x ^ (k + 1)).sum

theorem eval_perm {K L : List Nat} (h : K.Perm L) (x : Rat) : eval K x = eval L x := by
  unfold eval
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap a b l => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem poly_eval (K : List Nat) (d : Nat) (nd : K.Nodup) (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ d) : ∃ a : Nat → Nat,
    (∀ k, a k = 0 ∨ a k = 1) ∧ ∀ x, poly a d x = eval K x := by
  refine ⟨fun k => if k ∈ K then 1 else 0, fun k => by
    by_cases h : k ∈ K <;> simp [h], fun x => ?_⟩
  have h1 : poly (fun k => if k ∈ K then 1 else 0) d x = eval ((List.range' 1 d).filter (· ∈ K)) x := by
    unfold poly eval
    rw [List.range'_eq_map_range]
    induction List.range d with
    | nil => simp
    | cons k R ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih, Nat.add_comm 1 k]
      by_cases hk : k + 1 ∈ K
      · simp [hk]
      · simp [hk, Rat.zero_add]
  rw [h1]
  have h2 : ((List.range' 1 d).filter (· ∈ K)).Perm K := by
    refine (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range') nd).2 fun k => ?_
    simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      have := hK k h
      exact ⟨⟨by omega, by omega⟩, h⟩
  exact eval_perm h2 x

/-- The explicit numbers. Here `r` lists the ranks, `r i` for position `i`. -/
theorem explicit (N : Nat) (r : Nat → Nat) (hr : ∀ i, i < N → r i < N)
    (inj : ∀ i j, i < N → j < N → r i = r j → i = j) :
    ∃ a : Nat → Nat, (∀ k, a k = 0 ∨ a k = 1) ∧ ∀ i j, i < N → j < N →
      (poly a ((8 * (N * N)) ^ (2 * N)) (node (8 * (N * N)) i) < poly a ((8 * (N * N)) ^ (2 * N)) (node (8 * (N * N)) j) ↔
        r i < r j) := by
  by_cases h0 : N = 0
  · subst h0
    exact ⟨fun _ => 0, by simp, by omega⟩
  obtain ⟨K, nd, ge, ap⟩ := approx N N (by omega) (by omega) ((List.range N).map fun i => (r i : Int)) (by simp) (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have := hr i (List.mem_range.1 hi)
    omega)
  obtain ⟨a, h01, e⟩ := poly_eval K _ nd ge
  refine ⟨a, h01, fun i j hi hj => ?_⟩
  rw [e, e]
  have lt : ∀ i j, i < N → j < N → r i < r j → eval K (node (8 * (N * N)) i) < eval K (node (8 * (N * N)) j) := by
    intro i j hi hj h
    have a1 := ap i (by simpa using hi)
    have a2 := ap j (by simpa using hj)
    simp only [List.getElem_map, List.getElem_range, Rat.intCast_natCast] at a1 a2
    have : (r i : Rat) + 1 ≤ r j := by exact_mod_cast h
    grind
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    by_cases e : r i = r j
    · rw [inj i j hi hj e] at h
      exact absurd h (Rat.lt_irrefl)
    · have := lt j i hj hi (by omega)
      grind
  · exact lt i j hi hj

/-- **Answer to the question.** For every `N` there are different rational numbers `s 0, …, s (N - 1)` such that every order
of these positions is the order of the values of a polynomial with coefficients 0 and 1 and constant term 0. -/
theorem all_orders (N : Nat) : ∃ s : Nat → Rat, (∀ i j, i < j → s j < s i) ∧
    ∀ r : Nat → Nat, (∀ i, i < N → r i < N) → (∀ i j, i < N → j < N → r i = r j → i = j) →
    ∃ (d : Nat) (a : Nat → Nat), (∀ k, a k = 0 ∨ a k = 1) ∧
      ∀ i j, i < N → j < N → (poly a d (s i) < poly a d (s j) ↔ r i < r j) := by
  by_cases h0 : N = 0
  · subst h0
    exact ⟨node 2, fun i j => node_lt (by omega), fun r _ _ => ⟨0, fun _ => 0, by simp, by omega⟩⟩
  have pos : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
  exact ⟨node (8 * (N * N)), fun i j => node_lt (by omega), fun r hr inj => ⟨_, explicit N r hr inj⟩⟩

end Orders

#print axioms Orders.approx
#print axioms Orders.explicit
#print axioms Orders.all_orders
