import Weights
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Far positions and cuts under the weight of `weight_two`. Both numbers are
sums along a chain with two states, given by the last gap. -/
namespace JointDescents
open Finset
open scoped goldenRatio
variable {n : ℕ}

/-- Sum over the masks of the first k gaps with weight 2 per far position. The
arguments are the numbers of far positions and of cuts. The second function is
used if the last gap is no cut. -/
noncomputable def walk : ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ) → ℝ
  | 0, a, _ => a 0 0
  | k+1, a, b => walk k (fun f c => b f c + a f (c+1)) (fun f c => 2 * b (f+1) c + a f (c+1))

open scoped Classical in
lemma walk_masks (k : ℕ) (hk : k < n) (a b : ℕ → ℕ → ℝ) :
    ∑ S ∈ (firstGaps n k).powerset, (2:ℝ)^(far S 2 k).card *
      (if quiet S k 1 then b (far S 2 k).card S.card else a (far S 2 k).card S.card) =
        walk k a b := by
  induction k generalizing a b with
  | zero =>
    have e : firstGaps n 0 = ∅ := by simp [firstGaps]
    have f : (far (∅ : Finset (Fin n)) 2 0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro p _ ⟨a,b,_⟩
      omega
    have q : ¬ quiet (∅ : Finset (Fin n)) 0 1 := fun h => by simpa using h.1
    simp [e,f,q,walk]
  | succ k ih =>
    rw [far_step 2 2 k (by omega) hk,walk,← ih (by omega)]
    apply sum_congr rfl
    intro S hS
    have s := mem_powerset.mp hS
    have h1 : quiet S (k+1) 1 := (quiet_skip S k 0 s).mpr (quiet_zero S k)
    have h2 := quiet_cut S k 0 (by omega)
    rw [Nat.zero_add] at h2
    have out : (⟨k,by omega⟩ : Fin n) ∉ S := fun h => by
      have := (mem_filter.mp (s h)).2
      simp at this
    rw [far_skip S 2 k (by omega) hk s,far_cut S 2 k (by omega) hk,card_insert_of_notMem out]
    simp only [show (2-1:ℕ) = 1 from rfl]
    by_cases h : quiet S k 1
    · simp only [h,h1,h2,ite_true,ite_false]
    · simp only [h,h1,h2,ite_true,ite_false,Nat.add_zero,one_mul]

lemma walk_add (k : ℕ) (a b a' b' : ℕ → ℕ → ℝ) :
    walk k (fun f c => a f c + a' f c) (fun f c => b f c + b' f c) =
      walk k a b + walk k a' b' := by
  induction k generalizing a b a' b' with
  | zero => rfl
  | succ k ih =>
    simp only [walk]
    rw [← ih]
    congr 1 <;> funext f c <;> ring

lemma walk_mul (k : ℕ) (r : ℝ) (a b : ℕ → ℕ → ℝ) :
    walk k (fun f c => r * a f c) (fun f c => r * b f c) = r * walk k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [walk]
    rw [← ih]
    congr 1 <;> funext f c <;> ring

lemma walk_mono (k : ℕ) {a b a' b' : ℕ → ℕ → ℝ} (h : ∀ f c, a f c ≤ a' f c)
    (g : ∀ f c, b f c ≤ b' f c) : walk k a b ≤ walk k a' b' := by
  induction k generalizing a b a' b' with
  | zero => exact h 0 0
  | succ k ih =>
    apply ih
    · exact fun f c => add_le_add (g f c) (h f (c+1))
    · exact fun f c => add_le_add (mul_le_mul_of_nonneg_left (g (f+1) c) (by norm_num)) (h f (c+1))

lemma walk_congr (k : ℕ) {a b a' b' : ℕ → ℕ → ℝ} (h : ∀ f c, a f c = a' f c)
    (g : ∀ f c, b f c = b' f c) : walk k a b = walk k a' b' := by
  rw [funext fun f => funext (h f),funext fun f => funext (g f)]

lemma walk_weight (k : ℕ) : walk k (fun _ _ => 1) (fun _ _ => φ) = φ^(2*k) := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,walk_congr k (a' := fun _ _ => φ^2 * 1) (b' := fun _ _ => φ^2 * φ) ?_ ?_,walk_mul,ih]
    · ring
    · intro f c; linear_combination -sq
    · intro f c; linear_combination -(φ+1) * sq

/-- The total weight of all masks. -/
theorem total_two (n : ℕ) (hn : 0 < n) :
    ∑ S ∈ (board n).powerset, (2:ℝ)^(far S 2 (n-1)).card ≤ φ^(2*(n-1)) := by
  classical
  rw [board_first,← walk_weight (n-1),← walk_masks (n := n) (n-1) (by omega)]
  refine sum_le_sum fun S _ => le_mul_of_one_le_right (by positivity) ?_
  split_ifs
  · exact Real.one_lt_goldenRatio.le
  · exact le_rfl

/-- The density of cuts under this weight. Far positions have twice this density. -/
noncomputable def density : ℝ := 1/(φ+2)

lemma density_eq : density * (φ+2) = 1 := by
  have := Real.goldenRatio_pos
  exact div_mul_cancel₀ 1 (by positivity)

lemma golden_bounds : 1.618 < φ ∧ φ < 1.6181 := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have p := Real.one_lt_goldenRatio
  constructor <;> nlinarith

lemma density_bounds : 0.2763 < density ∧ density < 0.2764 := by
  have h := density_eq
  obtain ⟨a,b⟩ := golden_bounds
  constructor <;> nlinarith

/-- Mean of x·far + y·cuts per gap, and the correction after a gap without a cut. -/
noncomputable def mean (x y : ℝ) : ℝ := density * (2*x+y)
noncomputable def jump (x y : ℝ) : ℝ := 2*density*φ*x + (density*φ-φ+1)*y

/-- The centred sums. The corrections make their weighted average vanish. -/
noncomputable def low (x y : ℝ) (k f c : ℕ) : ℝ := x*f + y*c - mean x y * k
noncomputable def high (x y : ℝ) (k f c : ℕ) : ℝ := low x y k f c + jump x y

lemma low_cut (x y : ℝ) (k f c : ℕ) : low x y (k+1) f (c+1) = low x y k f c + (y - mean x y) := by
  simp only [low]; push_cast; ring

lemma high_skip (x y : ℝ) (k f c : ℕ) :
    high x y (k+1) f c = low x y k f c + (jump x y - mean x y) := by
  simp only [high,low]; push_cast; ring

lemma high_far (x y : ℝ) (k f c : ℕ) :
    high x y (k+1) (f+1) c = high x y k f c + (x - mean x y) := by
  simp only [high,low]; push_cast; ring

lemma low_high (x y : ℝ) (k f c : ℕ) : low x y k f c = high x y k f c - jump x y := by
  simp only [high]; ring

/-- First moment. -/
lemma walk_first (x y : ℝ) (k : ℕ) :
    walk k (low x y k) (fun f c => φ * high x y k f c) = 0 := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have d := density_eq
  induction k with
  | zero => simp [walk,low]
  | succ k ih =>
    rw [walk,walk_congr k (a' := fun f c => φ^2 * low x y k f c)
      (b' := fun f c => φ^2 * (φ * high x y k f c)) ?_ ?_,walk_mul,ih,mul_zero]
    · intro f c
      rw [low_cut,high_skip,jump,mean]
      linear_combination (-low x y k f c + 2*density*x + density*y - y) * sq
    · intro f c
      rw [low_cut,high_far,low_high,jump,mean]
      linear_combination (-(φ+1) * high x y k f c + (2*x+y)*density) * sq - (2*x+y)*φ * d

/-- Second moment. -/
lemma walk_second (x y : ℝ) (hN : φ*(jump x y - mean x y)^2 + (y - mean x y)^2 ≤ φ^2)
    (hQ : 2*φ*(x - mean x y)^2 + (y - jump x y - mean x y)^2 ≤ φ^2*φ) (k : ℕ) :
    walk k (fun f c => low x y k f c ^ 2) (fun f c => φ * high x y k f c ^ 2) ≤ k * φ^(2*k) := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have d := density_eq
  induction k with
  | zero => simp [walk,low]
  | succ k ih =>
    rw [walk]
    refine (walk_mono k (a' := fun f c => φ^2 * low x y k f c ^ 2 + φ^2 * 1)
      (b' := fun f c => φ^2 * (φ * high x y k f c ^ 2) + φ^2 * φ) ?_ ?_).trans ?_
    · intro f c
      rw [low_cut,high_skip]
      have e : φ * (low x y k f c + (jump x y - mean x y))^2 + (low x y k f c + (y - mean x y))^2 =
          φ^2 * low x y k f c ^ 2 + (φ*(jump x y - mean x y)^2 + (y - mean x y)^2) := by
        rw [jump,mean]
        linear_combination (-low x y k f c ^ 2 +
          2*low x y k f c * (2*density*x + density*y - y)) * sq
      rw [e]
      linarith
    · intro f c
      rw [low_cut,high_far,low_high]
      have e : 2 * (φ * (high x y k f c + (x - mean x y))^2) +
          (high x y k f c - jump x y + (y - mean x y))^2 =
          φ^2 * (φ * high x y k f c ^ 2) +
            (2*φ*(x - mean x y)^2 + (y - jump x y - mean x y)^2) := by
        rw [jump,mean]
        linear_combination (-(φ+1) * high x y k f c ^ 2 +
          2*high x y k f c * ((2*x+y)*density)) * sq - 2*high x y k f c * ((2*x+y)*φ) * d
      rw [e]
      linarith
    · rw [walk_add,walk_mul,walk_mul,walk_weight]
      have p : 0 < φ^2 := by have := Real.goldenRatio_pos; positivity
      have := mul_le_mul_of_nonneg_left ih p.le
      calc
        _ ≤ φ^2 * (k * φ^(2*k)) + φ^2 * φ^(2*k) := by linarith
        _ = _ := by push_cast; ring

/-- The part of a first moment that belongs to the other eigenvalue φ⁻² = 2 − φ. -/
lemma walk_other (x y K : ℝ) (hK : 0 ≤ K)
    (hN : |φ*(y - mean x y) - (jump x y - mean x y)| ≤ K)
    (hQ : |φ*(y - jump x y - mean x y) - 2*(x - mean x y)| ≤ K*φ) (k : ℕ) :
    |walk k (fun f c => φ * low x y k f c) (fun f c => -high x y k f c)| ≤ K * φ^(2*k) := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  obtain ⟨g1,g2⟩ := golden_bounds
  induction k with
  | zero => simp [walk,low,hK]
  | succ k ih =>
    let u := φ*(y - mean x y) - (jump x y - mean x y)
    let v := φ*(y - jump x y - mean x y) - 2*(x - mean x y)
    have step : walk (k+1) (fun f c => φ * low x y (k+1) f c) (fun f c => -high x y (k+1) f c) =
        (2-φ) * walk k (fun f c => φ * low x y k f c) (fun f c => -high x y k f c) +
          walk k (fun _ _ => u) (fun _ _ => v) := by
      rw [walk,← walk_mul,← walk_add]
      apply walk_congr
      · intro f c
        rw [low_cut,high_skip]
        simp only [u]
        linear_combination low x y k f c * sq
      · intro f c
        rw [low_cut,high_far,low_high]
        simp only [v]
        ring
    have small : |walk k (fun _ _ => u) (fun _ _ => v)| ≤ K * φ^(2*k) := by
      rw [← walk_weight,← walk_mul]
      obtain ⟨a1,a2⟩ := abs_le.mp hN
      obtain ⟨b1,b2⟩ := abs_le.mp hQ
      refine abs_le.mpr ⟨?_,walk_mono k (fun _ _ => by simpa [u] using a2) (fun _ _ => b2)⟩
      rw [neg_eq_neg_one_mul,← walk_mul]
      refine walk_mono k (fun _ _ => ?_) (fun _ _ => ?_)
      · simp only [u]; linarith
      · simp only [v]; linarith
    rw [step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by linarith : (0:ℝ) < 2-φ)]
    have p : 0 ≤ K * φ^(2*k) := by
      have := Real.goldenRatio_pos
      positivity
    calc
      _ ≤ (2-φ) * (K * φ^(2*k)) + K * φ^(2*k) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) small
      _ = (3-φ) * (K * φ^(2*k)) := by ring
      _ ≤ φ^2 * (K * φ^(2*k)) := mul_le_mul_of_nonneg_right (by nlinarith) p
      _ = _ := by ring

/-- Unweighted end states in terms of the two eigenvectors (1, φ) and (φ, −1). -/
lemma walk_split (k : ℕ) (a b : ℕ → ℕ → ℝ) : walk k a b =
    density*(φ+1) * walk k a (fun f c => φ * b f c) +
      density*(φ-1) * walk k (fun f c => φ * a f c) (fun f c => -b f c) := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have d := density_eq
  rw [← walk_mul,← walk_mul,← walk_add]
  apply walk_congr
  · intro f c; linear_combination -a f c * d - a f c * density * sq
  · intro f c; linear_combination -b f c * d - b f c * density * sq

end JointDescents

/-! The weighted sum that gives the second term of the deficit. -/
namespace JointDescents
open Finset
open scoped goldenRatio
variable {n : ℕ}

lemma jump_values : mean 1 0 = 2*density ∧ mean 1 2 = 4*density ∧
    jump 1 0 = 2*density*φ ∧ jump 1 2 = 4*density*φ-2*φ+2 := by
  simp only [mean,jump]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

lemma jump_bounds : 0.55 < mean 1 0 ∧ mean 1 0 < 0.56 ∧ 1.10 < mean 1 2 ∧ mean 1 2 < 1.11 ∧
    0.89 < jump 1 0 ∧ jump 1 0 < 0.9 ∧ 0.55 < jump 1 2 ∧ jump 1 2 < 0.56 := by
  obtain ⟨a,b,c,d⟩ := jump_values
  obtain ⟨p,q⟩ := golden_bounds
  obtain ⟨r,s⟩ := density_bounds
  rw [a,b,c,d]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

/-- Second moments of the two centred sums. -/
lemma spread (k : ℕ) :
    walk k (fun f c => low 1 0 k f c ^ 2) (fun f c => φ * high 1 0 k f c ^ 2) ≤ k * φ^(2*k) ∧
    walk k (fun f c => low 1 2 k f c ^ 2) (fun f c => φ * high 1 2 k f c ^ 2) ≤ k * φ^(2*k) := by
  obtain ⟨a1,a2,b1,b2,c1,c2,d1,d2⟩ := jump_bounds
  obtain ⟨p,q⟩ := golden_bounds
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have square (x l : ℝ) (h : -l ≤ x) (g : x ≤ l) : x^2 ≤ l^2 := sq_le_sq' h g
  constructor <;> apply walk_second <;> rw [sq]
  · have h1 := square (jump 1 0 - mean 1 0) 0.36 (by linarith) (by linarith)
    have h2 := square (0 - mean 1 0) 0.57 (by linarith) (by linarith)
    nlinarith
  · have h1 := square (1 - mean 1 0) 0.46 (by linarith) (by linarith)
    have h2 := square (0 - jump 1 0 - mean 1 0) 1.47 (by linarith) (by linarith)
    nlinarith
  · have h1 := square (jump 1 2 - mean 1 2) 0.57 (by linarith) (by linarith)
    have h2 := square (2 - mean 1 2) 0.91 (by linarith) (by linarith)
    nlinarith
  · have h1 := square (1 - mean 1 2) 0.12 (by linarith) (by linarith)
    have h2 := square (2 - jump 1 2 - mean 1 2) 0.36 (by linarith) (by linarith)
    nlinarith

/-- First moments of the two centred sums. -/
lemma centre (k : ℕ) : |walk k (low 1 0 k) (high 1 0 k)| ≤ φ^(2*k) ∧
    |walk k (low 1 2 k) (high 1 2 k)| ≤ φ^(2*k) := by
  obtain ⟨a1,a2,b1,b2,c1,c2,d1,d2⟩ := jump_bounds
  obtain ⟨p,q⟩ := golden_bounds
  obtain ⟨r,s⟩ := density_bounds
  have pos : 0 < φ^(2*k) := by have := Real.goldenRatio_pos; positivity
  have fit (x : ℝ) (h : |x| ≤ 3 * φ^(2*k)) : |density*(φ-1) * x| ≤ φ^(2*k) := by
    have e : 0 ≤ density*(φ-1) := by nlinarith
    have g : density*(φ-1) ≤ 1/3 := by nlinarith
    rw [abs_mul,abs_of_nonneg e]
    calc
      _ ≤ 1/3 * (3 * φ^(2*k)) := mul_le_mul g h (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  constructor
  · rw [walk_split,walk_first,mul_zero,zero_add]
    apply fit
    apply walk_other _ _ _ (by norm_num) <;> rw [abs_le] <;> constructor <;> nlinarith
  · rw [walk_split,walk_first,mul_zero,zero_add]
    apply fit
    apply walk_other _ _ _ (by norm_num) <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Total weight without a correction for the last gap. -/
lemma walk_one (k : ℕ) :
    |walk k (fun _ _ => 1) (fun _ _ => 1) - density*(φ+1) * φ^(2*k)| ≤ 1 := by
  obtain ⟨p,q⟩ := golden_bounds
  obtain ⟨r,s⟩ := density_bounds
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have other : |walk k (fun _ _ => φ) (fun _ _ => -1)| ≤ φ := by
    induction k with
    | zero => simp [walk,abs_of_pos Real.goldenRatio_pos]
    | succ k ih =>
      rw [walk,walk_congr k (a' := fun _ _ => (2-φ) * φ) (b' := fun _ _ => (2-φ) * -1) ?_ ?_,
        walk_mul,abs_mul,abs_of_pos (by linarith : (0:ℝ) < 2-φ)]
      · nlinarith [abs_nonneg (walk k (fun _ _ => φ) (fun _ _ => -1))]
      · intro f c; linear_combination sq
      · intro f c; ring
  have e := walk_split k (fun _ _ => 1) (fun _ _ => 1)
  simp only [mul_one] at e
  rw [walk_weight] at e
  rw [e,add_sub_cancel_left,abs_mul,abs_of_nonneg (by nlinarith)]
  have g : density*(φ-1) ≤ 1/3 := by nlinarith
  calc
    _ ≤ 1/3 * φ := mul_le_mul g other (abs_nonneg _) (by norm_num)
    _ ≤ 1 := by linarith

/-- Expansion of u f² around the means. -/
lemma cubic_point (k f u z w s t a b : ℝ) (hk : 0 ≤ k) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b)
    (b1 : b ≤ 1) (hf : f = a*k+z+s) (hu : u = b*k+w+t) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (u0 : 0 ≤ u) (u1 : u ≤ k+1) :
    |u*f^2 - b*a^2*k^3 - k^2*(a^2*w+2*a*b*z)| ≤ 3*k^2 + (k+1)*(6*z^2+2*w^2+8) := by
  obtain ⟨s1,s2⟩ := abs_le.mp hs
  obtain ⟨t1,t2⟩ := abs_le.mp ht
  let X := z+s
  let Y := w+t
  have e : u*f^2 - b*a^2*k^3 - k^2*(a^2*w+2*a*b*z) =
      k^2*(a^2*t+2*a*b*s) + 2*a*k*X*Y + b*k*X^2 + Y*X^2 := by
    rw [hf,hu]; simp only [X,Y]; ring
  have bk : b*k ≤ k := mul_le_of_le_one_left hk b1
  have bk0 : 0 ≤ b*k := mul_nonneg b0 hk
  have hY : |Y| ≤ k+1 := by
    have : Y = u - b*k := by rw [hu]; simp only [Y]; ring
    rw [this]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |k^2*(a^2*t+2*a*b*s)| ≤ 3*k^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg k),mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg k)
    have a2 : a^2 ≤ 1 := by nlinarith
    have ab : a*b ≤ 1 := by nlinarith
    have ab0 : 0 ≤ a*b := mul_nonneg a0 b0
    refine (abs_add_le _ _).trans ?_
    have x1 : |a^2*t| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
      exact (mul_le_mul a2 ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    have x2 : |2*a*b*s| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (by nlinarith)]
      nlinarith [abs_nonneg s]
    linarith
  have h2 : |2*a*k*X*Y| ≤ k*(X^2+Y^2) := by
    have : |2*a*k*X*Y| = a*k*(2 * |X| * |Y|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*a*k by positivity)]
      ring
    rw [this]
    have ak : a*k ≤ k := mul_le_of_le_one_left hk a1
    have two : 2 * |X| * |Y| ≤ X^2+Y^2 := by
      nlinarith [sq_nonneg (|X|-|Y|),sq_abs X,sq_abs Y]
    exact mul_le_mul ak two (by positivity) hk
  have h3 : |b*k*X^2| ≤ k*X^2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right bk (sq_nonneg X)
  have h4 : |Y*X^2| ≤ (k+1)*X^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg X)]
    exact mul_le_mul_of_nonneg_right hY (sq_nonneg X)
  have hX2 : X^2 ≤ 2*z^2+2 := by simp only [X]; nlinarith [sq_nonneg (z-s)]
  have hY2 : Y^2 ≤ 2*w^2+2 := by simp only [Y]; nlinarith [sq_nonneg (w-t)]
  rw [e]
  have tri := (abs_add_le (k^2*(a^2*t+2*a*b*s) + 2*a*k*X*Y + b*k*X^2) (Y*X^2)).trans
    (add_le_add ((abs_add_le (k^2*(a^2*t+2*a*b*s) + 2*a*k*X*Y) (b*k*X^2)).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have m1 := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ 3*k+1 by linarith)
  have m2 := mul_le_mul_of_nonneg_left hY2 hk
  nlinarith [sq_nonneg z,sq_nonneg w]

open scoped Classical in
/-- Centred sums z and w of far positions and of parts, with their moments. -/
lemma centred (m : ℕ) : ∃ z w : Finset (Fin (m+1)) → ℝ,
    |∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card * z Y| ≤ φ^(2*m) ∧
    |∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card * w Y| ≤ φ^(2*m) ∧
    ∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card * z Y^2 ≤ m * φ^(2*m) ∧
    ∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card * w Y^2 ≤ m * φ^(2*m) ∧
    ∀ Y ∈ (board (m+1)).powerset,
      |(2*(Y.card+1) - conjugate Y 2 : ℝ) * ((far Y 2 m).card:ℝ)^2 -
        (4*density-1)*(2*density)^2*m^3 -
        m^2*((2*density)^2*w Y + 2*(2*density)*(4*density-1)*z Y)| ≤
      3*m^2 + (m+1)*(6*z Y^2+2*w Y^2+8) := by
  have em : m+1-1 = m := Nat.add_sub_cancel m 1
  obtain ⟨a1,a2,b1,b2,c1,c2,d1,d2⟩ := jump_bounds
  obtain ⟨v1,v2,v3,v4⟩ := jump_values
  obtain ⟨p,q⟩ := golden_bounds
  obtain ⟨r,s⟩ := density_bounds
  have hP : (board (m+1)).powerset = (firstGaps (m+1) m).powerset := by simp only [board_first,em]
  refine ⟨fun Y => if quiet Y m 1 then high 1 0 m (far Y 2 m).card Y.card
      else low 1 0 m (far Y 2 m).card Y.card,
    fun Y => if quiet Y m 1 then high 1 2 m (far Y 2 m).card Y.card
      else low 1 2 m (far Y 2 m).card Y.card,?_,?_,?_,?_,?_⟩
  · rw [hP,walk_masks m (by omega)]; exact (centre m).1
  · rw [hP,walk_masks m (by omega)]; exact (centre m).2
  · refine le_trans ?_ (spread m).1
    rw [← walk_masks m (by omega : m < m+1),← hP]
    refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only
    split_ifs
    · nlinarith [sq_nonneg (high 1 0 m (far Y 2 m).card Y.card)]
    · exact le_rfl
  · refine le_trans ?_ (spread m).2
    rw [← walk_masks m (by omega : m < m+1),← hP]
    refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only
    split_ifs
    · nlinarith [sq_nonneg (high 1 2 m (far Y 2 m).card Y.card)]
    · exact le_rfl
  · intro Y hY
    have hy := mem_powerset.mp hY
    have total := capped Y 2
    rw [em] at total
    obtain ⟨lo,hi⟩ := single_range (Nat.succ_pos m) hy
    have size : (conjugate Y 2:ℝ) + (far Y 2 m).card = m+1 := by exact_mod_cast total
    have lo' : (Y.card:ℝ)+1 ≤ conjugate Y 2 := by exact_mod_cast lo
    have hi' : (conjugate Y 2:ℝ) ≤ 2*(Y.card+1) := by exact_mod_cast hi
    have f0 : (0:ℝ) ≤ (far Y 2 m).card := Nat.cast_nonneg _
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    let i : ℝ := if quiet Y m 1 then 1 else 0
    have hz : (if quiet Y m 1 then high 1 0 m (far Y 2 m).card Y.card
        else low 1 0 m (far Y 2 m).card Y.card) =
        (far Y 2 m).card - 2*density*m + i*jump 1 0 := by
      simp only [i,high,low,v1]
      split_ifs <;> ring
    have hw : (if quiet Y m 1 then high 1 2 m (far Y 2 m).card Y.card
        else low 1 2 m (far Y 2 m).card Y.card) =
        (far Y 2 m).card + 2*Y.card - 4*density*m + i*jump 1 2 := by
      simp only [i,high,low,v2]
      split_ifs <;> ring
    have i01 : i = 0 ∨ i = 1 := by simp only [i]; split_ifs <;> simp
    dsimp only
    rw [hz,hw]
    apply cubic_point (m:ℝ) (far Y 2 m).card (2*(Y.card+1) - conjugate Y 2) _ _
      (-(i*jump 1 0)) (1-i*jump 1 2) (2*density) (4*density-1) m0
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    · linarith
    · rcases i01 with e|e <;> rw [e,abs_le] <;> constructor <;> linarith
    · rcases i01 with e|e <;> rw [e,abs_le] <;> constructor <;> linarith
    · linarith
    · linarith

/-- The constant of the cubic term. -/
noncomputable def cubicRate : ℝ := (4*density-1)*(2*density)^2*(density*(φ+1))

/-- The sum over Y of 2^far · (parts of length one) · far². -/
theorem cubic (n : ℕ) (hn : 0 < n) :
    |(∑ Y ∈ (board n).powerset, (2:ℝ)^(far Y 2 (n-1)).card *
        ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 (n-1)).card:ℝ)^2)) -
      cubicRate * ((n:ℝ)-1)^3 * φ^(2*(n-1))| ≤ 13 * (n:ℝ)^2 * φ^(2*(n-1)) := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have em : m+1-1 = m := Nat.add_sub_cancel m 1
  have cast : ((m+1:ℕ):ℝ) - 1 = m := by push_cast; ring
  rw [cast,em]
  obtain ⟨z,w,c1,c2,s1,s2,point⟩ := centred m
  obtain ⟨p,q⟩ := golden_bounds
  obtain ⟨r,s⟩ := density_bounds
  have hP : (board (m+1)).powerset = (firstGaps (m+1) m).powerset := by simp only [board_first,em]
  have one : |∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card -
      density*(φ+1) * φ^(2*m)| ≤ 1 := by
    have e : ∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card =
        walk m (fun _ _ => 1) (fun _ _ => 1) := by
      rw [hP,← walk_masks m (by omega : m < m+1)]
      exact sum_congr rfl fun Y _ => by simp
    rw [e]
    exact walk_one m
  have cap : ∑ Y ∈ (board (m+1)).powerset, (2:ℝ)^(far Y 2 m).card ≤ φ^(2*m) := by
    have := total_two (m+1) (Nat.succ_pos m)
    rwa [em] at this
  have growth : (m:ℝ) ≤ φ^(2*m) := by
    have := one_add_mul_le_pow (a := φ-1) (by linarith) (2*m)
    rw [add_sub_cancel] at this
    push_cast at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have V0 : 0 < φ^(2*m) := by have := Real.goldenRatio_pos; positivity
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have a01 : 0 ≤ 2*density ∧ 2*density ≤ 0.56 := ⟨by linarith,by linarith⟩
  have b01 : 0 ≤ 4*density-1 ∧ 4*density-1 ≤ 0.11 := ⟨by linarith,by linarith⟩
  have shape : cubicRate * (m:ℝ)^3 * φ^(2*m) =
      (4*density-1)*(2*density)^2*m^3 * (density*(φ+1) * φ^(2*m)) := by
    simp only [cubicRate]; ring
  rw [shape]
  generalize 2*density = a at *
  generalize 4*density-1 = b at *
  generalize density*(φ+1) = θ at *
  generalize φ^(2*m) = V at *
  generalize (board (m+1)).powerset = P at *
  have main : |∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card *
        ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 m).card:ℝ)^2) -
      b*a^2*m^3 * ∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card -
      m^2*(a^2*(∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * w Y) +
        2*a*b*(∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * z Y))| ≤ (3*m^2 + (m+1)*(8*m+8)) * V := by
    have e : ∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card *
          ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 m).card:ℝ)^2) -
        b*a^2*m^3 * ∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card -
        m^2*(a^2*(∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * w Y) +
          2*a*b*(∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * z Y)) =
        ∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * ((2*(Y.card+1) - conjugate Y 2) *
          ((far Y 2 m).card:ℝ)^2 - b*a^2*m^3 - m^2*(a^2*w Y+2*a*b*z Y)) := by
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun Y _ => by ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * (3*m^2 + (m+1)*(6*z Y^2+2*w Y^2+8)) := by
        refine sum_le_sum fun Y hY => ?_
        rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(far Y 2 m).card)]
        exact mul_le_mul_of_nonneg_left (point Y hY) (by positivity)
      _ = (3*m^2+8*(m+1)) * (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card) +
          6*(m+1) * (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * z Y^2) +
          2*(m+1) * (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * w Y^2) := by
        simp only [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun Y _ => by ring
      _ ≤ (3*m^2+8*(m+1)) * V + 6*(m+1) * (m*V) + 2*(m+1) * (m*V) := by gcongr
      _ = _ := by ring
  generalize (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card) = W at *
  generalize (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * w Y) = A at *
  generalize (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card * z Y) = B at *
  generalize (∑ Y ∈ P, (2:ℝ)^(far Y 2 m).card *
    ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 m).card:ℝ)^2)) = D at *
  have x : a^2 ≤ 0.4 := by nlinarith
  have linear : |m^2*(a^2*A + 2*a*b*B)| ≤ m^2 * V := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (m:ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) a01.1) b01.1)]
    have x2 : 2*a*b ≤ 0.2 := by nlinarith
    have y1 := mul_le_mul x c2 (abs_nonneg _) (by norm_num)
    have y2 := mul_le_mul x2 c1 (abs_nonneg _) (by norm_num)
    linarith
  have tail : |b*a^2*m^3 * W - b*a^2*m^3 * (θ * V)| ≤ m^2 * V := by
    rw [← mul_sub,abs_mul]
    have x1 : b*a^2 ≤ 1 := by nlinarith [sq_nonneg a]
    have x0 : 0 ≤ b*a^2 := mul_nonneg b01.1 (sq_nonneg a)
    rw [abs_of_nonneg (mul_nonneg x0 (by positivity))]
    calc
      _ ≤ (1 * (m:ℝ)^3) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right x1 (by positivity)) one
        (abs_nonneg _) (by positivity)
      _ = (m:ℝ)^2 * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left growth (by positivity)
  obtain ⟨m1,m2⟩ := abs_le.mp main
  obtain ⟨l1,l2⟩ := abs_le.mp linear
  obtain ⟨t1,t2⟩ := abs_le.mp tail
  have final : (3*(m:ℝ)^2 + (m+1)*(8*m+8)) * V + m^2 * V + m^2 * V ≤
      13 * ((m+1:ℕ):ℝ)^2 * V := by
    push_cast
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end JointDescents
