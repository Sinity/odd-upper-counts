import Std
/- Signed enumeration for loose triangles. A cell consists of a left junction,
a right junction and a private vertex. Its local charge is the Euler
characteristic of its induced simplex minus the right junction's contribution.
The sum restores that junction once at the end of a path. -/
namespace Triangles

def sign (x : Bool) : Int := if x then -1 else 1

def cell (a b t : Bool) : Int := sign (a || b || t) * sign b

/-- All assignments of private and junction bits, holding endpoints a,b fixed.
For the empty segment the endpoints coincide. For a nonempty segment choose
both the next junction and the current private vertex. -/
def segment : Nat → Bool → Bool → Int
  | 0, a, b => if a = b then 1 else 0
  | n+1, a, b =>
      cell a false false * segment n false b +
      cell a false true * segment n false b +
      cell a true false * segment n true b +
      cell a true true * segment n true b

def path (n : Nat) : Int :=
  segment n false false + segment n true false -
  segment n false true - segment n true true

def cycle (n : Nat) : Int := segment n false false + segment n true true

theorem step0 (n : Nat) (b : Bool) :
    segment (n+1) false b = 2 * segment n true b := by
  rw [segment]
  simp [cell, sign, Int.neg_mul]
  <;> omega

theorem step1 (n : Nat) (b : Bool) :
    segment (n+1) true b = 2 * segment n true b - 2 * segment n false b := by
  rw [segment]
  simp [cell, sign, Int.neg_mul]
  <;> omega

theorem shift (n : Nat) (a b : Bool) :
    segment (n+3) a b = -8 * segment n a b := by
  cases a
  · rw [step0 (n+2), step1 (n+1), step0 n, step1 n]
    omega
  · rw [step1 (n+2), step0 (n+1), step1 (n+1), step0 n, step1 n]
    omega

theorem pathShift (n : Nat) : path (n+3) = -8 * path n := by
  simp only [path,shift]
  omega

theorem cycleShift (n : Nat) : cycle (n+3) = -8 * cycle n := by
  simp only [cycle,shift]
  omega

theorem bases : path 0 = 0 ∧ path 1 = -6 ∧ path 2 = -12 ∧
    cycle 0 = 2 ∧ cycle 1 = 2 ∧ cycle 2 = -4 := by decide

/-- Every length, with cycles interpreted geometrically from length three. -/
theorem classification (n : Nat) : (path n = 0 ↔ n % 3 = 0) ∧ cycle n ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k+3 =>
      have h := ih k (by omega)
      rw [pathShift,cycleShift]
      omega

#print axioms shift
#print axioms pathShift
#print axioms cycleShift
#print axioms bases
#print axioms classification
end Triangles
