import Std
/- An adaptive decision rule sees past accepted bits, in reverse order.
Each site has a fair raw bit whether or not it is available. -/
namespace FairCoins

def total : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => total n (fun t => f (false::t)) + total n (fun t => f (true::t))

def accept (allow : List Bool → Bool) : List Bool → List Bool → List Bool
  | _, [] => []
  | past, b::bs =>
    let x := allow past && b
    x :: accept allow (x::past) bs

def feasible (allow : List Bool → Bool) : List Bool → List Bool → Bool
  | _, [] => true
  | past, x::xs => (!x || allow past) && feasible allow (x::past) xs

def unused (allow : List Bool → Bool) : List Bool → List Bool → Nat
  | _, [] => 0
  | past, x::xs => unused allow (x::past) xs + (if allow past then 0 else 1)

theorem zeroTotal (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Nat.add_zero]

theorem multiplicity (allow : List Bool → Bool) (past target : List Bool) :
    total target.length (fun raw => if accept allow past raw = target then 1 else 0)
     = if feasible allow past target then 2 ^ unused allow past target else 0 := by
  induction target generalizing past with
  | nil => simp [total, accept, feasible, unused]
  | cons b bs ih =>
    cases h : allow past <;> cases b <;>
      simp [total, accept, feasible, unused, h, zeroTotal, ih, Nat.pow_succ]
    all_goals split <;> omega

/-- Two decisions below a skipped top. The second is available only if
the first was not taken. A one-member output then has two raw preimages. -/
def exampleRule : List Bool → Bool
  | [] => true
  | a::_ => !a

theorem boundary :
    total 2 (fun r => if accept exampleRule [] r = [true,false] then 1 else 0) = 2 ∧
    total 2 (fun r => if accept exampleRule [] r = [false,false] then 1 else 0) = 1 ∧
    total 2 (fun r => if accept exampleRule [] r = [true,true] then 1 else 0) = 0 := by
  decide

#print axioms multiplicity
#print axioms boundary
end FairCoins
