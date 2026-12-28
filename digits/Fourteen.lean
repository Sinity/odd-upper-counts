import Std

/- The signed descent statistic on the ten active cuts at length fourteen.
   At cut j use x_j = bit(j) F_j, with F_j obtained by the last-cut
   recurrence modulo four. Coefficients are -binom(i,j) mod 4.
   This finite computation is reduced by the kernel without native_decide. -/

namespace Fourteen
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def residue (mask : Nat) : Nat :=
  let x1 := (mask / 1 % 2) * (1)
  let x2 := (mask / 2 % 2) * (1 + 2*x1)
  let x4 := (mask / 4 % 2) * (1 + 2*x2)
  let x5 := (mask / 8 % 2) * (1 + 3*x1 + 2*x2 + 3*x4)
  let x6 := (mask / 16 % 2) * (1 + 2*x1 + 1*x2 + 1*x4 + 2*x5)
  let x8 := (mask / 32 % 2) * (1 + 2*x4)
  let x9 := (mask / 64 % 2) * (1 + 3*x1 + 2*x4 + 2*x5 + 3*x8)
  let x10 := (mask / 128 % 2) * (1 + 2*x1 + 3*x2 + 2*x4 + 2*x6 + 3*x8 + 2*x9)
  let x12 := (mask / 256 % 2) * (1 + 2*x2 + 1*x4 + 1*x8 + 2*x10)
  let x13 := (mask / 512 % 2) * (1 + 3*x1 + 2*x2 + 1*x4 + 1*x5 + 1*x8 + 1*x9 + 2*x10 + 3*x12)
  (1 + 2*x1 + 1*x2 + 3*x4 + 2*x5 + 1*x6 + 1*x8 + 2*x9 + 3*x10 + 1*x12 + 2*x13) % 4

/-- Encode the histogram using radix 2048. Each of its four counts is
    bounded by the sample size 1024, so no digit carries occur. -/
def tally : Nat → Nat → Nat
  | 0, m => 2048 ^ (residue m)
  | d+1, m => tally d (2*m) + tally d (2*m+1)

theorem uniform : tally 10 0 = 256 * (1 + 2048 + 2048^2 + 2048^3) := by
  decide +kernel

#print axioms uniform
end Fourteen
