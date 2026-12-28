from math import comb
from pathlib import Path
active=[i for i in range(1,14) if comb(14,i)%4]
out=['''import Std

/- The signed descent statistic on the ten active cuts at length fourteen.
   At cut j use x_j = bit(j) F_j, with F_j obtained by the last-cut
   recurrence modulo four. Coefficients are -binom(i,j) mod 4.
   This finite computation is reduced by the kernel without native_decide. -/

namespace Fourteen
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def residue (mask : Nat) : Nat :=''']
for i in active+[14]:
 expr = '1'+''.join(' + '+str((-comb(i,j))%4)+'*x'+str(j) for j in active if j<i and comb(i,j)%4)
 if i==14:
  out.append('  ('+expr+') % 4')
 else:
  out.append(f'  let x{i} := (mask / {2**active.index(i)} % 2) * ({expr})')
out.append('''
/-- Encode the histogram using radix 2048. Each of its four counts is
    bounded by the sample size 1024, so no digit carries occur. -/
def tally : Nat → Nat → Nat
  | 0, m => 2048 ^ (residue m)
  | d+1, m => tally d (2*m) + tally d (2*m+1)

theorem uniform : tally 10 0 = 256 * (1 + 2048 + 2048^2 + 2048^3) := by
  decide +kernel

#print axioms uniform
end Fourteen''')
Path('Fourteen.lean').write_text('\n'.join(out)+'\n')
