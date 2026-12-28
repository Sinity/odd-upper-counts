"""The table of Section 5 by the recurrence (2.1), independent of residues.py."""
from collections import Counter
from math import comb

def histogram(n):
    active = [j for j in range(1,n) if comb(n,j)%4]
    # At the next cut j, current[0] is the signed count at j for previous
    # selections. Selecting j updates every later count by equation (1).
    def visit(i,current):
        if i==len(active):
            yield current[-1]
            return
        yield from visit(i+1,current[1:])
        if not current[0]:
            yield from visit(i+1,current[1:])
        else:
            yield from visit(i+1,[(a-b*current[0])%4 for a,b in zip(current[1:],coefs[i])])
    coefs = [[comb(j,k)%4 for j in active[i+1:]+[n]] for i,k in enumerate(active)]
    counts = Counter(visit(0,[1]*(len(active)+1)))
    return tuple(counts[i] for i in range(4))

table = {3:(0,2,2,0), 5:(6,2,2,6), 6:(2,4,6,4), 10:(20,16,12,16),
         7:(14,14,18,18), 11:(280,232,232,280), 13:(296,240,216,272),
         21:(4976,4240,3216,3952), 14:(256,256,256,256),
         22:(4368,4096,3824,4096), 26:(4368,4096,3824,4096),
         42:(72384,65536,58688,65536)}

if __name__=="__main__":
    for n,expected in table.items():
        counts=histogram(n)
        if counts!=expected:
            raise ValueError((n,counts))
        print(n,counts)
    print("ALL OK")
