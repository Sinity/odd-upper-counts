"""Section 7: the difference D_N by direct comparison, by ranks, by integrals and from the series."""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, tanh


def integrals(limit):
    poly = {0: Fraction(1)}
    for n in range(1, limit + 1):
        value = factorial(2*n)*sum(c/(j+1) for j, c in poly.items())
        assert value.denominator == 1
        yield int(value)
        nxt = defaultdict(Fraction)
        for j, c in poly.items():
            scale = c/((j+1)*(j+2))
            nxt[0] += j*scale
            nxt[j+2] += 2*scale
        poly = nxt


def ranks(limit):
    tab = {(0, 1): 1, (1, 0): 1}
    yield sum(tab.values())
    for n in range(2, limit+1):
        nxt = defaultdict(int)
        for a,b in permutations(range(2*n), 2):
            rest = [x for x in range(2*n) if x not in (a,b)]
            for (i,j), v in tab.items():
                odd = (min(a,b) < rest[i] < max(a,b)) != (min(a,b) < rest[j] < max(a,b))
                nxt[a,b] += -v if odd else v
        tab = nxt
        yield sum(tab.values())


def direct(n):
    return sum((-1)**sum(p[i+h] > p[i+2+k] for i in range(0, 2*n-2, 2)
                         for h in range(2) for k in range(2))
               for p in permutations(range(2*n)))


if __name__ == "__main__":
    d = [1] + list(integrals(40))
    assert d[1:7] == [2,8,144,3200,152320,8672256]
    assert d[1:13] == list(ranks(12))
    assert d[:5] == [direct(n) for n in range(5)]
    for n in range(41):
        # Multiply the claimed EGF by its denominator.
        assert sum(comb(2*n, 2*j)*2**j*(1-j)*d[n-j] for j in range(n+1)) == 2**n
    print("direct 0..4, ranks 1..12, integral vs EGF 0..40", d[:10])
    lo, hi = 1.0, 3.0
    for _ in range(80):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if mid*tanh(mid) < 2 else (lo, mid)
    c, q = 4/(lo*lo-2), 2/(lo*lo)
    quotient = float(Fraction(d[40], factorial(80)))/(c*q**40)
    assert abs(quotient-1) < 1e-5
    print("kappa %.6f, c %.6f, ratio %.6f, quotient at N = 40 minus one %.1e" % (lo, c, q, quotient-1))
    print("ALL OK")
