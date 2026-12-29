"""Section 7: the difference D_N by direct comparison, by ranks and from chords, Lemma 7.4, and the series."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, tanh


def chords(limit):
    """D_N = 2^N * sum_k binom(2N, 2k) * a_(N-k)."""
    a = [1]
    for n in range(1, limit + 1):
        a.append(sum((k-1)*comb(2*n, 2*k)*a[n-k] for k in range(1, n+1)))
        yield 2**n*sum(comb(2*n, 2*k)*a[n-k] for k in range(n+1))


def signed(points, r, interval):
    """P_r(I), the sum of (-1)^|A & I| over all sets A of r points."""
    return sum((-1)**sum(x in interval for x in s) for s in combinations(points, r))


def lemma(n):
    """Lemma 7.4 for all intervals among n points and all k."""
    points = range(n)
    for i, j in combinations(range(n+1), 2):
        interval = range(i, j)
        for k in range(n//2):
            left = sum((-1)**((p in interval) + (q in interval))
                       * signed([x for x in points if x not in (p, q)], 2*k, range(p+1, q))
                       for p, q in combinations(points, 2))
            assert left == signed(points, 2*k+2, interval) + k*comb(n, 2*k+2)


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
    d = [1] + list(chords(40))
    assert d[1:7] == [2,8,144,3200,152320,8672256]
    assert d[1:13] == list(ranks(12))
    assert d[:5] == [direct(n) for n in range(5)]
    for n in range(2, 9):
        lemma(n)
    for n in range(41):
        # Equation (7.3): the claimed series times its denominator.
        assert sum(comb(2*n, 2*j)*2**j*(1-j)*d[n-j] for j in range(n+1)) == 2**n
    print("direct 0..4, ranks 1..12, Lemma 7.4 for n = 2..8, series 0..40", d[:10])
    lo, hi = 1.0, 3.0
    for _ in range(80):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if mid*tanh(mid) < 2 else (lo, mid)
    c, q = 4/(lo*lo-2), 2/(lo*lo)
    quotient = float(Fraction(d[40], factorial(80)))/(c*q**40)
    assert abs(quotient-1) < 1e-5
    print("kappa %.6f, c %.6f, ratio %.6f, quotient at N = 40 minus one %.1e" % (lo, c, q, quotient-1))
    print("ALL OK")
