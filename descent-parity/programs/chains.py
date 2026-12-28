"""Sections 2 to 4: direct counts of descent sets for n <= 15, both procedures of Theorem 3.1 for small k,
and Lemma 4.1 for all bits below a target with at most four elements."""
if not __debug__: raise RuntimeError("Enable assertions")
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb

KNOWN = {1: Q(-1), 2: Q(0), 3: Q(0), 4: Q(3, 32), 5: Q(105, 4096)}
UPPER = {4: 0.15625, 5: 0.06781}


def direct(n):
    rows = [sum(1 << j for j in range(1, i) if comb(i, j) % 2) for i in range(n+1)]
    odd = 0
    for mask in range(0, 1 << n, 2):
        b = 0
        for i in range(1, n+1):
            if (1 + bin(rows[i] & mask & b).count("1")) % 2: b |= 1 << i
        odd += b >> n & 1
    return odd


def states(k, sets, start):
    """All functions w on the given sets (in this order) with the number of bit vectors for each."""
    out = Counter({start: 1})
    for v in sets:
        new = Counter()
        below = sum(1 << u for u in range(1 << k) if u != v and u & v == u)
        for w, c in out.items():
            if bin(w & below).count("1") % 2:
                new[w] += c; new[w | 1 << v] += c
            else: new[w] += 2*c
        out = new
    return out


def middle(k):
    r = k//2; full = (1 << k)-1; size = [bin(v).count("1") for v in range(1 << k)]
    order = sorted(range(1, full), key=lambda v: size[v])
    low = states(k, [v for v in order if size[v] < r], 1)
    # From above: complements, then the same recursion.
    high = states(k, [v for v in order if size[v] < k-r], 1)
    mid = [v for v in range(1 << k) if size[v] == r]
    par = lambda w, v: bin(w & sum(1 << u for u in range(1 << k) if u != v and u & v == u)).count("1") % 2
    A = Counter(); C = Counter()
    for w, c in low.items():
        z = sum(par(w, V) << i for i, V in enumerate(mid))
        # number of u with w(u) = 1 below t, for each t above the middle, indexed by the complement of t
        g = sum((bin(w & sum(1 << u for u in range(1 << k) if u & t == u)).count("1") % 2) << (full ^ t)
                for t in range(1 << k) if size[t] > r)
        A[z, g] += c
    for y, c in high.items():
        C[sum(par(y, full ^ V) << i for i, V in enumerate(mid)), y] += c
    B = U = 0
    for (z, g), c in A.items():
        for (zz, y), e in C.items():
            if not z & zz:
                U += c*e; B += c*e*(-1)**bin(g & y).count("1")
    total = 2**(2**k-2-comb(k, r))
    return Q(B, total), Q(U, total)


def graph(k):
    full = (1 << k)-1; size = [bin(v).count("1") for v in range(1 << k)]
    order = sorted(range(1, full), key=lambda v: size[v])
    value = Q(0); count = 0
    for w, c in states(k, [v for v in order if size[v] <= k-3], 1).items():
        a = [sum(w >> u & 1 for u in range(1 << k) if not u >> i & 1) % 2 for i in range(k)]
        star = bin(w).count("1") % 2
        adj = [[j for j in range(k) if j != i and sum(w >> u & 1 for u in range(1 << k)
                if u & (full ^ 1 << i ^ 1 << j) == u) % 2] for i in range(k)]
        colour = {}; comps = 0; ok = True
        for s in range(k):
            if s in colour: continue
            comps += 1; colour[s] = 0; stack = [s]; tot = 0
            while stack:
                i = stack.pop(); tot += a[i]
                for j in adj[i]:
                    if j not in colour: colour[j] = 1-colour[i]; stack.append(j)
                    elif colour[j] == colour[i]: ok = False
            ok &= tot % 2 == 0
        if ok: value += c*Q((-1)**(star+sum(colour[i]*a[i] for i in range(k))), 2**(k-comps))
        count += c
    return value/count


def splitting(m):
    full = (1 << m)-1; cases = 0
    order = sorted(range(1, full), key=lambda v: bin(v).count("1"))
    for bits in product((0, 1), repeat=len(order)):
        z = {0: 1}; w = {0: 1}
        for v, s in zip(order, bits):
            z[v] = sum(w[u] for u in w if u != v and u & v == u) % 2; w[v] = s*z[v]
        if sum(w.values()) % 2 == 0:
            assert any(z[A] and z[full ^ A] for A in order)
        cases += 1
    return cases


if __name__ == "__main__":
    for n in range(1, 16):
        assert 1-Q(direct(n)*2, 2**(n-1)) == KNOWN[bin(n).count("1")], n
    print("direct counts for n <= 15")
    for k in (2, 3, 4, 5):
        B, U = middle(k)
        assert B == KNOWN[k] and (k < 4 or abs(U-UPPER[k]) < 1e-5), (k, B, U)
        if k >= 3: assert graph(k) == KNOWN[k]
        print("k", k, "B", B, "U", U)
    print("splitting", [splitting(m) for m in (1, 2, 3, 4)])
    print("ALL OK")
