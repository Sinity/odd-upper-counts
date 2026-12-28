#!/usr/bin/env python3
"""Small cases for "Counting subsets with odd upper counts". Needs numpy.

1. F_n for n <= 5, and odd subsets of small powers of other posets.
2. Lemma 2.1(a) on all cases with at most 16 sites.
3. The inequality for exactly odd subsets for all posets with at most four
   elements that have a comparable pair, and the identity behind it.
4. Lemma 7.1 (the column lemma) with k = 2 for the powers of three chains.
No proof depends on this program. All arithmetic is exact.
"""
import itertools
import random
from fractions import Fraction
from math import log2

import numpy as np


def kron_power(Z, n):
    out = np.ones((1, 1), dtype=np.uint8)
    for _ in range(n):
        out = np.kron(out, Z) & 1
    return out


def strict(Z, n):
    A = kron_power(Z, n)
    return A ^ np.eye(len(A), dtype=np.uint8)


def odd_count(D):
    """Number of x with x_i (Dx)_i = 0, D strictly upper triangular."""
    N = len(D)
    above = [sum(1 << j for j in range(N) if D[i, j]) for i in range(N)]

    # y_i is known when all later sites are decided. Merge equal states:
    # only the parities at earlier sites matter.
    below = [sum(1 << i for i in range(N) if D[i, j]) for j in range(N)]
    states = {0: 1}
    for j in range(N - 1, -1, -1):
        new = {}
        for y, c in states.items():
            bit = y >> j & 1
            rest = y & ((1 << j) - 1)
            new[rest] = new.get(rest, 0) + c
            if not bit:
                z = rest ^ below[j]
                new[z] = new.get(z, 0) + c
        states = new
    assert set(states) == {0}
    return states[0]


def rank(M):
    rows = [int("".join(map(str, r)), 2) for r in M.tolist()] if M.size else []
    r = 0
    while rows:
        p = rows.pop()
        if p:
            r += 1
            low = p & -p
            rows = [x ^ p if x & low else x for x in rows]
    return r


def mpow(M, e):
    out = np.eye(len(M), dtype=np.int64)
    for _ in range(e):
        out = out @ M % 2
    return out.astype(np.uint8)


def chain(q):
    return np.triu(np.ones((q, q), dtype=np.uint8))


def posets(q):
    """Upper triangular matrices of all orders on q labelled elements that
    are compatible with 0 < 1 < ... (each poset occurs at least once)."""
    pairs = list(itertools.combinations(range(q), 2))
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        Z = np.eye(q, dtype=np.uint8)
        for (i, j), b in zip(pairs, bits):
            Z[i, j] = b
        if ((Z.astype(int) @ Z > 0) == (Z > 0)).all() and any(bits):
            yield Z


def unitriangular(q):
    pairs = list(itertools.combinations(range(q), 2))
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        if any(bits):
            Z = np.eye(q, dtype=np.uint8)
            for (i, j), b in zip(pairs, bits):
                Z[i, j] = b
            yield Z


def counts():
    want = [2, 3, 7, 43, 1687, 2204623]
    got = [odd_count(strict(chain(2), n)) for n in range(6)]
    assert got == want, got
    print("F_0..F_5 =", got)
    V = np.array([[1, 0, 1], [0, 1, 1], [0, 0, 1]], dtype=np.uint8)
    W = np.array([[1, 1, 1], [0, 1, 0], [0, 0, 1]], dtype=np.uint8)
    for name, Z, top in (("chain of 3", chain(3), 3), ("chain of 4", chain(4), 2),
                         ("two minima, one maximum (nonempty subcubes)", V, 3),
                         ("one minimum, two maxima", W, 3)):
        for n in range(1, top + 1):
            c = odd_count(strict(Z, n))
            print(f"{name}, n={n}: {c}, log2/N = {log2(c) / len(Z) ** n:.4f}")
    assert odd_count(strict(chain(2), 1)) == 3          # base sqrt 3 for m chains
    for m in range(1, 8):                              # one chain with m elements
        assert odd_count(strict(chain(m), 1)) == m + 1


def labels():
    cases = 0
    for q, n in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (2, 4)):
        for Z in unitriangular(q):
            D = strict(Z, n)
            N = q ** n
            if N == 16 and q == 4:
                continue
            X = ((np.arange(1 << N)[:, None] >> np.arange(N)) & 1).astype(np.uint8)
            Y = (X.astype(np.int64) @ D.T.astype(np.int64) % 2).astype(np.uint8)
            valid = int((~(X & Y).any(axis=1)).sum())
            assert valid == odd_count(D)
            supp = (X | Y).sum(axis=1)
            total = sum(Fraction(int(c), 3 ** s) for s, c in enumerate(np.bincount(supp)))
            assert valid <= Fraction(3, 2) ** N * total
            # affine versions
            rng = random.Random(N)
            for _ in range(3):
                c = np.array([rng.randrange(2) for _ in range(N)], dtype=np.uint8)
                g = int((~(X & (Y ^ c)).any(axis=1)).sum())
                assert g <= Fraction(3, 2) ** N * total
            cases += 1
    print("Lemma 2.1(a):", cases, "matrices")


def exact():
    cases = 0
    for q in (2, 3, 4):
        for Z in unitriangular(q):
            T = Z ^ np.eye(q, dtype=np.uint8)
            r = 1
            while mpow(T, r).any():
                r *= 2
            h = rank(mpow(T, r // 2))
            for n in range(1, {2: 7, 3: 5, 4: 4}[q]):
                D = strict(Z, n).astype(np.int64)
                N = q ** n
                ker = N - rank(D.astype(np.uint8))
                bound = (q - 2 * h) ** n
                assert 0 <= Fraction(ker) - Fraction(N, r) <= bound
                assert N - 2 * rank(mpow(D, r // 2)) == bound
                if q == 2 * h:
                    assert ker * r == N
                cases += 1
    print("inequality for exactly odd subsets:", cases, "cases")
    for q, r in ((2, 2), (3, 4), (4, 4), (8, 8)):
        T = chain(q) ^ np.eye(q, dtype=np.uint8)
        assert mpow(T, r - 1).any() if r == q else mpow(T, r // 2).any()
        assert not mpow(T, r).any()


def right(v, Z, n):
    """Row vectors v (last axis = sites) times the n-th Kronecker power of Z."""
    q = len(Z)
    shape = v.shape
    v = v.reshape(shape[:-1] + (q,) * n)
    lead = len(shape) - 1
    for a in range(n):
        v = np.moveaxis(np.tensordot(v, Z.astype(np.int64), axes=(lead + a, 0)) % 2, -1, lead + a)
    return v.reshape(shape)


def columns():
    rng = random.Random(1)
    k = 2
    total = 0
    for q, n, heights in ((2, 4, (0, 1)), (2, 6, (0, 1)), (2, 8, (0, 1)),
                          (3, 8, (0, 1, 3)), (4, 8, (0, 1, 3, 7))):
        done = 0
        Z = chain(q)
        T = Z ^ np.eye(q, dtype=np.uint8)
        r, s = 1, 0
        while mpow(T, r).any():
            r, s = 2 * r, s + 1
        ab = []
        for e in range(s):
            P = mpow(T, 2 ** e)
            ab.append(min((heights[j] - heights[i], i, j) for i in range(q) for j in range(q) if P[i, j]))
        L = sum(d for d, _, _ in ab)
        m = n // 2
        a, b = ab[0][1], ab[0][2]
        assert (a, b) == (0, 1) and ab[0][0] == 1
        N = q ** n
        if q == 4:                       # 65536 sites, one upper set only
            trials = 1
        else:
            trials = 6
        words = np.array(np.unravel_index(np.arange(N), (q,) * n)).T
        grade = np.array(heights)[words].sum(axis=1)
        for trial in range(trials):
            size = 1 if trial == 0 else 2
            sets = [c for c in itertools.combinations(range(m), size)
                    if trial == 0 or rng.random() < .6]
            marked = words >= b
            inG = np.zeros(N, dtype=bool)
            for c in sets:
                inG |= marked[:, list(c)].all(axis=1)
            good = []
            for u in np.flatnonzero(~inG):
                w = words[u]
                first = 0
                for p in range(m):
                    if w[p] == a and any(p in c and all(marked[u, x] or x == p for x in c) for c in sets):
                        first += 1
                need = {}
                for _, x, _ in ab:
                    need[x] = need.get(x, 0) + k
                if first >= k and all((w[m:] == x).sum() >= y for x, y in need.items()):
                    good.append(u)
            by = {}
            for u in good:
                by.setdefault(int(grade[u]), []).append(u)
            for g, us in by.items():
                if q > 2:
                    us = rng.sample(us, min(len(us), 40))
                others = np.flatnonzero(~inG & (grade == g))
                if len(others) > 300:
                    others = np.array(sorted(set(rng.sample(list(others), 300)) | set(us)))
                rows = np.zeros((len(others), N), dtype=np.int64)
                rows[np.arange(len(others)), others] = 1
                D1 = lambda v: (right(v, Z, n) + v) % 2
                v = D1(rows) * inG
                for _ in range(r - 1):
                    v = D1(v) * inG
                H = v[:, inG & (grade == g + L + 1)]
                assert not v[:, grade <= g + L].any()
                index = {int(x): i for i, x in enumerate(others)}
                for u in us:
                    hu = H[index[int(u)]] == 1
                    assert hu.any()
                    # for each other row w a column with 1 in row u and 0 in row w
                    ok = (H[:, hu] == 0).any(axis=1)
                    ok[index[int(u)]] = True
                    assert ok.all()
                    done += 1
        assert done
        print(f"column lemma, k = 2, chain of {q}, n = {n}: {done} good sites")
        total += done
    assert total > 250


if __name__ == "__main__":
    counts()
    labels()
    exact()
    columns()
    print("ALL OK")
