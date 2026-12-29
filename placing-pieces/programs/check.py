#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Exact checks for the steps of "Solving permutation puzzles by placing a fraction of the pieces".

Permutations of 0..n-1 are tuples, mul(a, b) is a after b. Standard library only.
python3 -I programs/check.py
"""
import math
import random
from fractions import Fraction
from itertools import combinations, permutations

rng = random.Random(454454)


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    b = [0] * len(a)
    for i, v in enumerate(a):
        b[v] = i
    return tuple(b)


def one(n):
    return tuple(range(n))


def cycles(a, points=None):
    seen, out = set(), []
    for i in range(len(a)) if points is None else points:
        if i not in seen:
            c = [i]
            while a[c[-1]] != i:
                c.append(a[c[-1]])
            seen.update(c)
            out.append(c)
    return out


def falling(n, k):
    return math.perm(n, k)


# ---- Lemma 1: letters that extend random injections, with hostile extensions
def extensions(n, dom, image):
    rest = [i for i in range(n) if i not in dom]
    free = [i for i in range(n) if i not in image]
    for p in permutations(free):
        a = [0] * n
        for i, v in zip(dom, image):
            a[i] = v
        for i, v in zip(rest, p):
            a[i] = v
        yield tuple(a)


def letters(n, m, choose):
    """Law of the letter s(phi) for a uniform injection phi of an m-set."""
    law, count = {}, 0
    for dom in combinations(range(n), m):
        for image in permutations(range(n), m):
            a = choose(list(extensions(n, dom, image)))
            law[a] = law.get(a, 0) + 1
            count += 1
    return {a: Fraction(c, count) for a, c in law.items()}


def convolve(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            c = mul(a, b)
            out[c] = out.get(c, 0) + x * y
    return out


def short(a, L):
    return sum(len(c) for c in cycles(a) if len(c) <= L)


def lemma1(n, m, L, rounds):
    hostile = {
        "random": lambda e: rng.choice(e),
        "short cycles": lambda e: max(e, key=lambda a: (short(a, L), a)),
        "fixed points": lambda e: max(e, key=lambda a: (sum(a[i] == i for i in range(n)), a)),
        "first": min,
    }
    q = Fraction(falling(m, L), falling(n, L))
    for name, choose in hostile.items():
        law = letters(n, m, choose)
        y = law
        for r in range(1, rounds + 1):
            if r > 1:
                y = convolve(law, y)
            delta = (1 - q) ** r
            hit = {}
            for a, x in y.items():
                for dom in permutations(range(n), L):
                    key = dom, tuple(a[i] for i in dom)
                    hit[key] = hit.get(key, 0) + x
            assert len(hit) == falling(n, L) ** 2
            assert min(hit.values()) >= (1 - delta) / falling(n, L)
            mean = sum(x * short(a, L) for a, x in y.items())
            assert mean <= delta * n + L, (name, r)
            assert min(short(a, L) for a in y) <= mean


# ---- Lemma 2 and 3: the growth inequality and the word swap
def cover(n, m):
    """A small set with the property T_m, found greedily among random permutations, with 1."""
    todo = {(d, i) for d in combinations(range(n), m) for i in permutations(range(n), m)}
    S = {one(n)}
    todo -= {(d, d) for d in combinations(range(n), m)}
    while todo:
        d, i = min(todo)
        best, gain = None, -1
        for _ in range(12):
            free = [v for v in range(n) if v not in i]
            rng.shuffle(free)
            a = [None] * n
            for x, v in zip(d, i):
                a[x] = v
            for x in range(n):
                if a[x] is None:
                    a[x] = free.pop()
            got = {(e, tuple(a[x] for x in e)) for e in combinations(range(n), m)}
            if len(got & todo) > gain:
                best, gain, hit = tuple(a), len(got & todo), got
        S.add(best)
        todo -= hit
    return S


def product(A, B):
    return {mul(a, b) for a in A for b in B}


def find(S, constraint):
    for s in S:
        if all(s[i] == v for i, v in constraint.items()):
            return s
    raise AssertionError("not realised")


def growth(n, m, f, r, L, l):
    """All steps in the proof of the growth lemma, for the products of l elements of a random small S."""
    S = cover(n, m)
    F = tuple(range(f))
    S_F = [s for s in S if all(s[i] == i for i in F)]
    tries = []
    for _ in range(200):
        y = one(n)
        for _ in range(r):
            y = mul(rng.choice(S_F), y)
        tries.append((n - short(y, L), y))
    y = max(tries)[1]                           # most points in long cycles
    y1 = inv(y)
    P = [{one(n)}]
    while len(P) <= 2 * l + r + 2:
        P.append(product(S, P[-1]))
    long_cycles = [c for c in cycles(y) if len(c) > L]
    Y = sorted(i for c in long_cycles for i in c)
    family = {}
    for a in P[l]:
        family.setdefault(tuple(a[i] for i in Y), []).append(a)
    M = max(map(len, family.values()))
    back, place, values = {}, {}, {}
    left, right = P[l + r + 2], P[l + 1]
    for a in P[l]:
        G = frozenset(a[i] for i in F)
        if G not in back:                       # depends on the set only
            back[G] = find(S, dict(zip(sorted(G), F)))
        x = mul(back[G], a)
        assert {x[i] for i in F} == set(F)
        w = mul(mul(x, y), mul(inv(x), y1))
        assert all(w[i] == i for i in F)
        for tau in permutations(F):
            psi = tuple(a[i] for i in tau)
            if psi not in place:                # depends on the values only
                place[psi] = find(S, dict(zip(F, psi)))
            phi = mul(place[psi], w)
            assert mul(mul(phi, y), x) in left and x in right
            values.setdefault(phi, []).append((a, tau))
    assert max(map(len, values.values())) <= n ** len(long_cycles) * M
    size = math.factorial(f) * len(P[l])
    assert size == sum(map(len, values.values())) <= n ** len(long_cycles) * M * len(values)
    # Ruzsa: |values| * p_l <= |left S^l| * |right S^l|
    assert len(values) * len(P[l]) <= len(P[2 * l + r + 2]) * len(P[2 * l + 1])
    if len(left) <= 200:
        quotients = {mul(a, inv(b)) for a in left for b in right}
        assert len(quotients) * len(P[l]) <= len(P[2 * l + r + 2]) * len(P[2 * l + 1])
        assert all(mul(phi, y) in quotients for phi in values)
    return len(S), [len(q) for q in P], len(values), M


def swap(n, m, l, rounds):
    """x1 v1 s1 x1 v2 s2 ... = p * v1^(sigma1) ... with prescribed conjugates."""
    S = cover(n, m)
    words = {one(n)}
    for _ in range(l):
        words = product(S, words)
    words = sorted(words)
    done = 0
    while done < rounds:
        x1 = rng.choice(words)
        E = tuple(rng.sample(range(n), m))
        V = [mul(inv(x1), x) for x in words if all(x[i] == x1[i] for i in range(n) if i not in E)]
        if len(V) < 2:
            continue
        N = 4
        v = [rng.choice(V) for _ in range(N)]
        sigma = [tuple(rng.sample(range(n), n)) for _ in range(N)]
        t, s = one(n), [None] * N
        for i in reversed(range(N)):
            after = t if i == N - 1 else mul(x1, t)
            back = inv(sigma[i])
            s[i] = find(S, {after[back[e]]: e for e in E})
            t = mul(s[i], after)
        p = mul(x1, t)
        left, right = one(n), p
        for i in range(N):
            left = mul(left, mul(mul(x1, v[i]), s[i]))
            right = mul(right, mul(inv(sigma[i]), mul(v[i], sigma[i])))
            assert mul(x1, v[i]) in words
        assert left == right
        done += 1


# ---- blocks: products of an even number of disjoint transpositions
def transpositions(a):
    """The list of 2-cycles if a is an involution."""
    c = [x for x in cycles(a) if len(x) > 1]
    assert all(len(x) == 2 for x in c)
    return c


def block(u, i):
    """u * (pi u^-1 pi^-1) for a product pi of i transpositions of points a_k with all a_k, u(a_k) different."""
    A = []
    for c in cycles(u):
        A += [c[2 * k] for k in range(len(c) // 2)]
    assert 3 * len(A) >= sum(u[x] != x for x in range(len(u)))
    if 2 * i > len(A):
        return None
    pi = list(one(len(u)))
    for k in range(i):
        pi[A[2 * k]], pi[A[2 * k + 1]] = A[2 * k + 1], A[2 * k]
    pi = tuple(pi)
    return mul(u, mul(pi, mul(inv(u), inv(pi))))


def involutions(g):
    """g = a b with a a = b b = 1."""
    a, b = list(range(len(g))), list(range(len(g)))
    for c in cycles(g):
        k = len(c)
        for i in range(k):
            b[c[i]] = c[-i % k]
            a[c[i]] = c[(1 - i) % k]
    return tuple(a), tuple(b)


def from_pairs(n, pairs):
    a = list(range(n))
    for p, q in pairs:
        a[p], a[q] = q, p
    return tuple(a)


def factor(g, j):
    """An even permutation as a product of blocks with at most j transpositions each, j even."""
    n = len(g)
    a, b = involutions(g)
    assert mul(a, b) == g and mul(a, a) == mul(b, b) == one(n)
    ta, tb = transpositions(a), transpositions(b)
    assert (len(ta) - len(tb)) % 2 == 0
    middle = []
    if len(ta) % 2:
        x, z = ta.pop(), tb.pop(0)
        v = [i for i in range(n) if i not in x + z][:2]
        middle = [[x, v], [v, z]]
    blocks = [ta[i:i + j] for i in range(0, len(ta), j)] + middle + [tb[i:i + j] for i in range(0, len(tb), j)]
    h = one(n)
    for x in blocks:
        assert len(x) % 2 == 0 and len(x) <= j and len({i for q in x for i in q}) == 2 * len(x)
        h = mul(h, from_pairs(n, x))
    assert h == g and len(blocks) <= 2 * math.ceil(n / (2 * j)) + 2


# ---- constants of the theorem, with t = n/m
def constants(ln_n, t):
    """Logarithms for n near exp(ln_n) and m near n/t, both integers, m >= 16 sqrt(n)."""
    if ln_n > 60:                               # rounding changes nothing at this size
        ln_m = ln_n - math.log(t)
        ln_f = ln_m - math.log(2)
        n_f = 2 * t * (1 + 1e-9)
        ln_fact_f = ln_f + math.log(ln_f - 1)   # ln f! >= f (ln f - 1)
    else:
        n = int(math.exp(ln_n))
        m = min(n, max(math.isqrt(256 * n - 1) + 1, int(n / t)))
        f = m // 2
        t, n_f = n / m, n / f
        ln_n, ln_m, ln_f = math.log(n), math.log(m), math.log(f)
        ln_fact_f = math.log(math.lgamma(f + 1))
    assert ln_fact_f >= math.log(0.5) + ln_f + math.log(ln_n)   # ln f! >= f ln(n) / 2
    assert n_f <= 2.01 * t
    L = math.ceil(8 * n_f)
    assert L <= 17.1 * t
    assert math.log(17.1 * t) <= ln_m - math.log(4)             # L <= m/4
    support = 0.75 + math.exp(math.log(17.1 * t) - ln_m)        # at least |E|/m
    assert support <= 5 / 6
    ln_l = 8 * n_f * math.log(2) + math.log(2) + (L + 1) * math.log(4 * t)
    assert ln_l <= 26.7 * t * math.log(4 * t)
    total = math.log(30 * n_f + 4) + math.log(4) + ln_l + 1e-6
    assert total <= 32 * t * math.log(4 * t)
    return total / (t * math.log(4 * t))


if __name__ == "__main__":
    for args in ((4, 2, 1, 4), (4, 2, 2, 4), (4, 3, 2, 3), (5, 3, 2, 2), (5, 3, 3, 2)):
        lemma1(*args)
    print("letters: lower bound for tuples and mean number of points in short cycles, four kinds of extensions")
    for args in ((5, 2, 1, 1, 2, 1), (6, 2, 1, 2, 2, 1), (6, 3, 2, 1, 1, 1), (6, 3, 2, 2, 2, 1), (6, 3, 2, 1, 1, 2),
                 (7, 2, 1, 2, 3, 1), (7, 2, 2, 3, 1, 1)):
        size, p, values, M = growth(*args)
        print(f"growth: n={args[0]} m={args[1]} f={args[2]} l={args[5]} |S|={size} powers {p[1:]} values {values} M={M}")
    swap(6, 3, 1, 40)
    swap(7, 3, 1, 10)
    print("word swap: 50 products of four letters with prescribed conjugates")
    count = 0
    for n in range(4, 11):
        for u in (tuple(rng.sample(range(n), n)) for _ in range(300)):
            for i in range(1, n):
                w = block(u, i)
                if w is None:
                    break
                assert len(transpositions(w)) == 2 * i
                count += 1
    print(f"blocks from two conjugates: {count} cases")
    count = 0
    for n in range(6, 9):
        for g in permutations(range(n)) if n < 8 else (tuple(rng.sample(range(n), n)) for _ in range(4000)):
            if sum(len(c) - 1 for c in cycles(g)) % 2 == 0:
                factor(g, 2)
                factor(g, 4)
                count += 1
    print(f"even permutations as products of blocks: {count} cases")
    worst = 0
    for k in range(1, 4000):
        ln_n = math.log(256.5) + 0.0025 * k * k ** 0.5 + 0.01 * k
        top = math.exp(min(ln_n / 2 - math.log(16), 12))
        for h in range(41):
            worst = max(worst, constants(ln_n, max(1.0, top ** (h / 40))))
    print(f"constants: exponent at most {worst:.2f} times n/m on the grid")
