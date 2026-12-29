#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for "Rooted factorizations of permutations". usage: python3 -I check.py

The roots are the elements 0..n-1 of {0..n+m-1}. All rooted permutations t1 are listed, and t2 = t1^-1 p is tested directly.
1. n+m <= 8: for all cycle types there is a rooted factorization exactly under the condition of Theorem 1.
2. n+m <= 8, one cycle of roots: the number of factorizations is the one in Theorem 3, with the criterion and the special case.
3. n+m <= 7: formula (2) with characters, for all cycle types.
4. n+m <= 6: the numbers in Lemma 4, for all pairs of roots p and q.
5. n+m <= 8, n <= 3: the formulas of Proposition 5.
6. n+m <= 6: the description by two long cycles in Proposition 6.
Standard library only, exact arithmetic.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod


# Permutations are lists, and products are read from right to left.
def partitions(k, largest=None):
    largest = k if largest is None else largest
    if k == 0:
        yield ()
        return
    for a in range(min(k, largest), 0, -1):
        for rest in partitions(k - a, a):
            yield (a,) + rest


def permutation(lengths):
    p, s = [], 0
    for a in lengths:
        p += [s + (i + 1) % a for i in range(a)]
        s += a
    return p


def times(f, g):
    return [f[y] for y in g]


def inverse(f):
    g = [0] * len(f)
    for x, y in enumerate(f):
        g[y] = x
    return g


def transposition(size, a, b):
    t = list(range(size))
    t[a], t[b] = b, a
    return t


def cycles(f):
    seen, out = set(), []
    for x in range(len(f)):
        if x not in seen:
            c, y = [x], f[x]
            while y != x:
                c.append(y)
                y = f[y]
            seen.update(c)
            out.append(c)
    return out


def rooted(t, n):
    """Every cycle of t contains exactly one element below n."""
    seen = 0
    for i in range(n):
        x = t[i]
        seen += 1
        while x != i:
            if x < n:
                return False
            seen += 1
            x = t[x]
    return seen == len(t)


def all_rooted(n, m):
    """Every rooted permutation once. The elements n, n+1, ... are inserted one after the other."""
    t = list(range(n + m))

    def insert(x):
        if x == n + m:
            yield t
            return
        for w in range(x):
            t[x], t[w] = t[w], x
            yield from insert(x + 1)
            t[w], t[x] = t[x], x
    yield from insert(n)


def factorizations(n, m, p):
    for t in all_rooted(n, m):
        s = times(inverse(t), p)
        if rooted(s, n):
            yield list(t), s


def count(n, m, targets):
    result = [0] * len(targets)
    for t in all_rooted(n, m):
        g = inverse(t)
        for k, p in enumerate(targets):
            result[k] += rooted([g[y] for y in p], n)
    return result


# Theorem 1
def set_partitions(k):
    if k == 0:
        yield []
        return
    for p in set_partitions(k - 1):
        for i in range(len(p)):
            yield p[:i] + [p[i] + [k - 1]] + p[i + 1:]
        yield p + [[k - 1]]


def condition(la, mu):
    for groups in set_partitions(len(la)):
        need = [sum(la[i] + 1 for i in g) - 2 for g in groups]
        for place in product(range(len(groups)), repeat=len(mu)):
            have = [0] * len(groups)
            for g, a in zip(place, mu):
                have[g] += a - 1
            if all(h >= d and (h - d) % 2 == 0 for h, d in zip(have, need)):
                return True
    return False


# Theorem 3. Polynomials in x are lists of coefficients.
def multiply(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def integral(p, mu):
    """The integral over [0,1] of p(x) times the product of x^k-(x-1)^k over the entries k of mu."""
    for k in mu:
        p = multiply(p, [Fraction((i == k) - comb(k, i) * (-1) ** (k - i)) for i in range(k + 1)])
    return sum(Fraction(a) / (i + 1) for i, a in enumerate(p))


def legendre(k):
    """P_k(2x-1), the sum of C(k,b)^2 x^(k-b) (x-1)^b."""
    r = [Fraction(0)] * (k + 1)
    for b in range(k + 1):
        for j in range(b + 1):
            r[k - b + j] += comb(k, b) ** 2 * comb(b, j) * (-1) ** (b - j)
    return r


def one_cycle(n, mu):
    return Fraction(factorial(n + sum(mu) - 1), factorial(n - 1) ** 2) * integral(legendre(n - 1), mu)


# Formula (2), with the rule of Murnaghan and Nakayama
def remove(shapes, lengths):
    """Remove border strips of the given lengths. The result maps a shape k to the skew character of shape/k."""
    for k in lengths:
        new = Counter()
        for shape, c in shapes.items():
            size = len(shape)
            beta = [a + size - 1 - i for i, a in enumerate(shape)]
            for b in beta:
                if b >= k and b - k not in beta:
                    sign = (-1) ** sum(b - k < a < b for a in beta)
                    rest = sorted([a for a in beta if a != b] + [b - k], reverse=True)
                    new[tuple(a - (size - 1 - i) for i, a in enumerate(rest) if a > size - 1 - i)] += sign * c
        shapes = new
    return shapes


def by_characters(la, mu):
    size, total = sum(la) + sum(mu), 0
    for shape in partitions(size):
        dimension = remove({shape: 1}, (1,) * size)[()]
        for inner, c in remove({shape: 1}, mu).items():
            contents = prod((j - i) ** 2 for i, a in enumerate(shape)
                            for j in range(inner[i] if i < len(inner) else 0, a))
            total += dimension * c * remove({inner: 1}, la)[()] * contents
    return Fraction(total, factorial(size))


def main():
    number = {}
    for size in range(1, 9):
        for n in range(1, size + 1):
            types = [(la, mu) for la in partitions(n) for mu in partitions(size - n)]
            number.update(zip(types, count(n, size - n, [permutation(la + mu) for la, mu in types])))
    assert all((c > 0) == condition(*ty) for ty, c in number.items())
    more = [ty for ty, c in number.items() if c == 0
            and (d := sum(a - 1 for a in ty[1]) - sum(a - 1 for a in ty[0])) >= 0 and d % 2 == 0]
    print(f'1. Theorem 1: {len(number)} pairs of cycle types')
    print('   no factorization, although the signs and the numbers of cycles allow one:', *more)
    assert number[(2, 2), (3,)] == 0 < number[(2, 2), (2, 2)]

    single = [(la[0], mu) for la, mu in number if len(la) == 1]
    for n, mu in single:
        c, d = number[(n,), mu], sum(mu) - len(mu)
        assert c == one_cycle(n, mu)
        assert (c > 0) == (d >= n - 1 and (d - n) % 2 == 1)
        if d == n - 1:
            assert c * factorial(2 * n - 1) == factorial(n + sum(mu) - 1) * prod(mu)
    assert number[(3,), (5,)] == 150
    print(f'2. Theorem 3: {len(single)} cases. The example of the question has 150 factorizations')

    small = [ty for ty in number if sum(map(sum, ty)) <= 7]
    assert all(by_characters(*ty) == number[ty] for ty in small)
    print(f'3. Formula (2): {len(small)} pairs of cycle types')

    checked = 0
    for la, mu in number:
        n, m = sum(la), sum(mu)
        if n + m > 6:
            continue
        pi, tally = permutation(la + mu), Counter()
        for t, s in factorizations(n, m, pi):
            root1, root2 = ({x: min(c) for c in cycles(f) for x in c} for f in (t, s))
            tally.update((root1[v], root2[v]) for v in range(n + m))
        assert sum(tally.values()) == (n + m) * number[la, mu]
        u = n + m
        for p, q in product(range(n), repeat=2):
            new = times(transposition(u + 1, u, p), times(pi + [u], transposition(u + 1, u, q)))
            roots = [len(c) for c in cycles(new) if min(c) < n or u in c]
            assert number[tuple(sorted(roots, reverse=True)), mu] == tally[p, q]
            checked += 1
    print(f'4. Lemma 4: {checked} cases')

    p1, p2, cases = legendre(1), legendre(2), 0
    table = {(1,): ([1], 1), (1, 1): ([1], 1), (2,): (p1, 1), (3,): (p2, 4), (2, 1): (p1, 4),
             (1, 1, 1): ([2 - p2[0], -p2[1], -p2[2]], 4)}
    for (la, mu), c in number.items():
        if la in table:
            p, k = table[la]
            assert Fraction(factorial(sum(la) + sum(mu) - 1), k) * integral(p, mu) == c
            cases += 1
    print(f'5. Proposition 5: {cases} cases')

    cases = 0
    for size in range(1, 7):
        long = []
        for rest in permutations(range(1, size)):
            f, c = [0] * size, (0,) + rest
            for i, x in enumerate(c):
                f[x] = c[(i + 1) % size]
            long.append((f, c))
        for n in range(1, size + 1):
            for mu in partitions(size - n):
                target, tally = permutation((1,) * n + mu), Counter()
                for f, c in long:
                    g = times(inverse(f), target)
                    if len(cycles(g)) == 1:
                        tally[tuple(x for x in c if x < n), tuple(x for x in cycles(g)[0] if x < n)] += 1
                orders = [(0,) + r for r in permutations(range(1, n))]
                for c1, c2 in product(orders, repeat=2):
                    f1, f2 = ([dict(zip(c, c[1:] + c[:1]))[x] for x in range(n)] for c in (c1, c2))
                    la = tuple(sorted(map(len, cycles(times(inverse(f1), inverse(f2)))), reverse=True))
                    assert number[la, mu] == tally[c1, c2]
                    cases += 1
    print(f'6. Proposition 6: {cases} cases')
    print('all checks passed')


if __name__ == '__main__':
    main()
