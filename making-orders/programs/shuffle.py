#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 4 of "Orders from ballots, polynomials and a shuffle". Standard library only."""
from collections import Counter
from math import lcm


def shuffle(s):
    return s if len(s) <= 1 else shuffle(s[::2]) + shuffle(s[1::2])


def reverse(x, b):
    r = 0
    for _ in range(b):
        r, x = 2 * r + (x & 1), x >> 1
    return r


def cycles(P, mark=None):
    """Cycle type. With mark, also the length of the cycle containing it."""
    seen, out, special = bytearray(len(P)), Counter(), None
    for i in range(len(P)):
        if not seen[i]:
            j, c, hit = i, 0, False
            while not seen[j]:
                seen[j], hit, c = 1, hit or j == mark, c + 1
                j = P[j]
            out[c] += 1
            if hit:
                special = c
    return special, out


def shifted(b):
    """Type of x -> R_b(x) + 1 on the integers modulo 2^b, as stated in Theorem 4.2."""
    if b % 2:
        return 2 ** b, Counter({2 ** b: 1})
    m = b // 2
    if m == 1:
        return 3, Counter({3: 1, 1: 1})
    t = Counter({2 ** (m + 1) - 1: 1, 2 ** (m + 1) - 3: 1, 2 ** m: 2 ** (m - 2)})
    for i in range(m - 2):
        t[2 ** (m + 2) - 12 * 2 ** i] += 2 ** i
    return 2 ** (m + 1) - 1, t


if __name__ == "__main__":
    P = {n: shuffle(list(range(n))) for n in range(1, 1500)}
    for n in P:
        b = (n - 1).bit_length()
        assert P[n] == [r for r in (reverse(j, b) for j in range(2 ** b)) if r < n]
    order = {n: lcm(*cycles(P[n])[1]) for n in P}
    assert [order[n] for n in range(1, 15)] == [1, 1, 2, 2, 3, 4, 2, 2, 8, 9, 12, 28, 8, 42]
    for n in range(3, 1500):
        assert (order[n] == 2) == (n & (n - 1) == 0 or n & (n + 1) == 0)
    long = [n for n in range(3, 1500) if n - 1 in cycles(P[n])[1]]
    assert long == [3, 9, 10, 21, 33, 34, 129, 130, 133, 135, 513, 514, 522]
    print("bit reversal, order two and cycles of length n - 1: n < 1500")

    for b in range(1, 16):
        N = 2 ** b
        sp, t = shifted(b)
        assert sum(l * m for l, m in t.items()) == N
        assert cycles([(reverse(x, b) + 1) % N for x in range(N)], N - 1) == (sp, t)
        assert cycles(shuffle(list(range(N + 1))))[1] == t + Counter({1: 1})
        if b >= 3:
            sp, t = shifted(b - 2)
            want = cycles([reverse(x, b - 2) for x in range(N // 4)])[1]
            want.update({3 * sp - 2: 1})
            t[sp] -= 1
            for l, m in t.items():
                want[3 * l] += m
            assert cycles(shuffle(list(range(N - 2))))[1] == +want
        if b % 2 and b >= 3:
            assert cycles(shuffle(list(range(N + 2))))[1] == Counter({1: 1, N + 1: 1})
    print("cycle types for 2^b+1, 2^b-2 and 2^b+2: b <= 15")

    for m in range(2, 6):
        L = 2 ** m * lcm(2 ** (m + 1) - 1, *(2 ** j - 3 for j in range(3, m + 2)))
        assert L == lcm(*cycles(shuffle(list(range(4 ** m + 1))))[1])
        print("order for n = %d: %d" % (4 ** m + 1, L))

    for c in (3, 5, 7, 9, 11):
        M = 2 ** c
        E = [(reverse(x, c) + 2) % M for x in range(M)]
        orbit, x = {1}, E[1]
        while x != 1:
            orbit.add(x)
            x = E[x]
        assert len(orbit) == M // 2 and 2 not in orbit
    print("two cycles of x -> R(x) + 2")
    print("all checks passed")
