#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 3 of "Orders from ballots, polynomials and a shuffle". Standard library only."""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import permutations, product
from math import exp, factorial, log, pi, prod, sqrt, tanh

getcontext().prec = 60


def orders(s, d):
    """All strict orders of the values at s of the polynomials of degree at most d."""
    values, power = [(Q(0),) * len(s)], [Q(1)] * len(s)
    for _ in range(d):
        power = [a * b for a, b in zip(power, s)]
        values += [tuple(a + b for a, b in zip(v, power)) for v in values]
    return {tuple(sorted(range(len(s)), key=lambda i: v[i])) for v in values if len(set(v)) == len(s)}


def exponents(v):
    """The polynomial of Theorem 3.1."""
    T, last, K = 8 * len(v) ** 2, 0, []
    for i, x in enumerate(v, 1):
        K += [T ** (2 * i - 1) + 2 * h + (x < last) for h in range(abs(x - last))]
        last = x
    assert len(set(K)) == len(K)
    return K


if __name__ == "__main__":
    for N in range(1, 6):
        T, worst = 8 * N ** 2, Decimal(0)
        logs = [(1 - Decimal(T) ** (-2 * j)).ln() for j in range(1, N + 1)]
        vectors = list(product(range(N + 1), repeat=N)) if N < 5 else list(permutations(range(1, N + 1)))
        for v in vectors:
            K = exponents(v)
            for x, w in zip(v, logs):
                worst = max(worst, abs(sum((-1) ** k * (k * w).exp() for k in K) - x))
        assert worst <= Decimal("0.25")
        print("Theorem 3.1: N = %d, %d vectors, largest error %.4f" % (N, len(vectors), worst))

    for s, d in (([Q(-1, 2), Q(0)], 2), ([Q(-13, 10), Q(-9, 10), Q(-2, 5)], 5),
                 ([Q(-121, 100), Q(-97, 100), Q(-58, 100), Q(18, 100)], 10)):
        assert len(orders(s, d)) == factorial(len(s))
        print("degree %d is enough for N = %d" % (d, len(s)))
    assert len(orders([Q(-1, 4 ** i) for i in range(1, 6)], 10)) == 2
    near = [d for d in range(1, 16) if len(orders([-1 + Q(i, 10) for i in (1, 2, 3)], d)) == 6]
    assert near
    print("the numbers -0.9, -0.8, -0.7 have all 6 orders from degree", near[0])

    for N in (2, 3, 5, 10, 30, 100, 300):  # the lower bound for B_i(q_i) in Theorem 3.3
        delta = pi / sqrt(N)
        L = pi ** 2 / delta + 2 * log(sqrt(8) * 2 * N ** 2 * (N + 1))
        e = [exp(-L - i * delta) for i in range(1, N + 1)]
        low = min((1 - a) / sqrt(a * (2 - a)) * prod(abs(a - b) / (a + b - a * b) for b in e if b != a) for a in e)
        assert e[0] <= 0.5 and low >= 2 * N ** 2 * (N + 1)
        assert sum(-2 * log(tanh(m * delta / 2)) for m in range(1, 40 * N)) <= pi ** 2 / 2 / delta
        d = (log(8) - log(e[-1])) / e[-1]
        print("Theorem 3.3: N = %d, min |B_i(q_i)| / (2N^2(N+1)) = %.1f, log(degree) / sqrt(N) = %.2f" %
              (N, low / (2 * N ** 2 * (N + 1)), log(d) / sqrt(N)))
    # the coefficients of one of the functions B_i have square sum 1
    q, i, n = [0.5, 0.7, 0.8, 0.9], 2, 2000
    c = [0.0, sqrt(1 - q[i] ** 2)] + [0.0] * n
    for j, a in enumerate(q):  # divide by 1 - a z and multiply by z - q_j for j != i
        for k in range(1, len(c)):
            c[k] += a * c[k - 1]
        if j != i:
            c = [(c[k - 1] if k else 0.0) - a * c[k] for k in range(len(c))]
    assert abs(sum(x * x for x in c) - 1) < 1e-9
    assert all(abs(sum(x * a ** k for k, x in enumerate(c))) < 1e-9 for j, a in enumerate(q) if j != i)
    print("all checks passed")
