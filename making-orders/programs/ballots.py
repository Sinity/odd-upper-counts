#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 2 of "Orders from ballots, polynomials and a shuffle". Standard library only."""
from itertools import combinations, permutations

U, V = ("u1", "u2", "u3"), ("v1", "v2", "v3")
NINE = [("u1", "u2", "u3", "t", "o", "v1", "v2", "v3", "c")] + [
    (U[i], "o", V[i], "c", U[(i + 1) % 3], V[(i + 1) % 3], U[(i + 2) % 3], "t", V[(i + 2) % 3]) for i in range(3)]


def solutions(ballots):
    """Number of orders p for which some q makes the multigraph of (p, q) contain that of the ballots."""
    C, K = sorted(ballots[0]), len(ballots)
    n = len(C)
    pos = [{x: b.index(x) for x in C} for b in ballots]
    cnt = [[sum(p[x] < p[y] for p in pos) for y in C] for x in C]
    pre = [sum(1 << i for i in range(n) if cnt[i][j] == K) for j in range(n)]
    found = total = 0

    def fits(p):
        """The comparisons that p misses and the unanimous ones have a common linear extension."""
        need = [pre[j] | sum(1 << i for i in range(n) if i != j and 2 * cnt[i][j] >= K and p.index(i) > p.index(j))
                for j in range(n)]
        done = 0
        while done != (1 << n) - 1:
            new = [j for j in range(n) if not done >> j & 1 and need[j] & ~done == 0]
            if not new:
                return False
            done |= sum(1 << j for j in new)
        return True

    def go(p, used):
        nonlocal found, total
        if len(p) == n:
            total += 1
            found += fits(p)
            return
        for j in range(n):
            if not used >> j & 1 and pre[j] & ~used == 0:
                go(p + [j], used | 1 << j)
    go([], 0)
    return found, total


def profile(J, d):
    """The recursive profile: a list of ballots, one for each element of J in cyclic order."""
    if d == 0:
        return {i: [("b", ()), ("a", ())] for i in J}
    out = {}
    for s, i in enumerate(J):
        inner = [(j,) + v for j in (i,) for v in permutations([k for k in J if k != i], d - 1)]
        mid = []
        for j in J[s + 1:] + J[:s]:
            mid += [(x, (j,) + v) for x, v in profile([k for k in J if k != j], d - 1)[i]]
        out[i] = [("a", v) for v in inner] + mid + [("b", v) for v in inner]
    return out


if __name__ == "__main__":
    # the example in the question has solutions, for example the pair (1,2,3,4), (3,1,2,4)
    print("example of the question:", solutions([(1, 2, 3, 4), (1, 4, 3, 2), (2, 3, 1, 4), (3, 1, 2, 4)]))
    found, total = solutions(NINE)
    assert found == 0
    print("nine candidates: %d orders keep the unanimous comparisons, none has a partner" % total)
    for t in combinations(NINE, 3):
        assert solutions(list(t))[0] > 0
    for K in range(2, 6):
        for d in range(1, min(K, 4)):
            B = profile(list(range(K)), d)
            pos = [{x: r for r, x in enumerate(b)} for b in B.values()]
            W = list(permutations(range(K), d))
            assert all(len(b) == 2 * len(W) == len(set(b)) for b in B.values())
            for v in W:
                assert sum(p["b", v] < p["a", v] for p in pos) == K - d
                for w in W:
                    s = next((s for s in range(d) if v[s] != w[s]), None)
                    if s is not None:
                        rest = [k for k in range(K) if k not in v[:s]]
                        if rest[(rest.index(v[s]) + 1) % len(rest)] == w[s]:
                            assert all(p["a", v] < p["b", w] for p in pos)
    print("recursive profiles: K <= 5")
    print("all checks passed")
