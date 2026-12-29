#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""No profile with at most 8 candidates is a counterexample. Needs numpy and scipy.

usage: small.py n [part parts]

The unanimous comparisons of a profile form a poset, and the ballots are linear extensions. For each poset the
search branches over the comparisons that are made by at least half of the ballots. Call i<j blocked if at most
half of the ballots make this comparison. A pair of extensions covers everything if and only if the two never
agree in a blocked comparison. So for each pair one of the common comparisons must be blocked. A branch ends
when its blocked comparisons cannot hold together. Linear programming proposes integer weights as a
certificate for this, and the certificate is then verified in integer arithmetic. Nothing else depends on floating
point numbers. Skipped posets: disconnected ones and ordinal sums, which reduce to smaller posets, and posets with
two extensions that agree only in the relations of the poset."""
import sys
import time

import numpy as np
from scipy.optimize import linprog


def canonical(dn):
    """A canonical form of a poset given by its strict down-sets (bit masks)."""
    n = len(dn)
    up = [sum(1 << j for j in range(n) if dn[j] >> i & 1) for i in range(n)]

    def refine(col):
        while True:
            key = [(col[i], sorted(col[j] for j in range(n) if dn[i] >> j & 1),
                    sorted(col[j] for j in range(n) if up[i] >> j & 1)) for i in range(n)]
            rank = {repr(k): r for r, k in enumerate(sorted({repr(k): k for k in key}.values()))}
            new = [rank[repr(k)] for k in key]
            if len(set(new)) == len(set(col)):
                return new
            col = new

    best = None

    def go(col):
        nonlocal best
        cells = {}
        for i, c in enumerate(col):
            cells.setdefault(c, []).append(i)
        cell = next((cells[c] for c in sorted(cells) if len(cells[c]) > 1), None)
        if cell is None:
            code = tuple(sorted((col[i], sum(1 << col[j] for j in range(n) if dn[i] >> j & 1)) for i in range(n)))
            best = code if best is None or code < best else best
            return
        done = set()
        for i in cell:
            if (dn[i], up[i]) not in done:  # elements with the same relations are exchangeable
                done.add((dn[i], up[i]))
                go(refine([2 * c + (j != i) for j, c in enumerate(col)]))
    go(refine([0] * n))
    return tuple(d for _, d in best)


def posets(n):
    """All posets with n elements up to isomorphism. The last element added is maximal."""
    level = {()}
    for m in range(n):
        new = set()
        for dn in level:
            for ideal in range(1 << m):
                if all(dn[i] & ~ideal == 0 for i in range(m) if ideal >> i & 1):
                    new.add(canonical(dn + (ideal,)))
        level = new
    return sorted(level)


def reducible(dn):
    n = len(dn)
    rel = [[dn[j] >> i & 1 or dn[i] >> j & 1 for j in range(n)] for i in range(n)]
    for want in (True, False):  # components of the comparability graph and of its complement
        seen, todo = {0}, [0]
        while todo:
            i = todo.pop()
            for j in range(n):
                if j != i and bool(rel[i][j]) == want and j not in seen:
                    seen.add(j)
                    todo.append(j)
        if len(seen) < n:
            return True
    return False


def extensions(dn):
    n, out, cur = len(dn), [], []

    def go(used):
        if len(cur) == n:
            out.append(tuple(cur))
            return
        for v in range(n):
            if not used >> v & 1 and dn[v] & ~used == 0:
                cur.append(v)
                go(used | 1 << v)
                cur.pop()
    go(0)
    return out


def search(dn, stats):
    """Returns blocked comparisons that defeat all pairs, or None after an exact exhaustive search."""
    n, ext = len(dn), extensions(dn)
    pos = np.array([[e.index(v) for v in range(n)] for e in ext])
    free = [(i, j) for i in range(n) for j in range(i + 1, n) if not (dn[j] >> i & 1 or dn[i] >> j & 1)]
    m = len(free)
    # comparison k is i<j and comparison m+k is j<i
    holds = np.array([pos[:, i] < pos[:, j] for i, j in free] + [pos[:, i] > pos[:, j] for i, j in free]).astype(np.int64)
    masks = np.zeros(len(ext), dtype=np.uint64)
    for k in range(2 * m):
        masks |= holds[k].astype(np.uint64) << np.uint64(k)
    a, b = np.triu_indices(len(ext))
    agree = np.unique(masks[a] & masks[b])
    agree = agree[np.argsort(np.bitwise_count(agree), kind="stable")]
    if agree[0] == 0:
        stats["dimension two"] += 1
        return None
    certificates = []

    def impossible(blocked):
        """Exact proof that the comparisons in blocked are not all made by at most half of the ballots."""
        for c in certificates:
            if c & ~blocked == 0:
                return True
        ks = [k for k in range(2 * m) if blocked >> k & 1]
        if not ks:
            return False
        A = np.hstack([holds[ks].T.T.astype(float), -np.ones((len(ks), 1))])
        cost = np.zeros(len(ext) + 1)
        cost[-1] = 1
        r = linprog(cost, A_ub=A, b_ub=np.zeros(len(ks)), A_eq=np.hstack([np.ones((1, len(ext))), [[0]]]), b_eq=[1],
                    bounds=(0, None), method="highs")
        stats["programs"] += 1
        w = np.maximum(np.rint(-r.ineqlin.marginals * 10 ** 6), 0).astype(np.int64)
        if 2 * int((w @ holds[ks]).min()) > int(w.sum()):  # every extension makes more than half of the weight
            certificates.append(sum(1 << k for k, x in zip(ks, w) if x))
            return True
        return False

    def go(blocked):
        stats["nodes"] += 1
        if impossible(blocked):
            return None
        ok = np.nonzero((agree & np.uint64(blocked)) == 0)[0]
        if len(ok) == 0:
            return blocked
        common = int(agree[ok[0]])
        for k in range(2 * m):
            if common >> k & 1:
                r = go(blocked | 1 << k)
                if r is not None:
                    return r
                blocked |= 1 << (k + m if k < m else k - m)  # otherwise more than half make it
        return None
    return go(0)


if __name__ == "__main__":
    n = int(sys.argv[1])
    part, parts = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
    start = time.time()
    P = posets(n)
    assert len(P) == [1, 1, 2, 5, 16, 63, 318, 2045, 16999][n]
    rest = [p for p in P if n > 1 and not reducible(p)]
    stats = {"dimension two": 0, "nodes": 0, "programs": 0}
    todo = rest[part::parts]
    for p in todo:
        r = search(p, stats)
        if r is not None:
            print("open case", p, bin(r))
    print("n = %d, part %d of %d: %d of %d posets are irreducible, %d done, %s, %.0f s" %
          (n, part, parts, len(rest), len(P), len(todo), stats, time.time() - start))
