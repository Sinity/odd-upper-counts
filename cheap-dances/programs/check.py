# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks the numbers in "Cheap dances in which everyone meets". Python 3.10, standard library, about a minute.
usage: python3 -I check.py"""
from itertools import combinations, permutations

N = lambda n: (n - 1) * (n - 2) // 2


def cost(p, q):
    return sum(abs(p.index(x) - q.index(x)) for x in p)


def met(rows):
    return {frozenset(z) for r in rows for z in zip(r, r[1:])}


def everyone(rows):
    n = len(rows[0])
    assert all(sorted(r) == sorted(rows[0]) for r in rows)
    return len(met(rows)) == n * (n - 1) // 2


def dance(text):
    rows = [tuple(int(c, 16) for c in r) for r in text.split()]
    return everyone(rows), sum(map(cost, rows, rows[1:]))


# 1. the dances
DANCES = {
    4: "0123 0213 0231 0321",
    7: "0123456 0124356 0214356 0254316 2054316 2054361 2064351 2640351",
    8: "01234567 01234657 01243657 06241357 06241537 60241753 61240753 61427053 61472503",
    9: "012345678 013245678 031245678 035241678 305246178 306245178 306245718 306247518 360247851 360847251 368047251"
       " 638047251 637048251",
    10: "0123456789 0213456789 0214356789 0214365789 0214635789 0214685739 0216485739 0261485739 0621485739 0624185739"
        " 0624185793 0624195783 0624915783 0694215783 6094215783 6049215783 6049715283 6940715283 6947015283 6947215083"
        " 6947215803",
    11: "0123456789a 0213456789a 0213546789a 0213547689a 0214537689a 0241537689a 0241573689a 0241579683a 024157968a3"
        " 024957168a3 042957168a3 042957186a3 042957816a3 042857916a3 048257916a3 048257a1693 048a5721693 408a5721693"
        " 480a5721693 48a05721693 48a05726193 48a25706193 4a825706193 4a825760193 4a825761093 4a825761903",
    12: "0123456789ab 0213456789ab 0214356789ab 021435678a9b 021475638a9b 024175638a9b 024175683a9b 024185673a9b"
        " 02418567a39b 0241856a739b 0241856a793b 0841256a793b 0841a562793b 084a1562793b 084a1562973b 084a2561973b"
        " 804a2561973b 824a0561973b 824a5061973b 824a5961073b 824a596107b3 824a5961b703 825a4961b703 825a4961b073"
        " 825a4b619073 825ab4619073 825ba4619073 82b5a4619073 8b25a4619073",
    13: "0123456789abc 0213456789abc 0213546789abc 0213547689abc 0214537689abc 0214573689abc 0214573689bac"
        " 0214579683bac 0241579683bac 0249571683bac 0429571683bac 042957168b3ac 04295716b83ac 0429571b683ac"
        " 042957b1683ac 042957b168a3c 042b579168a3c 04b2579168a3c 04b257a16893c 40b257a16893c 40b257a61893c"
        " 40b257a6189c3 40b257a618c93 40ba572618c93 40ba572816c93 4b0a572816c93 4ba0572816c93 4ba2570816c93"
        " 4ba257c816093 4ba2c75816093 2ba4c75816093 2ba4875c16093 2ba48751c6093 2ba487516c093 2ba487516c903",
}
BEST = {3: 2, 4: 6, 5: 10, 6: 16, 7: 24, 8: 34, 9: 46, 10: 60, 11: 76, 12: 92, 13: 114}
for n, text in DANCES.items():
    ok, c = dance(text)
    assert ok and c == BEST[n], (n, c)
    print(f"dance for {n} dancers: everyone meets, cost {c}")
eda = [tuple(range(8))]
for _ in range(3):
    eda.append(tuple(eda[-1][i] for i in (1, 3, 0, 5, 2, 7, 4, 6)))
assert everyone(eda) and sum(map(cost, eda, eda[1:])) == 42
print("Eda's dance: everyone meets, cost 42")


# 2. splitting a step (Lemma 4)
def reverses(p, q):
    return any(q.index(p[i]) > q.index(p[j]) > q.index(p[k]) for i, j, k in combinations(range(len(p)), 3))


def split_a(q):
    """exchanges from 0,1,..,n-1 to q as in the proof of (a), returns the sum of the distances"""
    row, total = list(range(len(q))), 0
    goal = {x: i for i, x in enumerate(q)}
    while tuple(row) != q:
        i = max(i for i, x in enumerate(row) if goal[x] > i)
        j = next(j for j in range(i + 1, goal[row[i]] + 1) if goal[row[j]] <= i)
        row[i], row[j] = row[j], row[i]
        total += j - i
    return total


for n in range(1, 8):
    for q in permutations(range(n)):
        d = cost(tuple(range(n)), q)
        assert 2 * split_a(q) == d
        inv = sum(q[i] > q[j] for i, j in combinations(range(n), 2))
        assert (2 * inv == d) == (not any(q[i] > q[j] > q[k] for i, j, k in combinations(range(n), 3)))
assert not any(reverses(a, b) for a, b in zip(eda, eda[1:]))  # Theorem 1 applies to Eda's dance
assert reverses((0, 1, 2), (2, 1, 0))
print("Lemma 4: all steps for up to seven dancers")

# 3. the schedule with (n-1)(n-2)/2 exchanges
for n in range(2, 26):
    rows = [tuple(range(n))]
    for x in range(2, n):
        for _ in range(x - 1):
            r = list(rows[-1])
            i = r.index(x)
            r[i - 1], r[i] = r[i], r[i - 1]
            rows.append(tuple(r))
    assert everyone(rows) and len(rows) - 1 == N(n)
print("schedule with (n-1)(n-2)/2 exchanges: n = 2..25")


# 4. exact least costs. Walks from the row 0,1,..,n-1; the sets of met pairs are bit masks.
def search(n, far, K):
    """least sum of distances <= K of a dance in which everyone meets, exchanges at distance <= far; None if there is none.
    The dance is cut at the exchange with which the sum first exceeds K // 2. (A shorter dance can be prolonged.)"""
    bit = {}
    for a, b in combinations(range(n), 2):
        bit[a, b] = bit[b, a] = 1 << len(bit) // 2
    start = tuple(range(n))
    H = K // 2
    levels = [{(start, sum(bit[z] for z in zip(start, start[1:])))}]
    for k in range(1, H + 1):
        new = set()
        for d in range(1, min(far, k, n - 1) + 1):
            for r, m in levels[k - d]:
                for i in range(n - d):
                    j = i + d
                    s = r[:i] + (r[j],) + r[i + 1:j] + (r[i],) + r[j + 1:]
                    t = m
                    for e in (i - 1, i, j - 1, j):
                        if 0 <= e < n - 1:
                            t |= bit[s[e], s[e + 1]]
                    new.add((s, t))
        levels.append(new)
    sets = [{m for _, m in lev} for lev in levels]
    best = None
    for d in range(1, min(far, n - 1) + 1):
        for i in range(n - d):
            if i > n - 1 - i - d:
                continue  # mirror image
            tau = list(range(n))
            tau[i], tau[i + d] = tau[i + d], tau[i]
            near = {frozenset(z) for z in zip(start, start[1:])} | {frozenset((tau[a], tau[a + 1])) for a in range(n - 1)}
            todo = [p for p in combinations(range(n), 2) if frozenset(p) not in near]
            src1 = [bit[p] for p in todo]
            src2 = [bit[tau[a], tau[b]] for a, b in todo]
            full = (1 << len(todo)) - 1

            def pack(m, src):
                return sum(1 << e for e, s in enumerate(src) if m & s)
            # closed[k]: bit x is set if some set of a walk of length k on the right side contains x
            closed = []
            for k in range(K - H):
                table = bytearray(max(1, (1 << len(todo)) // 8))
                for m in sets[k]:
                    x = pack(m, src2)
                    table[x >> 3] |= 1 << (x & 7)
                v = int.from_bytes(table, "little")
                for e in range(len(todo)):
                    v |= (v & HIGH(e, len(todo))) >> (1 << e)
                closed.append(v)
            closed = [v.to_bytes(max(1, (1 << len(todo)) // 8) + 1, "little") for v in closed]
            for k1 in range(H + 1):
                need = {full & ~pack(m, src1) for m in sets[k1]}
                for k2 in range(K - H):
                    s = k1 + d + k2
                    if s > K or (best is not None and s >= best):
                        continue
                    if any(closed[k2][x >> 3] >> (x & 7) & 1 for x in need):
                        best = s
    return best


_high = {}


def HIGH(e, size):
    """bits x < 2^size whose binary digit e is 1"""
    if (e, size) not in _high:
        block = ((1 << (1 << e)) - 1) << (1 << e)
        width = 2 << e
        while width < 1 << size:
            block |= block << width
            width *= 2
        _high[e, size] = block
    return _high[e, size]


for n in range(3, 8):
    assert search(n, 1, N(n)) == N(n)
print("exchanges of neighbours: exactly (n-1)(n-2)/2 for n = 3..7 by exhaustive search")
for n in range(3, 9):
    half = BEST[n] // 2
    assert search(n, n - 1, half) == half
    print(f"arbitrary steps, {n} dancers: least cost {2 * half} by exhaustive search", flush=True)


# 5. only dancers at starting distance <= r have to meet
def radius(n, r, far):
    """least sum of distances, breadth first over (row, met pairs), keeping only maximal sets for each row"""
    need = [p for p in combinations(range(n), 2) if 2 <= p[1] - p[0] <= r]
    bit = {}
    for e, (a, b) in enumerate(need):
        bit[a, b] = bit[b, a] = 1 << e
    full = (1 << len(need)) - 1
    start = tuple(range(n))
    levels, known, k = [{start: {0}}], {start: {0}}, 0
    while full:
        k += 1
        new = {}
        for d in range(1, min(far, k, n - 1) + 1):
            for row, masks in levels[k - d].items():
                for i in range(n - d):
                    j = i + d
                    s = row[:i] + (row[j],) + row[i + 1:j] + (row[i],) + row[j + 1:]
                    add = 0
                    for e in (i - 1, i, j - 1, j):
                        if 0 <= e < n - 1:
                            add |= bit.get((s[e], s[e + 1]), 0)
                    old = known.setdefault(s, set())
                    for m in masks:
                        m |= add
                        if m == full:
                            return k
                        if any(m & o == m for o in old):
                            continue
                        for o in [o for o in old if o & m == o]:
                            old.discard(o)
                            new.get(s, set()).discard(o)
                        old.add(m)
                        new.setdefault(s, set()).add(m)
        levels.append(new)
    return 0


for n in range(3, 7):
    assert 2 * radius(n, n - 1, n - 1) == BEST[n] and radius(n, n - 1, 1) == N(n)
print("least costs for n = 3..6 again, by a search from the first row on")
for n in range(3, 8):
    p = (n - 1) // 2
    assert radius(n, 2, 1) == radius(n, 2, n - 1) == p + p // 2
print("radius 2: 2(p + floor(p/2)) for n = 3..7, arbitrary steps and exchanges of neighbours")
TABLE = {4: [1, 3], 5: [3, 4, 6], 6: [3, 6, 8, 10], 7: [4, 9, 11, 13]}
for n, values in TABLE.items():
    assert [radius(n, r, 1) for r in range(2, 2 + len(values))] == values
print("table for larger radius: n = 4..7")
for n in range(3, 19):
    for r in range(2, n):
        B = sum(n - d for d in range(2, r + 1))
        for m in {r, (7 * r + 2) // 5}:  # length of the blocks, r or about sqrt(2) r
            row, count = list(range(n)), 0
            seen = met([row])

            def walk(i, j):  # the dancer on place i walks to the left to place j
                global count
                while i > j:
                    row[i - 1], row[i] = row[i], row[i - 1]
                    seen.update(met([row]))
                    i -= 1
                    count += 1
            starts = list(range(0, n, m))
            for t in starts[1:]:
                before, old = row[:], count
                for j in range(min(r, n - t)):
                    walk(t + j, t - r + 2 * j)
                count += count - old
                row = before
            for s in starts:
                for j in range(1, min(m, n - s)):
                    walk(s + j, s)
            assert all(frozenset(p) in seen for p in combinations(range(n), 2) if p[1] - p[0] <= r)
            inside = sum(1 for a, b in combinations(range(n), 2) if a // m == b // m)
            across = sum(1 for a, b in combinations(range(n), 2) if a // m != b // m and b - a <= r)
            assert count == inside + 2 * across
            assert m > r or 2 * count <= 3 * B + 4 * n
print("construction for every radius: n = 3..18")
print("ok")
