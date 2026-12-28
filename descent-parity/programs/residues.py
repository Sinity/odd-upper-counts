"""Section 5 and Theorem 2.1: the table modulo four from multinomials and an incidence transform,
the joint law modulo 28, and the recursion on blocks against a direct calculation."""
if not __debug__: raise RuntimeError("Enable assertions")
from collections import Counter
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction as Q


def transform(n, modulus):
    # Drop only positions where *each* term including this cut is zero.
    cuts = [i for i in range(1, n) if comb(n, i) % modulus]
    assert len(cuts) <= 18
    table = bytearray(1 << len(cuts))
    fact = [factorial(i) for i in range(n + 1)]
    # Recursively enumerate cut lists. Partial coefficients never use division
    # modulo the modulus. The product telescopes to the full multinomial.
    def fill(at, last, mask, coeff):
        table[mask] = coeff % modulus
        for j in range(at, len(cuts)):
            c = cuts[j]
            mult = fact[n-last] // (fact[c-last] * fact[n-c])
            if coeff * mult % modulus:
                fill(j+1, c, mask | (1 << j), -coeff * mult)
    fill(0, 0, 0, 1)
    # Subset zeta transform. Entry at S now equals (-1)^|S| beta(S).
    for j in range(len(cuts)):
        jump = 1 << j
        for start in range(0, len(table), 2*jump):
            for t in range(start, start + jump):
                table[t + jump] = (table[t + jump] + table[t]) % modulus
    return cuts, table


def exact_table():
    expected = {3: (-2, 2, 4), 5: (4, -4, 16), 6: (-4, 0, 16), 10: (8, 0, 64), 7: (-4, -4, 64), 11: (3, -3, 64), 13: (5, -2, 64),
                21: (55, 9, 512), 14: (0, 0, 1), 22: (17, 0, 512),
                26: (17, 0, 512), 42: (107, 0, 2048)}
    for n, (a, b, d) in expected.items():
        cuts, f = transform(n, 4)
        counts = Counter(f)
        means = tuple(Q(counts[j] - counts[j+2], len(f)) for j in range(2))
        assert means == (Q(a,d),Q(b,d)), (n, means)
        print(n, len(cuts), sorted(counts.items()), *means)
    for n in (14, 28, 56, 112):
        cuts, f = transform(n, 28)
        assert len(cuts) < n - 1
        counts = Counter(f)
        assert all(counts[j] == counts[(j+7)%28] for j in range(28))
        # One unused cut makes both signs equally frequent.
        actual = [(counts[j]+counts[-j%28]) << (n-2-len(cuts)) for j in range(28)]
        assert sum(actual) == 1 << (n-1)
        assert all(actual[j] == actual[(j+7)%28] for j in range(28))
        print("mod 28", n, "active", len(cuts), "nonempty classes", sum(bool(x) for x in actual))
    # Verify a stronger joint law at n=56 without using a huge mod-1484 table.
    for p in (7, 53):
        assert all(comb(56, 4*j)%p == 0 for j in (1,2,3,4,5,6,8,9,10,12,13))


def blocks(n, p, r):
    groups = []
    i = 0
    while n:
        n, a = divmod(n, p)
        if a:
            if not groups or i - groups[-1][-1][0] >= r:
                groups.append([])
            groups[-1].append((i,a))
        i += 1
    answer = []
    for group in groups:
        s = max(0, group[0][0] - r + 1)
        answer.append((p**s, sum(a*p**(i-s) for i,a in group)))
    return answer


def check_box():
    cases = 0
    for p, r in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
        mod = p**r
        for n in range(1, 13):
            cuts, table = transform(n, mod)
            sh, b = zip(*blocks(n, p, r))
            vs = list(product(*(range(v+1) for v in b)))[1:]
            labels = {v:sum(i*j for i,j in zip(sh,v)) for v in vs}
            assert len(set(labels.values())) == len(vs) and labels[b] == n
            edges = {v:[(labels[u], prod(comb(x,y) for x,y in zip(v,u))) for u in vs
                        if u != v and all(y <= x for y,x in zip(u,v))] for v in vs}
            for mask in range(1 << (n-1)):
                values = {}
                for v in vs:
                    values[labels[v]] = (1 - sum(c * values[t] for t,c in edges[v]
                                                 if mask >> (t-1) & 1)) % mod
                index = sum(((mask >> (i-1)) & 1) << j for j,i in enumerate(cuts))
                assert values[n] == table[index], (n, p, r, mask)
                cases += 1
    print("box checks", cases)


def factor_four():
    """All n <= 14 directly: the lengths with Q_n(i) = 0."""
    good = []
    for n in range(1, 15):
        row = [[(j, comb(i, j) % 4) for j in range(1, i) if comb(i, j) % 4] for i in range(n+1)]
        total = [0]*4
        for mask in range(1 << (n-1)):
            f = [0]*(n+1)
            for i in range(1, n+1):
                if i == n or mask >> (i-1) & 1:
                    f[i] = (1 - sum(c*f[j] for j, c in row[i] if mask >> (j-1) & 1)) % 4
            total[f[n]*(-1)**bin(mask).count("1") % 4] += 1
        if total[0] == total[2] and total[1] == total[3]:
            good.append(n)
    assert good == [4, 8, 14], good
    print("Phi_4 divides Q_n for n <= 14 exactly at", good)


if __name__ == "__main__":
    exact_table()
    check_box()
    factor_four()
    print("ALL OK")
