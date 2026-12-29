"""Section 7: the pairing rule, the sign and vanishing for columns of any heights, generating functions, two rows.
Exact integers and fractions only. A few seconds."""
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import permutations, product
from math import factorial, prod


def descents(f, C):
    return sum(f[a] > f[b] for a in C for b in C if b[0] == a[0] + 1)


def rule(f, C):
    """Return the partner and k, or None and 0 for an unpaired filling."""
    for k in range(len(C), 0, -1):
        e = sum(1 for a in C for b in C if b[0] == a[0] + 1 and f[a] <= k and f[b] <= k)
        if e % 2:
            return {c: k + 1 - v if v <= k else v for c, v in f.items()}, k
    return None, 0


def sign(h):
    return (-1) ** sum(h[i] * h[i + 1] for i in range(1, len(h) - 1, 2))


def direct(h):
    """All fillings. Checks the rule and returns D and T."""
    C = [(i, r) for i, x in enumerate(h) for r in range(x)]
    D = T = 0
    for p in permutations(range(1, len(C) + 1)):
        f = dict(zip(C, p))
        s = (-1) ** descents(f, C)
        D += s
        g, k = rule(f, C)
        even = all(sum(f[d] < f[c] for d in C if abs(d[0] - c[0]) == 1) % 2 == 0 for c in C)
        assert even == (g is None)
        if g is None:
            T += 1
            assert s == sign(h)
        else:
            assert (-1) ** descents(g, C) == -s and rule(g, C) == (f, k)
    return D, T


def counts(h):
    """D and T divided by the product of h_i!, by removing the largest entry."""
    N = len(h)

    @lru_cache(None)
    def go(r):
        if not any(r):
            return 1, 1
        d = t = 0
        for i in range(N):
            if r[i]:
                a, b = go(r[:i] + (r[i] - 1,) + r[i + 1:])
                right = r[i + 1] if i + 1 < N else 0
                left = r[i - 1] if i else 0
                d += (-1) ** right * a
                t += b * ((left + right) % 2 == 0)
        return d, t
    return go(tuple(h))


def D(h):
    return counts(h)[0] * prod(map(factorial, h))


def criterion(h):
    g = (0,) + tuple(h) + (0,)
    d = 0
    for i in range(1, len(g)):
        d += (-1) ** i * ((g[i - 1] + g[i]) % 2)
        if g[i] < abs(d):
            return False
    return d == 0


# truncated power series in y_1..y_N
def mul(a, b, top):
    r = {}
    for m, x in a.items():
        for n, y in b.items():
            if sum(m) + sum(n) <= top:
                k = tuple(i + j for i, j in zip(m, n))
                r[k] = r.get(k, 0) + x * y
    return {k: v for k, v in r.items() if v}


def add(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}


def generating(N, top):
    """Theorem on generating functions, all parity patterns, up to the given degree."""
    n = N + 1
    one = {(0,) * N: Q(1)}
    J = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(N):
        J[i][i + 1] = J[i + 1][i] = {tuple(int(j == i) for j in range(N)): Q(1)}
    tanh = [Q(0)] * (top + 2)
    for k in range(top + 1):
        tanh[k + 1] = (int(k == 0) - sum(tanh[a] * tanh[k - a] for a in range(k + 1))) / Q(k + 1)
    P = [[dict(one) if i == j else {} for j in range(n)] for i in range(n)]
    T = [[{} for _ in range(n)] for _ in range(n)]
    L = {}                                             # half the trace of log cosh J
    for k in range(1, top + 1):
        P = [[reduce(add, [mul(P[i][l], J[l][j], top) for l in range(n)], {}) for j in range(n)]
             for i in range(n)]
        for i in range(n):
            L = add(L, P[i][i], tanh[k - 1] / k / 2)
            for j in range(n):
                T[i][j] = add(T[i][j], P[i][j], tanh[k])
    Z, term = dict(one), dict(one)
    for k in range(1, top // 2 + 1):
        term = mul(term, L, top)
        Z = add(Z, term, Q(1, factorial(k)))

    def pfaffian(v):                                   # exponent of i -> series
        if not v:
            return {0: dict(one)}
        r = {}
        for q in range(1, len(v)):
            for x, s in pfaffian(v[1:q] + v[q + 1:]).items():
                k = (x + v[q] - v[0]) % 4
                r[k] = add(r.get(k, {}), mul(T[v[0]][v[q]], s, top), (-1) ** (q - 1))
        return r
    done = 0
    for S in product((0, 1), repeat=N):
        g = (0,) + S + (0,)
        F = {}
        for x, s in pfaffian([i for i in range(n) if g[i] != g[i + 1]]).items():
            k = (x - sum(S)) % 4
            assert k % 2 == 0 or not s
            F = add(F, s, 1 - k)
        F = mul(F, Z, top)
        for h in product(*(range(p, top + 1, 2) for p in S)):
            if sum(h) <= top:
                assert F.get(h, 0) * factorial(sum(h)) == counts(h)[0]
                done += 1
    return done


def two_rows(top):
    """D_N for two rows from the integral recursion and from the closed form."""
    f, a = {0: Q(1)}, [1]
    for N in range(1, top + 1):
        a.append(sum(c / (p + 1) for p, c in f.items()) * factorial(2 * N))
        g = {}
        for p, c in f.items():
            g[0] = g.get(0, 0) + c * Q(p, (p + 1) * (p + 2))
            g[p + 2] = g.get(p + 2, 0) + c * Q(2, (p + 1) * (p + 2))
        f = g
    # cosh k = sum 2^n t^2n/(2n)!,  (k/2) sinh k = sum 2^n n t^2n/(2n)!
    num = [Q(2 ** n, factorial(2 * n)) for n in range(top + 1)]
    den = [Q(2 ** n * (1 - n), factorial(2 * n)) for n in range(top + 1)]
    c = []
    for n in range(top + 1):
        c.append((num[n] - sum(c[i] * den[n - i] for i in range(n))) / den[0])
    assert [x * factorial(2 * n) for n, x in enumerate(c)] == a
    return a


if __name__ == "__main__":
    shapes = [(2,), (2, 2), (2, 2, 2), (3, 3), (1,) * 5, (1,) * 7, (3, 1, 3), (1, 2, 3), (4, 2),
              (1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (2, 3, 2), (2, 1, 1, 2), (1, 2, 2, 1), (3, 2, 1, 1)]
    for h in shapes:
        d, t = direct(h)
        assert d == sign(h) * t == D(h) and counts(h)[1] * prod(map(factorial, h)) == t
    print("pairing on every filling of", len(shapes), "shapes")
    n = 0
    for N in range(1, 11):
        top = [0, 9, 9, 7, 5, 4, 3, 3, 2, 2, 2][N]
        cap = {6: 14, 7: 13, 8: 12, 9: 13, 10: 12}.get(N, 99)
        for h in product(range(N < 7 and 0 or 1, top + 1), repeat=N):
            if sum(h) <= cap:
                d, t = counts(h)
                assert d == sign(h) * t and (t > 0) == criterion(h), h
                n += 1
    print("sign and vanishing for", n, "height vectors")
    for m in range(1, 8, 2):
        assert (D((1, 1, 2, 2, m, 2, 2, 1, 1)) == 0) == (m == 1)
    assert D((1, 1, 2, 2, 1, 1)) == 0
    a = two_rows(30)
    assert all(a[N] == D((2,) * N) for N in range(1, 9))
    assert a[1:7] == [2, 8, 144, 3200, 152320, 8672256]
    print("two rows, closed form and recursion up to N = 30")
    for N, top in [(1, 12), (2, 12), (3, 10), (4, 9), (5, 8), (6, 7)]:
        print("generating functions, N =", N, "degree", top, "coefficients", generating(N, top))
    for h in range(1, 7):
        print("h =", h, [D((h,) * N) for N in range(1, 6)])
