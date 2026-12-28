"""Cross-check inverse growth diagrams and finite bounds on both masks."""
from fractions import Fraction
from math import isqrt
import witness as ref


def path(capacities, content, transpose):
    heights = [0] * len(capacities)
    word = []
    word_rows = []
    for size in content:
        rows = []
        order = sorted(range(len(heights)), key=lambda i: heights[i] - capacities[i])
        for i in order[:size]:
            heights[i] += 1
            assert heights[i] <= capacities[i]
            rows.append(heights[i])
        for r in sorted(rows, reverse=True):
            if transpose:
                word.append(1 + word_rows.count(r))
                word_rows.append(r)
            else:
                word.append(r)
    assert heights == capacities
    return word[::-1]


def recover(n, s, t):
    if s.bit_count() < t.bit_count():
        w = recover(n, t, s)
        return ref.inverse(w) if w else None
    alpha = ref.runs(n, t)
    delta = ref.runs(n, ((1 << (n - 1)) - 1) ^ s)
    a = len(alpha)
    prefix = [min(n - a + j, sum(min(j, v) for v in delta)) for j in range(a + 1)]
    if any(sum(sorted(alpha, reverse=True)[:j]) > prefix[j] for j in range(1, a + 1)):
        return None
    shape = [y - x for x, y in zip(prefix, prefix[1:])]
    dual = [sum(w > j for w in shape) for j in range(shape[0])]
    x, y = path(shape, delta, True), path(dual, alpha, False)
    out = [None] * n
    for i, r in enumerate(x):
        for j in range(n):
            if r == y[j] and r:
                r -= 1
                y[j] -= 1
                if not r:
                    assert out[n - i - 1] is None
                    out[n - i - 1] = n - j
        assert r == 0
    assert not any(y)
    return out


def failed(x, y, limit):
    x = sorted(x, reverse=True)
    return any(sum(x[:k]) > sum(min(k, t) for t in y)
               for k in range(1, min(len(x), limit) + 1))


def verify(n):
    m = n - 1
    all_masks = range(1 << m)
    runs = [ref.runs(n, x) for x in all_masks]
    one = possible = starts = 0
    light = Fraction(0)
    for y, parts in enumerate(runs):
        q = len(parts)
        cost = q - 1 + sum(t > 1 for t in parts)
        light += Fraction(1, 2 ** cost)
        count = 0
        for x, lengths in enumerate(runs):
            miss = failed(lengths, parts, n)
            assert miss == (failed(lengths, parts, isqrt(n)) or failed(parts, lengths, isqrt(n)))
            one += miss
            hit = sum(t > q for t in lengths[1:])
            assert not hit or miss
            assert q * hit <= n
            count += hit
            if n <= 8:
                w = recover(n, x, y)
                assert w == ref.witness(n, x, y)
                if w:
                    assert (ref.desc(w), ref.desc(ref.inverse(w))) == (x, y)
                    possible += 1
        assert count == max(0, m - q) * 2 ** max(0, m - q - 1)
        starts += q * count
    if n <= 8:
        assert possible + 2 * one == 4 ** m
    assert light <= 2 * Fraction(10, 7) ** m
    assert 36 * starts >= (2*m*m + m - 9) * 3 ** m
    assert n * one >= starts
    if n >= 6:
        assert n * 3 ** m <= 36 * one
    print(n, one, 'failures in one orientation')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for size in range(1, 11):
        verify(size)
