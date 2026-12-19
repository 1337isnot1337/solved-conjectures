"""Finite checks for boxes.md. Run with Python 3 and assertions enabled."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod


def subsets(xs):
    for bits in product((0, 1), repeat=len(xs)):
        yield frozenset(x for x, bit in zip(xs, bits) if bit)


def boxes(e):
    return [(x, y) for x, y in product(e, repeat=2)
            if all(z in e for z in product(*zip(x, y)))]


def partitions(n):
    """Restricted growth strings enumerate all unlabelled partitions."""
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for c in range(max(p, default=-1) + 2):
            yield p + (c,)


def exhaustive(lengths):
    k = len(lengths)
    cells = list(product(*map(range, lengths)))
    choices = list(product(*map(partitions, lengths)))
    power = 2**k - 2
    count = 0
    for e in subsets(cells):
        count += 1
        m = len(e)
        if m == 0:
            continue
        pairs = boxes(e)
        b = len(pairs)
        counts = [Counter(x[i] for x in e) for i in range(k)]
        # exp2(-m I) = numer / denom. Raise the inequality to power m.
        numer = prod(c**c for col in counts for c in col.values())
        denom = m**((k - 1)*m)
        assert b**m * denom**power >= m**(2*m) * numer**power
        deg = sum(any(a == b for a, b in zip(x, y)) for x, y in pairs)
        assert deg <= m * sum(max(c.values()) for c in counts)
        for p in choices:
            restricted = sum(all(axis[a] == axis[b]
                                 for axis, a, b in zip(p, x, y))
                             for x, y in pairs)
            assert restricted * prod(len(set(axis)) for axis in p) >= b
    print("grid", lengths, count, "sets,", len(choices), "partition tuples")


def multiplicity(a):
    sums = Counter(x+y for x, y in combinations_with_replacement(a, 2))
    return max(sums.values(), default=0)


def translates():
    tested = [0, 0, 0, 0]
    for a in subsets(range(12)):
        g = multiplicity(a)
        if g > 3:
            continue
        tested[g] += 1
        for d in range(1, 12):
            for e in range(d+1, 12-d):
                shape = {0, d, e, d+e}
                starts = [z for z in a if {z+p for p in shape} <= a]
                if g <= 2:
                    assert len(starts) <= 1
                for z, w in product(starts, repeat=2):
                    assert {z+p for p in shape} & {w+p for p in shape}
    print("subsets of [0,12) by maximum multiplicity from 0 to 3", tested)
    tested = 0
    for steps in product(range(1, 9), repeat=3):
        p = {sum(t) for t in product(*[(0, d) for d in steps])}
        if len(p) < 8:
            continue
        for z in range(1, 26):
            q = {x+z for x in p}
            g = multiplicity(p | q)
            if not (p & q):
                assert g >= 8
            if g <= 7:
                assert z in {a-b for a in p for b in p}
            tested += 1
    print("three-dimensional translates", tested)


def mixed():
    # Test the four-function inequality used for the prefix bound.
    cells = list(product(range(2), repeat=2))
    es = list(subsets(cells))
    bs = {e: len(boxes(e)) for e in es}
    tests = 0
    for f, g, h, l in product(es, repeat=4):
        mixed_count = sum((a, c) in f and (b, c) in g and
                          (a, d) in h and (b, d) in l
                          for a, b, c, d in product(range(2), repeat=4))
        assert mixed_count**4 <= bs[f]*bs[g]*bs[h]*bs[l]
        tests += 1
    print("mixed rectangle inequalities", tests)


def common_steps():
    # Three charts with different steps and disjoint images in one B_2[2].
    # The first two charts survive with different nondegenerate step vectors.
    charts = [
        ((13, 9), (1, 16), 0, ((0, 4), (0, 2))),
        ((8, 12), (2, 32), 10000, ((0, 4), (0, 2))),
        ((7, 7), (4, 32), 1000000, ((0, 3), (0, 3))),
    ]
    big = tuple(max(q[i] for _, q, _, _ in charts) for i in range(2))
    height = tuple(min(length[i] // (big[i]//q[i])
                       for length, q, _, _ in charts) for i in range(2))
    a = set()
    shapes = Counter()
    for length, q, base, occ in charts:
        e = set(product(*occ))
        assert all(0 <= x[i] < length[i] for x in e for i in range(2))
        image = {base + sum(u*v for u, v in zip(x, q)) for x in e}
        assert len(image) == len(e) and not (a & image)
        a |= image
        p = []
        for n, u, v, h in zip(length, q, big, height):
            assert v % u == 0
            s = v//u
            axis = [(x % s, (x//s)//h) for x in range(n)]
            assert len(set(axis))*h <= 2*n
            p.append(axis)
        pairs = boxes(e)
        kept = [(x, y) for x, y in pairs
                if all(axis[a] == axis[b] for axis, a, b in zip(p, x, y))]
        assert 4*prod(length)*len(kept) >= prod(height)*len(pairs)
        for x, y in kept:
            d = tuple(u*abs(v-w) for u, v, w in zip(q, x, y))
            assert all(t % u == 0 and t < u*h
                       for t, u, h in zip(d, big, height))
            if all(d):
                shapes[d] += 1
    assert multiplicity(a) == 2
    assert len(shapes) >= 2 and max(shapes.values()) == 4
    print("common steps", big, "lengths", height, "shapes", sorted(shapes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    for dims in [(4,), (3, 3), (2, 2, 2)]:
        exhaustive(dims)
    translates()
    mixed()
    common_steps()
