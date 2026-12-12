"""Standard-library regressions for cubic.md. Run without -O."""
from itertools import combinations
from math import comb


def coefficient(p, k):
    if p < 0 or k < 0:
        return 0
    return sum(2**i * comb(p, k - i) * comb(k - i, i)
               for i in range(k // 2 + 1))


def check_arithmetic():
    for k, expected in [
        (5, [140, 229, 116, 29, 3, 0]),
        (6, [1946, 1974, 1008, 307, 53, 4, 0]),
    ]:
        row = [coefficient(p, k) - comb(p + k, k)
               for p in range(2 * k - 1, 3 * k)]
        while row:
            assert row[0] == expected.pop(0)
            row = [y - x for x, y in zip(row, row[1:])]
    for p in range(1, 101):
        prev, cur = 0, 1
        for k in range(1, (p + 1) // 2 + 1):
            nxt = coefficient(p, k)
            assert k * nxt == (p - k + 1) * cur + (4 * p - 2 * k + 4) * prev
            if k >= 5:
                assert nxt >= comb(p + k, k)
            prev, cur = cur, nxt
    for k in [3, 4]:
        for n in range(4 * k, 201):
            assert 3 * n * comb(n - 3, k - 3) <= (k + 1) * comb(n - k - 1, k - 1)


def neighbors(n, edges):
    g = [0] * n
    for v, w in edges:
        g[v] |= 1 << w
        g[w] |= 1 << v
    return g


def reach(g, start):
    while True:
        before = start
        for v, adj in enumerate(g):
            if start >> v & 1:
                start |= adj
        if before == start:
            return start


def dissociation_counts(g):
    counts = [0] * (len(g) + 1)
    for blue in range(1 << len(g)):
        if all((adj & blue).bit_count() <= 1
               for v, adj in enumerate(g) if blue >> v & 1):
            counts[blue.bit_count()] += 1
    return counts


def check_small():
    tested = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for edges in range(1 << len(pairs)):
            g = neighbors(n, (e for i, e in enumerate(pairs) if edges >> i & 1))
            degrees = [adj.bit_count() for adj in g]
            if any(d > 3 for d in degrees):
                continue
            low = sum(1 << v for v, d in enumerate(degrees) if d < 3)
            if reach(g, low) != (1 << n) - 1:
                continue
            counts = dissociation_counts(g)
            for k in range(n // 2 + 1):
                assert counts[k] >= coefficient(n - 2 * k, k)
            tested += 1
    print(tested, "labelled subcubic graphs without a cubic component checked")


def check_cut(g, side):
    n = len(g)
    full = (1 << n) - 1
    assert reach(g, 1) == full and all(a.bit_count() == 3 for a in g)
    boundary = sum(1 << v for v, adj in enumerate(g) if side >> v & 1 and adj & ~side)
    for v, adj in enumerate(g):
        if boundary >> v & 1:
            assert not (adj & boundary) and (adj & side).bit_count() == 2
    assert side.bit_count() + boundary.bit_count() <= n // 2 + 2
    small_fort = False
    failed = [0] * (n + 1)
    for initial in range(1 << n):
        blue = initial
        while True:
            old = blue
            for v, adj in enumerate(g):
                white = adj & ~blue
                if blue >> v & 1 and white.bit_count() == 1:
                    blue |= white
            if old == blue:
                break
        if blue != full:
            failed[initial.bit_count()] += 1
            fort = full ^ blue
            if not (fort & ~side) and 4 * fort.bit_count() <= n + 4:
                small_fort = True
    assert small_fort
    for k in range((n + 1) // 2):
        assert failed[k] >= comb(n - k - 1, k)


def check_examples():
    diamond = list(combinations(range(4), 2))[1:]  # K4 less the edge 0,1.
    for step, join in [
        (4, [(0, 4), (1, 5)]),
        (5, [(0, 4), (1, 4), (5, 9), (6, 9), (4, 9)]),
    ]:
        edges = diamond + [(a + step, b + step) for a, b in diamond] + join
        check_cut(neighbors(2 * step, edges), (1 << step) - 1)
    print("Two-edge cut and bridge examples checked by direct force closure")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    check_arithmetic()
    check_small()
    check_examples()
