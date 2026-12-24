"""Direct domination checks for the one-sided quotient theorems."""

from functools import cache
from itertools import combinations


def graph(n, edges):
    # A tuple of closed neighborhood bitsets.
    rows = [1 << i for i in range(n)]
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def clique(n):
    return ((1 << n) - 1,) * n


def path(n):
    return graph(n, [(i, i + 1) for i in range(n - 1)])


def expand(g, sizes):
    labels = [i for i, size in enumerate(sizes) for _ in range(size)]
    return graph(len(labels), ((a, b) for a, b in combinations(range(len(labels)), 2)
                               if g[labels[a]] >> labels[b] & 1))


def product(k, h):
    d = len(h)
    return tuple((h[j] << (i * d)) | sum(1 << (r * d + j) for r in range(len(k)) if k[i] >> r & 1)
                 for i in range(len(k)) for j in range(d))


def minimum(g, weights=None):
    # Every cover must choose one closed neighbor of any uncovered vertex.
    cost = weights or [1] * len(g)
    choices = [[j for j in range(len(g)) if row >> j & 1] for row in g]

    @cache
    def cover(uncovered):
        if not uncovered:
            return 0
        i = (uncovered & -uncovered).bit_length() - 1
        return min(cost[j] + cover(uncovered & ~g[j]) for j in choices[i])

    return cover((1 << len(g)) - 1)


def join(h):
    whole = (1 << len(h)) - 1
    return any(all((whole ^ t) & ~h[i] == 0 for i in range(len(h)) if t >> i & 1)
               for t in range(1, whole))


def domination():
    checked = tight = strict = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            h = graph(n, (p for b, p in enumerate(pairs) if bits >> b & 1))
            t = minimum(h)
            r = minimum(product(clique(t), h))
            assert r >= t
            if r == t < n:
                assert join(h) and t <= 2
                tight += 1
            if 2 < t < n:
                assert r > t
                strict += 1
            checked += 1
    assert (checked, tight, strict) == (1099, 327, 146)
    print(f"Checked {checked} labelled H of orders 1 to 5 with K_gamma(H).")
    print(f"Equality with gamma(H) < |H| in {tight} cases. Strict range in {strict} cases.")

    cycle4 = graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    # By monotonicity it suffices to exclude sets one smaller than the witness.
    g21 = product(clique(3), path(7))
    witness = (0, 1, 2, 6, 11, 18)

    def covers(vertices):
        chosen = sum(1 << i for i in vertices)
        return all(row & chosen for row in g21)

    assert covers(witness)
    assert not any(covers(s) for s in combinations(range(21), 5))

    corona3 = graph(6, [*combinations(range(3), 2), (0, 3), (1, 4), (2, 5)])
    for block in range(1, 64):
        envelope = 0
        for j in range(6):
            if block >> j & 1:
                envelope |= corona3[j]
        assert (envelope & 7).bit_count() >= min(3, block.bit_count())
    graph18 = product(clique(3), corona3)
    assert not any(all(any(row >> j & 1 for j in s) for row in graph18)
                   for s in combinations(range(18), 4))
    assert any(all(any(row >> j & 1 for j in s) for row in graph18)
               for s in combinations(range(18), 5))

    cases = [
        ("K3 x corona(K3)", path(1), [3], corona3, 5),
        ("K2 x C4", path(1), [2], cycle4, 2),
        ("K2 x P4", path(1), [2], path(4), 3),
        ("K3 x P7", path(1), [3], path(7), 6),
        ("P4[K3] x (K2 + 2K1)", path(4), [3] * 4, graph(4, [(0, 1)]), 8),
        ("P5[1,3,3,3,3] x K3", path(5), [1, 3, 3, 3, 3], clique(3), 6),
    ]
    for name, g, sizes, h, expected in cases:
        k = expand(g, sizes)
        t = minimum(h)
        assert minimum(k) == minimum(g)
        bound = minimum(g, [min(m, len(h)) for m in sizes])
        actual = minimum(product(k, h))
        if sizes == [1, 3, 3, 3, 3]:
            assert bound == 4 > min(sizes) * minimum(g)
        assert bound <= actual
        assert actual == expected
        if min(sizes) >= t and 2 < t < len(h):
            assert actual > t * minimum(g)
        print(f"{name}  weighted {bound}  product of gammas {minimum(g) * t}  actual {actual}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    domination()
