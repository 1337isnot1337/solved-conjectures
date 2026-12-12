#!/usr/bin/env python3
"""Finite tests for the two-threshold proof. No numerical inference on h(n)."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random


def check_exponents():
    # Exponents of q, B and H, in that order, in (4) through (7).
    def add(*rows):
        return tuple(map(sum, zip(*rows, strict=True)))

    def power(row, exponent):
        return tuple(x * exponent for x in row)

    def dominates(row, *terms):
        for term in terms:
            assert all(x >= y for x, y in zip(row, term, strict=True)), (row, term)

    def absorb(term, exponent):
        # Cost of c T^a in T <= ... + O(c T^a) for a < 1.
        return power(term, 1 / (F(1) - exponent))

    half = F(1, 2)
    a, r, h = (13, 0, 0), (5, -1, 0), (5, 1, 1)
    inv = power(r, -1)
    heavy = add(power(a, 2), h, inv)
    weak_heavy = add(power(a, 3), (-3, 0, 0))
    assert heavy == (26, 2, 1) and weak_heavy == (36, 0, 0)
    triple = (37, 6, half)
    multiplier = add(power(a, F(5, 2)), power(inv, 3))
    dominates(triple, add(power(a, 4), power(inv, 3)), absorb(multiplier, half),
              add(multiplier, power(add(a, heavy), half)))
    discarded = add(power(triple, F(2, 3)), (F(16, 3), 0, 0))
    assert discarded == (30, 4, F(1, 3))
    square = (30, 4, 1)
    multiplier = add(power(a, F(3, 2)), power(inv, 2))
    mixed = [(add(a, heavy), F(0)), ((10, 0, 0), F(1)),
             (add(a, inv, power(weak_heavy, half)), half)]
    dominates(square, heavy, discarded, add(power(a, 3), power(inv, 2)))
    for coefficient, exponent in mixed:
        dominates(square, absorb(add(multiplier, power(coefficient, half)), exponent / 2))
    dominates((23, 3, half), add(inv, power(a, 2)), add(inv, a, power(square, half)))
    assert F(13, 31) - F(23, 55) == F(2, 1705)
    assert (13, 31) == (a[0], a[0] + 23 - r[0])


def check_seven():
    # Every graph containing a triangle can be relabelled with 0,1,2 adjacent.
    # Compare a direct independent-triple test to forbidden masks on these inputs.
    vertices = range(7)
    bits = {pair: 1 << i for i, pair in enumerate(combinations(vertices, 2))}

    def edge(i, j):
        return bits[tuple(sorted((i, j)))]

    def complete(indices):
        return sum(edge(i, j) for i, j in combinations(indices, 2))

    def diamond(u, v, i, j):
        return complete((u, v, i, j)) ^ edge(i, j)

    spindles = {diamond(u, v, a, b) | diamond(x, y, a, c) | edge(b, c)
                for a, b, c, u, v, x, y in permutations(vertices)}
    assert len(spindles) == 630 and all(m.bit_count() == 11 for m in spindles)
    fours = [complete(p) for p in combinations(vertices, 4)]
    triples = [complete(p) for p in combinations(vertices, 3)]
    triangle = complete((0, 1, 2))
    choices = [b for b in bits.values() if not (b & triangle)]
    graphs = [triangle]
    for b in choices:
        graphs += [m | b for m in graphs]
    ambiguous = 0
    for m in graphs:
        if any(m & t == 0 for t in triples):
            continue
        if any(m & t == t for t in fours):
            continue
        ambiguous += 1
        assert any(m & t == t for t in spindles)
    assert ambiguous
    print("anchored seven-vertex graphs", len(graphs), "requiring the spindle test", ambiguous)


def graph(parts, links):
    """Replace each vertex of a base graph by an independent set."""
    groups = []
    n = 0
    for size in parts:
        groups.append(range(n, n + size))
        n += size
    neighbors = [set() for _ in range(n)]
    for i, j in links:
        for u, v in product(groups[i], groups[j]):
            neighbors[u].add(v)
            neighbors[v].add(u)
    return neighbors


def check_selections():
    # The counts only require subsets of neighborhoods. No symmetry or expansion
    # is imposed here. We test the identities before using Hall's theorem.
    rng = Random(813)
    wheel = [(0, i) for i in range(1, 6)] + [(i, i % 5 + 1) for i in range(1, 6)]
    samples = [
        graph([1, 1, 5, 1, 1, 5], wheel),
        graph([1] * 6, wheel),
        graph([3, 4, 5], combinations(range(3), 2)),
        graph([2, 2, 2], combinations(range(3), 2)),
    ]
    classes = set()
    cases = 0
    for neighbors in samples:
        vertices = range(len(neighbors))
        edges = [(u, v) for u, v in combinations(vertices, 2) if v in neighbors[u]]
        independent = {}
        for v in vertices:
            supports = {}
            for z in vertices:
                if v == z:
                    continue
                common = neighbors[v] & neighbors[z]
                pairs = [set(e) for e in edges if set(e) <= common]
                if pairs:
                    assert z not in neighbors[v]
                    supports[z] = pairs
            large = {z for z, pairs in supports.items() if len(pairs) > 4}
            independent[v] = {z for z in large if not (neighbors[z] & large)}
            for z, pairs in supports.items():
                if z not in large:
                    classes.add("L")
                elif z in independent[v]:
                    classes.add("I")
                else:
                    classes.add("C")
                    assert len(set.intersection(*pairs)) == 1
                for y in neighbors[z] & supports.keys():
                    assert all(a & b for a in pairs for b in supports[y])
                    if y in large and z in large:
                        assert set.intersection(*pairs, *supports[y])
        for run in range(33):
            def select():
                return [{v for v in ns if not run or rng.randrange(4)} for ns in neighbors]

            x, y = select(), select()
            cells = sum(len(x[u] & neighbors[v]) for u in vertices for v in x[u])
            assert cells == 2 * sum(a in ns and b in ns for a, b in edges for ns in x)
            for k in (1, 2, 3):
                direct = swapped = upper = 0
                for v in vertices:
                    rows = [u for u in neighbors[v] if v in y[u]]
                    for tips in combinations(independent[v], k):
                        chosen = {u for u in rows if set(tips) <= x[u]}
                        direct += sum(a in chosen and b in chosen for a, b in edges)
                for u, w in edges:
                    common = x[u] & x[w]
                    centers = y[u] & y[w]
                    swapped += sum(comb(len(common & independent[v]), k) for v in centers)
                    upper += len(common) ** k * len(centers)
                assert direct == swapped <= upper
                cases += 1
    assert classes == {"L", "I", "C"}
    print("ordered-selection moment checks", cases, "extender classes", sorted(classes))


def check_columns():
    # Unequal row lengths. Verify the large-column vector bound without radicals
    # using the pairwise Cauchy inequality, and the small-column total bound.
    rng = Random(31)
    for _ in range(128):
        p = rng.randrange(1, 20)
        d = rng.randrange(1, 100)
        columns = [[rng.randrange(p + 1) for _ in range(8)] for _ in range(11)]
        small = [c for c in columns if sum(c) <= d]
        large = [c for c in columns if sum(c) > d]
        for left, right in product(large, repeat=2):
            dot = sum(a * b for a, b in zip(left, right, strict=True))
            assert dot**2 <= p**2 * sum(left) * sum(right)
        totals = [sum(c[i] for c in small) for i in range(8)]
        assert sum(t * t for t in totals) <= p * len(columns) * sum(totals)


if __name__ == "__main__":
    check_exponents()
    check_seven()
    check_selections()
    check_columns()
    print("exact exponent checks and 128 column arrays passed")
