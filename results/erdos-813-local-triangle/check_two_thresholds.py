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
    cases = weighted = 0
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
            weighted += check_weighted_counts(neighbors, edges, independent, x)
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
    assert weighted > 0
    print("weighted row edges", weighted)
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


def check_weighted_exponents():
    # Exponents of q, B, H and the dyadic variable lambda in WEIGHTED.md.
    def add(*rows):
        return tuple(map(sum, zip(*rows, strict=True)))

    def power(row, exponent):
        return tuple(x * exponent for x in row)

    def dominates(row, *terms):
        for term in terms:
            assert all(x >= y for x, y in zip(row, term, strict=True)), (row, term)

    a, r = (8, 0, 0, 0), (3, -1, 0, 0)
    degree, load = (3, 1, 1, 0), (7, 1, 1, 0)
    t = (18, 0, 1, 0)
    t0 = (4, 0, F(1, 4), 0)
    tau = add(t0, (0, 0, 0, -1))
    weak_degree, weak_expansion = (6, 0, 1, F(3, 2)), (2, 0, 0, F(7, 4))
    large = add(power(a, 2), degree, power(r, -1))
    assert large == (16, 2, 1, 0)
    # Use H <= O(q^14) to replace H^1 by q^2 H^(6/7).
    assert F(14) * (1 - F(6, 7)) == 2
    value = (18, 3, F(6, 7), 0)
    for length in (t0, tau):
        s = add(t, power(length, -2))
        p2 = add(power(a, 2), power(load, F(2, 3)), power(s, F(1, 3)))
        dominates(p2, power(a, 3))
        if length == t0:
            dominates(value, add(p2, power(r, -2)))
            continue
        p1 = power(add(s, p2), F(1, 2))
        dominates(p1, power(a, 2))
        small = add(load, p1, power(weak_degree, -1))
        cost = add(power(tau, 2), weak_expansion, a)
        dominates(value, small, cost)
        assert small[3] == F(-1, 6) and cost[3] == F(-1, 4)
    weak = add(power(a, 2), weak_degree, power(weak_expansion, -1))
    low = add(a, power(weak_expansion, -1), t)
    high = add(a, power(r, -1), power(add(t, weak), F(1, 2)))
    assert low[3] == F(-7, 4) and high[3] == F(-1, 8)
    mixed = (24, 2, 1, 0)
    dominates(mixed, low, high, add(a, large))
    dominates(value, add(power(add(power(a, 3), mixed), F(1, 2)), power(r, -2)))
    dominates((14, F(5, 2), F(3, 7), 0),
              add(power(a, 2), power(r, -1)), add(a, power(value, F(1, 2)), power(r, -1)))
    assert F(8, 19) > F(13, 31)


def check_weighted_counts(neighbors, edges, independent, x):
    vertices = range(len(x))
    t = {(u, v): len(x[u] & x[v]) for a, b in edges for u, v in [(a, b), (b, a)]}
    load = {(u, z): sum(t[u, w] for w in neighbors[u] if z in x[w])
            for u in vertices for z in x[u]}
    assert sum(load.values()) == 2 * sum(t[e] ** 2 for e in edges)
    limit = max(load.values(), default=0)
    count = 0
    for level in (2, 3, 4):
        rows = [{v for v in neighbors[u] if level <= t[u, v] < 2 * level}
                for u in vertices]
        for v in vertices:
            in_edges = [(u, w) for u, w in edges if u in rows[v] and w in rows[v]]
            pairs = sum(comb(len(x[u] & x[w] & independent[v]), 2) for u, w in in_edges)
            budget = sum(len(x[u] & independent[v]) for u in rows[v])
            assert pairs <= limit * budget
            count += len(in_edges)
        # Switch from the center v to u in (12), checking all supporting labels.
        for u in vertices:
            by_label = {}
            for v in rows[u]:
                for w in rows[v] & neighbors[u]:
                    marked = (x[v] & x[w]) - {u}
                    assert 2 * len(marked) * t[v, w] >= level**2
                    for z in marked:
                        by_label.setdefault(z, []).append((v, w))
            cost = 0
            for z, records in by_label.items():
                total = sum(t[e] for e in records)
                if z in independent[u]:
                    cost += total
                else:
                    assert total <= 8 * limit
                v, w = records[0]
                for other in neighbors[z] & by_label.keys():
                    assert other in x[v] or other in x[w]
            assert cost <= limit * sum(len(x[v] & independent[u]) for v in rows[u])
    return count


if __name__ == "__main__":
    check_exponents()
    check_weighted_exponents()
    check_seven()
    check_selections()
    check_columns()
    print("exact exponent checks and 128 column arrays passed")
