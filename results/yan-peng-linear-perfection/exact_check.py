"""Exact finite checks of identities in CELLS, ROUNDING, CORE, and PLACEMENT."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def falling(n, i):
    return prod(n - j for j in range(i))


def count_test(r, cells):
    """Unscaled counts. Each ordered tuple has weight equal to a mass product."""
    w = (1, 2, 3, 2, 1)
    t = sum(w)
    n = len(set(cells) - {None})
    rem = [i for i, a in enumerate(cells) if a is None]
    s = sum(w[i] for i in rem)
    b = comb(r, 2)
    edges = list(combinations(range(5), r))
    beta = Fraction(1, 5)
    pairs = list(combinations(range(r), 2))

    def same(i, j):
        return cells[i] is not None and cells[i] == cells[j]

    def weight(seq):
        return prod(w[v] for v in seq)

    balanced = sum(
        Fraction(comb(r, j) * s**j * (t - s)**(r-j) * falling(n, r-j), n**(r-j))
        for j in range(r + 1)
    )
    clean = 0
    missing_cell_total = 0
    problematic = []
    for draw in product(range(5), repeat=r):
        repeated = any(same(draw[i], draw[j]) for i, j in pairs)
        if not repeated:
            clean += weight(draw)
            if all(x not in rem for x in draw):
                missing_cell_total += weight(draw)
        e_pairs = [tuple(sorted((draw[i], draw[j]))) for i, j in pairs
                   if draw[i] in rem and draw[j] in rem]
        if e_pairs and (repeated or len(e_pairs) >= 2):
            problematic.append((weight(draw), repeated, e_pairs))
    assert clean <= balanced
    pair_den = t**(r-2)
    overlaps = {}
    for mask in range(1 << len(edges)):
        completion = Counter()
        success = 0
        missing_cells = missing_cell_total
        tags = 0
        for i, edge in enumerate(edges):
            if not (mask >> i) & 1:
                continue
            value = factorial(r) * weight(edge)
            success += value
            repeats = sum(same(u, v) for u, v in combinations(edge, 2))
            tags += repeats * value
            if not repeats and all(v not in rem for v in edge):
                missing_cells -= value
            for u, v in combinations(edge, 2):
                completion[u, v] += factorial(r-2) * weight(edge) // (w[u] * w[v])
        # D times t^(r-2) via pair links, independently via tagged edges.
        gained = sum(2 * w[u] * w[v] * k for (u, v), k in completion.items() if same(u, v))
        assert b * gained == tags
        near = frozenset((u, v) for u in rem for v in rem if u <= v
                         and completion[u, v] <= beta * pair_den)
        q = sum(w[u] * w[v] * (1 if u == v else 2) for u, v in near)
        if near not in overlaps:
            # Exact overcount by restricted pairs on a draw with cell repeat,
            # and all but one pair on a draw without a cell repeat.
            overlaps[near] = sum(
                value * max(0, sum(x in near for x in ep) - int(not repeat))
                for value, repeat, ep in problematic
            )
        upper = clean + tags - missing_cells - b * (1-beta) * q * pair_den + overlaps[near]
        assert 0 <= missing_cells and success <= upper
    return 1 << len(edges)


def tiny_remainder_test():
    # A clique of t-1 cells and an extra singleton of probability z.
    for r in range(3, 9):
        for t in (10, 1000, 10**6):
            def d(k):
                return Fraction(falling(t-1, k), (t-1)**k)
            for m in (20, 100, 500):
                z = Fraction(1, 2**m)
                improved = (1-z)**r * d(r) + r*z*(1-z)**(r-1)*d(r-1)
                assert improved > d(r)
                scaled = (improved-d(r))*t**2/comb(r, 2)
                assert 0 < scaled < 3*z*t


def linearity_test():
    # Lines of the binary projective space on 15 points and of AG(2,3).
    binary = {tuple(sorted((i, j, i ^ j))) for i in range(1, 16) for j in range(1, i)}
    affine = {
        tuple(sorted(3*((a+i*d) % 3) + (b+i*e) % 3 for i in range(3)))
        for a, b in product(range(3), repeat=2)
        for d, e in ((0, 1), (1, 0), (1, 1), (1, 2))
    }
    # A partial linear system in uniformity 4 on 13 points.
    cyclic = {tuple(sorted((i+j) % 13 for j in (0, 1, 3, 9))) for i in range(13)}
    histories = 0
    for lines in (binary, affine, cyclic):
        pts = set().union(*lines)
        lookup = {}
        for e in lines:
            for p in combinations(e, 2):
                assert p not in lookup
                lookup[p] = e
        assert len(lookup) == comb(len(pts), 2)
        for point in pts:
            link = [set(e)-{point} for e in lines if point in e]
            assert sum(map(len, link)) == len(set().union(*link)) == len(pts)-1
            for first, second in permutations(link, 2):
                for e in lines:
                    if point not in e:
                        assert len(first.intersection(e)) <= 1
                        assert len(second.intersection(e)) <= 1
                histories += 1
        # Two disjoint requests with no third slot on either edge,
        # and no intersection of the requested edges, have disjoint completions.
        for a, b in combinations(lookup, 2):
            ea, eb = set(lookup[a]), set(lookup[b])
            if ea != eb:
                assert len(ea & eb) <= 1
                if set(a) & set(b):
                    assert not ((ea-set(a)) & (eb-set(b)))
    return histories


if __name__ == "__main__":
    profiles = [(0, 0, 1, 2, None), (0, 0, 1, None, None),
                (0, 0, 1, 1, None), (0, 1, 2, 3, None)]
    for k in (3, 4, 5):
        print("weighted count tests", k, sum(count_test(k, p) for p in profiles))
    tiny_remainder_test()
    print("strict gain at tiny masses", 54)
    print("ordered pairs of star edges", linearity_test())
