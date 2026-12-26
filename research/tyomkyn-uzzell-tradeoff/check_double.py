"""Finite checks of the two-active-part integer count."""

from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_examples.py")))
Graph, turan = tools["Graph"], tools["turan"]


def doubles(q, m):
    return 2 * q**m + sum(j**m for j in range(1, q))


def double_singles(n, r, m, budget, endpoint):
    """Evaluate the formula. The caller is responsible for its hypotheses."""
    d = r - 1
    h = (
        budget - turan(n, r) + turan(n - 2, r)
        + (2 * d + 1) * m - d * m * (m - 1) + doubles(d - 1, m)
    ) // (m - 1)
    return 2 + r * m + h + int(endpoint)


def graph_check(r, m, first, second, spare, residue):
    """Actual maximal graphs with balanced parts, including all omitted edges."""
    q = r - 2
    high = r - 1
    assert r >= 4 and m >= 2
    assert q**m + 1 + m * q <= second <= first <= (q + 1) ** m
    assert 0 <= residue < r and spare > 0
    # Part 0 has one nonuser at the endpoint, at least two otherwise.
    order = first + m + spare - (residue > 0)
    n = 2 + r * order + residue
    parts = [range(2 + i, n, r) for i in range(r)]
    assert len(parts[0]) == first + m + spare and len(parts[1]) >= second + m + 2
    g = Graph(n, r)
    expected = {0, 1}
    missing = set()
    cells = [[p[s] for p in parts] for s in range(m)]
    for s, cell in enumerate(cells):
        expected.update(cell)
        for v in cell:
            for z in range(2):
                g.join(v, z)
        missing.add(frozenset(cell[:2]))
        for t, other in enumerate(cells):
            if s != t:
                for v in other[:-1]:
                    missing.add(frozenset([v, cell[-1]]))

    for i, p in enumerate(parts):
        if i < 2:
            private = 1 - i
            alphabet = [private, *range(2, r)]
            words = list(product(alphabet, repeat=m))
            words.sort(key=lambda w: 0 if private not in w else 1 + m - w.count(private))
            words = words[:(first if i == 0 else second)]
        else:
            words = list(product(range(i + 1, r), repeat=m))
        nonusers = p[m + len(words):]
        assert len(nonusers) >= 2 or i == 0 and spare == 1
        if len(nonusers) == 1:
            expected.add(nonusers[0])
        for u, w in zip(p[m:m + len(words)], words, strict=True):
            expected.add(u)
            pivots = [i] if i < 2 and (1 - i) in w else [0, 1]
            for z in pivots:
                g.join(u, z)
            for cell, a in zip(cells, w, strict=True):
                missing.add(frozenset([u, cell[a]]))
    for p, other in combinations(parts, 2):
        for x, y in product(p, other):
            if frozenset([x, y]) not in missing:
                g.join(x, y)

    cost = g.deficit()
    for offset in [-1, 0, m - 2, m - 1]:
        assert double_singles(n, r, m, cost + offset, spare == 1) == (
            len(expected) + offset // (m - 1)
        )
    # No greedy additions. Every nonedge must be blocked from the outset.
    assert g.finish(0, expected) == cost
    return n


def order_check(q, m):
    """All coordinate orders, up to relabelling the first."""
    import math
    count = 0
    best = sum(j**m for j in range(q))
    for tail in product(permutations(range(q)), repeat=m - 1):
        orders = [tuple(range(q)), *tail]
        counts = list(zip(*orders))
        value = sum(math.prod(c) for c in counts)
        assert value <= best
        if any(max(c) >= 2 and min(c) != max(c) for c in counts):
            # AM-GM gap on two entries, rounded down to integer arithmetic.
            y = next(max(c) for c in counts if max(c) >= 2 and min(c) != max(c))
            assert (best - value) * m >= (
                math.isqrt(y**m) - math.isqrt((y - 1) ** m) - 1
            ) ** 2
        count += 1
    return count


def main():
    graphs = []
    for r, m in [(4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (7, 2)]:
        q = r - 2
        lo, hi = q**m + 1 + m * q, (q + 1) ** m
        for spare, residue in [(3, 0), (3, 1), (2, r - 1)]:
            graphs.append(graph_check(r, m, hi, lo, spare, residue))
        if lo < hi:
            for residue in [0, r - 1]:
                graphs.append(graph_check(r, m, hi, lo, 1, residue))
    print("Blocked graphs", len(graphs), "maximum order", max(graphs))
    print("Coordinate orders", sum(order_check(q, m) for q, m in [
        (2, 7), (3, 6), (4, 4), (5, 3), (6, 2)
    ]))


if __name__ == "__main__":
    main()
