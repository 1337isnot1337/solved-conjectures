#!/usr/bin/env python3
"""Finite cross-checks for the three-list no-unique-sums proof."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def sampling():
    """Enumerate separate fair samples on the two sides, including loops."""
    edges = list(product(range(3), repeat=2))
    masks = range(1 << 3)
    samples = [
        {e for e in edges if a >> e[0] & 1 and b >> e[1] & 1}
        for a, b in product(masks, repeat=2)
    ]
    n_cases = 0
    for mask in range(1, 1 << len(edges)):
        graph = {e for i, e in enumerate(edges) if mask >> i & 1}
        num = len(graph)
        degree = max(
            max(Counter(e[k] for e in graph).values()) for k in range(2)
        )
        hits = [graph & sample for sample in samples]
        mean = Fraction(sum(map(len, hits)), len(samples))
        var = Fraction(sum(len(hit) ** 2 for hit in hits), len(samples)) - mean**2
        assert mean == Fraction(num, 4)
        assert var <= mean + Fraction(degree * num, 4)
        for color in (
            lambda x, y: 0,
            lambda x, y: x,
            lambda x, y: (x + y) % 3,
            lambda x, y: (min(x, y), max(x, y)),
            lambda x, y: (x, y),
        ):
            cap = max(Counter(color(*e) for e in graph).values())
            total = 0
            for hit in hits:
                counts = Counter(color(*e) for e in hit)
                moment = sum(v**2 for v in counts.values())
                assert len(hit) ** 2 <= len(counts) * moment
                total += moment
            assert Fraction(total, len(samples)) <= mean * (1 + Fraction(cap, 2))
            n_cases += 1
    return n_cases


def forests():
    """Check the active matching and one fixed or parked root."""
    vertices = range(5)
    root = 5
    edges = list(combinations(range(6), 2))
    for mask in range(1 << len(edges)):
        adj = [set() for _ in range(6)]
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                adj[a].add(b)
                adj[b].add(a)
        matched = set()
        parent = {}
        for a, b in edges:
            if b != root and b in adj[a] and a not in matched and b not in matched:
                matched.update((a, b))
                parent[b] = a
        touched = {v for v in vertices if adj[v]}
        for v in touched - matched:
            assert adj[v] <= matched | {root}
            parent[v] = min(adj[v])
        assert 2 * len(parent) >= len(touched)
        for v, u in parent.items():
            assert u in adj[v] and parent.get(u, u) not in parent
    return 1 << len(edges)


def rows_if_admissible(labels, prime):
    fibers = defaultdict(list)
    for a, b in combinations_with_replacement(labels, 2):
        fibers[(a + b) % prime].append((a, b))
    if min(map(len, fibers.values())) < 2:
        return []
    rows = []
    for pairs in fibers.values():
        for (a, b), (c, d) in zip(pairs, pairs[1:] + pairs[:1]):
            assert {a, b}.isdisjoint((c, d))
            rows.append((a, b, c, d))
    return rows


def full_minor(rows, dim):
    """Select independent rows, returning the absolute determinant."""
    base = {}
    det = Fraction(1)
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(dim):
            if not v[i]:
                continue
            if i in base:
                v = [a - v[i] * b for a, b in zip(v, base[i])]
            else:
                det *= v[i]
                base[i] = [a / v[i] for a in v]
                break
        if len(base) == dim:
            assert det.denominator == 1
            return abs(det.numerator)
    raise AssertionError("missing pivot")


def three_lists():
    """Test signed redundant coordinates on small minimal admissible sets."""
    tested = 0
    for p in (3, 5, 7, 11, 13):
        minimal = []
        for size in range(2, p + 1):
            for a in combinations(range(p), size):
                if any(s.issubset(a) for s in minimal):
                    continue
                rows = rows_if_admissible(a, p)
                if not rows:
                    continue
                minimal.append(set(a))
                if 0 not in a:
                    continue
                # One copy of the first nonzero label in each of the three lists.
                marks = list(a[1:]) + [a[1], a[1]]
                dim = len(marks)
                f = {v: [0] * dim for v in a}
                for i, v in enumerate(a[1:]):
                    f[v][i] = 1
                    f[v][0] += 2
                    f[v][-2] -= 1
                    f[v][-1] -= 1
                matrix = [
                    [x + y - z - w for x, y, z, w in zip(f[b], f[c], f[d], f[e])]
                    for b, c, d, e in rows
                ] + [f[0]]
                for i, v in enumerate(marks):
                    matrix.append([int(j == i) - x for j, x in enumerate(f[v])])
                assert all(sum(x * y for x, y in zip(row, marks)) % p == 0
                           for row in matrix)
                det = full_minor(matrix, dim)
                assert det % p == 0 and 0 < det <= 18 ** (dim - 2) * 6 ** 2
                tested += 1
    return tested


if __name__ == "__main__":
    print("Colored sampling cases:", sampling())
    print("Rooted graphs:", forests())
    print("Minimal sets with redundant marks:", three_lists())
