#!/usr/bin/env python3
"""Recompute the three path orbits and verify the attached incidence data."""
from itertools import combinations, permutations, product
from pathlib import Path

C = (2, 3, 4)
PAIRS = list(combinations(C, 2))
LABELS = [e for e in combinations(range(5), 2) for _ in range(1 + (e[0] < 2 <= e[1]))]


def mask(indices):
    return sum(1 << i for i in indices)


def positions(e):
    return [i for i, label in enumerate(LABELS) if label == tuple(sorted(e))]


def paths(i, j):
    for a, b, c in permutations(set(range(5)) - {i, j}):
        path = (i, a, b, c, j)
        for edges in product(*(positions(e) for e in zip(path, path[1:]))):
            yield mask(edges)


def patterns():
    stars = [mask(i for i, e in enumerate(LABELS) if v in e) for v in range(5)]
    for triple in product(*(paths(i, j) for i, j in PAIRS)):
        for s, t in combinations(range(3), 2):
            common, = set(PAIRS[s]) & set(PAIRS[t])
            overlap = triple[s] & triple[t]
            if overlap.bit_count() > 1 or overlap & stars[common]:
                break
        else:
            yield triple


def symmetries():
    for left, right in product(permutations((0, 1)), permutations(C)):
        p = left + right
        pairs = [PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS]
        targets = [positions((p[i], p[j]))[0] for i, j in LABELS]
        for bits in product((0, 1), repeat=6):
            switches = [0] + [v for b in bits for v in (b, 1-b)] + [0]*3
            yield pairs, [j+s for j, s in zip(targets, switches)]


def orbit(triple, group):
    src = [[i for i in range(16) if v >> i & 1] for v in triple]
    for perm, p in group:
        image = [0]*3
        for i, j in enumerate(perm):
            image[j] = mask(p[x] for x in src[i])
        yield tuple(image)


def verify(triple, columns):
    a = [0]*24

    def edge(i, j):
        a[i] |= 1 << j
        a[j] |= 1 << i

    edge(0, 1)
    for i, pair in enumerate(LABELS, start=5):
        for v in pair:
            edge(i, v)
    for j, (pair, bits) in enumerate(zip(PAIRS, triple), start=21):
        for v in pair:
            edge(j, v)
        for i in range(16):
            if bits >> i & 1:
                edge(j, 5+i)

    assert len(columns) == 75 and all(0 <= x < 1 << 24 for x in columns)
    near = [a[i] | (mask(j for j, x in enumerate(columns) if x >> i & 1) << 24)
            for i in range(24)]
    for i, row in enumerate(near):
        assert row.bit_count() == 14
        for j in range(i):
            assert (row & near[j]).bit_count() == 2 - (row >> j & 1)
    for x in columns:
        assert all((x & a[i]).bit_count() <= 2 - (x >> i & 1) for i in range(24))
        assert ((x >> 5) & 65535).bit_count() == 2 + (x & 31).bit_count()
    assert all((x & y).bit_count() <= 2 for x, y in combinations(columns, 2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    group = list(symmetries())
    remaining = set(patterns())
    print("labeled", len(remaining), "symmetries", len(group))
    lines = Path(__file__).with_name("incidence.txt").read_text().splitlines()
    for line in lines:
        values = list(map(int, line.split()))
        rep = tuple(values[:3])
        assert rep == min(remaining)
        current = set(orbit(rep, group))
        assert current <= remaining
        remaining -= current
        verify(rep, values[3:])
    assert not remaining
    print("orbits and checked partial incidence matrices", len(lines))
