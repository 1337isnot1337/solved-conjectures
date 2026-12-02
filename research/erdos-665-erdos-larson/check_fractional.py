from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import comb, lcm


def matchings(vertices):
    if not vertices:
        yield ()
        return
    root, *rest = vertices
    for j, v in enumerate(rest):
        for other in matchings(rest[:j] + rest[j + 1 :]):
            yield ((root, v),) + other


def check(q):
    size = q + 1 if q % 2 else q + 2
    vertices = list(range(size))
    edges = list(combinations(vertices, 2))
    labels = {edge: i for i, edge in enumerate(edges)}
    tangent_start = len(edges)
    empty_start = tangent_start + (size if q % 2 else 0)
    v = q * q + q + 1
    blank = list(range(empty_start, v))
    rows = []
    for x in vertices:
        row = [labels[e] for e in edges if x in e]
        if q % 2:
            row.append(tangent_start + x)
        rows.append((row, 1))
    categories = (
        [(0, q * q - 1)]
        if q % 2 == 0
        else [(0, q * (q - 1) // 2), (2, q * (q + 1) // 2)]
    )
    for fixed, total_mass in categories:
        types = []
        for singles in combinations(vertices, fixed):
            for pairing in matchings([x for x in vertices if x not in singles]):
                types.append(
                    [labels[e] for e in pairing] + [tangent_start + x for x in singles]
                )
        count_blank = q + 1 - len(types[0])
        weight = Fraction(total_mass, len(types) * comb(len(blank), count_blank))
        blank_sets = list(combinations(blank, count_blank))
        for kind in types:
            for extra in blank_sets:
                rows.append((kind + list(extra), weight))
    den = reduce(lcm, (Fraction(w).denominator for _, w in rows), 1)
    degree = Counter()
    pair = Counter()
    for row, w in rows:
        assert len(row) == q + 1
        times = int(w * den)
        for x in row:
            degree[x] += times
        for x, y in combinations(sorted(row), 2):
            pair[(x, y)] += times
    assert len(degree) == v and set(degree.values()) == {den * (q + 1)}
    assert len(pair) == comb(v, 2) and set(pair.values()) == {den}
    return len(rows) - size, den, len(pair)


for q in (3, 4, 5, 6):
    print(q, *check(q))
