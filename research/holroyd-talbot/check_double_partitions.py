"""Exact finite comparisons for the independent-trace and double-partition arguments.

Python 3.10+ standard library. No search result or assertion is a proof dependency.
"""

from itertools import combinations, product
from math import comb


def require(value, label):
    if not value:
        raise ValueError(label)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def masks(n, k):
    return [sum(1 << i for i in c) for c in combinations(range(n), k)]


def intersecting_generators(items):
    yield ()
    for i, a in enumerate(items):
        allowed = [b for b in items[i + 1:] if (a & b) and (a & b) != a]
        for rest in intersecting_generators(allowed):
            yield (a,) + rest


def check_tilts():
    count = tests = 0
    for s in range(1, 6):
        layers = [masks(s, k) for k in range(s + 1)]
        profiles = set()
        for gs in intersecting_generators(sum(layers[1:], [])):
            count += 1
            profiles.add(tuple(sum(any(g & b == g for g in gs) for b in layer)
                               for layer in layers))
        for a in profiles:
            for k in range(1, 8):
                for p in range(max(0, 2 * k - s), 2 * k + 4):
                    nums = [comb(p, k - t) * a[t] for t in range(min(s, k) + 1)]
                    dens = [0] + [comb(p, k - t) * comb(s - 1, t - 1)
                                  for t in range(1, min(s, k) + 1)]
                    n, d = sum(nums), sum(dens)
                    require(d == comb(p + s - 1, k - 1), (s, k, p))
                    for end in range(1, min(s, k) + 1):
                        # Every nonnegative decreasing tilt is a sum of prefixes.
                        require(sum(nums[:end + 1]) * d <= sum(dens[:end + 1]) * n,
                                (s, k, p, end, a))
                        tests += 1
    return count, tests


def maximal_traces():
    """On a six-point first part union, orient all ten complementary triples.

    The lower sets that can be adjoined are exactly those whose every
    triple extension is present. Two disjoint lower sets would extend to
    complementary triples. A maximal system must choose a triple from each
    pair, since two blockers forcing opposite choices would be disjoint.
    """
    triples = masks(6, 3)
    pairs = [(t, t ^ 63) for t in triples if t & 1]
    down = {b: {t for t in triples if t & b == b} for b in masks(6, 1) + masks(6, 2)}
    for choices in product(*pairs):
        selected = set(choices)
        selected.update(b for b, up in down.items() if up <= selected)
        require(all(a & b for a, b in combinations(selected, 2)), selected)
        yield selected


def parts(total, minimum=1):
    if not total:
        yield ()
    for first in range(minimum, total + 1):
        for rest in parts(total - first, first):
            yield (first,) + rest


def multiplicities(sizes, orders):
    """Independent count by generating each outside-block choice and size."""
    ways = [[0] * 4 for _ in range(64)]
    ranges = [range(min(3, s) + 1) for s in sizes]
    for sizes_used in product(*ranges):
        occupied = 0
        weight = 1
        degree = sum(sizes_used)
        if degree > 3:
            continue
        offset = 0
        for n, b, l in zip(sizes, orders, sizes_used):
            if l:
                occupied |= ((1 << n) - 1) << offset
                weight *= (b - 1) * comb(n, l)
            offset += n
        for trace in range(1, 64):
            k = degree + trace.bit_count()
            if k <= 3 and not occupied & trace:
                ways[trace][k] += weight
    return ways


def check_balanced():
    traces = list(maximal_traces())
    require(len(traces) == 1024, "complement orientations")
    instances = tests = equalities = 0
    for sizes in parts(6):
        q = len(sizes)
        if q < 3:
            continue
        for orders in [(2,) * q, (3,) * q, tuple(range(2, q + 2))]:
            ways = multiplicities(sizes, orders)
            instances += 1
            for coeff in ((0, 0, 0, 1), (0, 3, 5, 1), (0, 0, 1, 7)):
                weights = [sum(a * b for a, b in zip(row, coeff)) for row in ways]
                delta = max(sum(w for t, w in enumerate(weights) if t & x)
                            for x in bits(63))
                for family in traces:
                    score = sum(weights[t] for t in family)
                    require(score <= delta, (sizes, orders, coeff, family))
                    if score == delta:
                        equalities += 1
                        require(any(all(t & x for t in family if weights[t])
                                    for x in bits(63)), (sizes, orders, coeff, family))
                    tests += 1
    return instances, tests, equalities


def check_extensions():
    """All outside graphs on 3 labels with all 3-by-3 cross neighborhoods.

    The first 3 labels are an independent set O. Check the exact-availability
    grouping for all six-vertex examples and every p <= mu - |S|.
    """
    graphs = tests = short = 0
    for edges in range(8):
        pairs = {pair for j, pair in enumerate(masks(3, 2)) if edges >> j & 1}
        allowed = [u for u in range(8) if not any(u & e == e for e in pairs)]
        for neighbors in product(range(8), repeat=3):
            graphs += 1
            types = {}
            for u in allowed:
                s = 7
                for bit in bits(u):
                    s &= ~neighbors[bit.bit_length() - 1]
                types[u] = s
            mu = min(u.bit_count() + s.bit_count() for u, s in types.items()
                     if not any(types.get(u | bit) == s for bit in bits(7 ^ u)))
            for s in set(types.values()):
                sizes = [u.bit_count() for u, t in types.items() if t == s]
                if min(sizes) + s.bit_count() < mu:
                    short += 1
                for p in range(1, mu - s.bit_count() + 1):
                    for l in range(p):
                        require((p - l) * sizes.count(l) <= (l + 1) * sizes.count(l + 1),
                                (edges, neighbors, mu, s, sizes, p, l))
                        tests += 1
    require(short > 0, "no short outside sets tested")
    return graphs, tests, short


if __name__ == "__main__":
    print("intersecting antichains, tilted comparisons", check_tilts())
    print("graphs, extension comparisons, groups with short sets", check_extensions())
    print("balanced profiles, weighted comparisons, equalities", check_balanced())
