"""Sharp ceilings for the best legal split of a rooted seven-set (Python 3.10+)."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

from start import cycles, moves

# Vertices 0,...,5, with a seventh root. Use bit masks on the six vertices.
ALL = 63
EDGES = [x for x in range(64) if x.bit_count() == 2]
SPLITS = [x for x in range(64) if x & 1 and x.bit_count() == 3]
CROSS = {p: tuple(int((p & a).bit_count() == 1) for a in SPLITS) for p in EDGES}
# A missed pair specifies four ordinary points. Pair these in one of three ways.
WAYS = {p: [(a, b) for a, b in combinations(EDGES, 2)
            if a | b == ALL ^ p] for p in EDGES}


def realize(pairs, forbidden, h):
    """Choose disjoint edge sets for doubles. Remaining edges get fresh colors."""
    def roots(left, avail, required, k):
        if not k:
            return []
        for e in left:
            for v in range(6):
                bit = 1 << v
                if not bit & avail or bit & e:
                    continue
                t = bit | e
                cut = t if t & 1 else ALL ^ t
                if required and cut != required[0]:
                    continue
                rest = roots(left - {e}, avail ^ bit, required[1:], k - 1)
                if rest is not None:
                    return [(e, bit)] + rest
        return None

    def ordinary(left, i):
        if i == len(pairs):
            return roots(left, ALL, forbidden, h)
        for e, f in WAYS[pairs[i]]:
            if e in left and f in left:
                rest = ordinary(left - {e, f}, i + 1)
                if rest is not None:
                    return [(e, f)] + rest
        return None

    return ordinary(set(EDGES), 0)


def ceilings():
    table = {}
    for d in range(8):
        hs = [h for h in range(7) if h + d >= 6 and h + 2*d <= 15]
        best = {h: -1 for h in hs}
        witness = {}
        for pairs in combinations_with_replacement(EDGES, d):
            if any(p == q for p, q in zip(pairs, pairs[3:])):
                continue  # only three perfect matchings per four-set
            values = [sum(CROSS[p][i] for p in pairs) for i in range(10)]
            ordered = sorted(values)
            for h in hs:
                # At most h cuts can be excluded. To achieve threshold t,
                # the root doubles must cover every cut of value below t.
                for t in range(ordered[h], best[h], -1):
                    required = [a for a, j in zip(SPLITS, values) if j < t]
                    solution = realize(pairs, required, h)
                    if solution is not None:
                        best[h] = t
                        witness[h] = solution
                        break
        for h in hs:
            # Independently score each witness from the edges on seven points.
            groups = witness[h]
            assert len(groups) == d + h
            used = [e for group in groups for e in group]
            assert len(set(used)) == len(used)
            assert all(not e & f for e, f in groups)
            assert all(e in EDGES and f in EDGES for e, f in groups[:d])
            assert all(e in EDGES and f.bit_count() == 1 for e, f in groups[d:])
            masks = [e | f for e, f in groups]
            legal = [a for a in SPLITS if a not in masks and ALL ^ a not in masks]
            j = min(sum((a & u).bit_count() == ((ALL ^ a) & u).bit_count() == 2
                        for u in masks) for a in legal)
            assert j == best[h]
            table[h, d] = 36 + h + 3*j
        print("d =", d, [table.get((h, d)) for h in range(7)])
    return table


# Upper triangular entries, row by row. Classes A0, A1, A2, A3, B0, B1, B2.
PRICES = {
    48: (915390, 940800, [
        0, 0, 0, 0, -88515, 0, -37290,
        0, 0, 120540, 0, 0, -37290,
        -344960, -59640, 302995, 0, 11430,
        761880, 0, -273105, 11430,
        -366296, 0, -37290,
        61026, -64674,
        114756]),
    49: (9870, 84910, [
        0, 0, 0, 0, 0, 0, -235,
        0, 0, 875, 0, 0, -235,
        -3290, -1666, 3290, 0, -1551,
        5922, 0, -2541, -235,
        -3948, 0, -235,
        658, -893,
        846])
}


def census(lengths):
    # Bit zero is the root in this separate sixteen-point calculation.
    red, blue = [], []
    s = 0
    for length in lengths:
        for v in range(0, length, 2):
            red.append((1 << (s+v)) | (1 << (s+v+1)))
            blue.append((1 << (s+v+1)) | (1 << (s+(v+2) % length)))
        s += length
    assert s == 16

    def label(matching, mask):
        return sum(4 if e & 1 else 1 for e in matching if e & mask == e)

    counts = Counter()
    for vertices in combinations(range(1, 16), 6):
        mask = 1 + sum(1 << v for v in vertices)
        counts[tuple(sorted((label(red, mask), label(blue, mask))))] += 1
    assert sum(counts.values()) == 5005
    return counts


def verify(table):
    profiles = {(15, 0, 0, 0, 0, 0, 0)}
    for _ in range(6):
        profiles = {y for x in profiles for y, _ in moves(x)}
    assert len(profiles) == 304
    counts = [census((k, *rest)) for k in range(4, 17, 2) for rest in cycles(16-k)]
    assert len(counts) == 11
    for limit, (scale, expected, weights) in PRICES.items():
        price = dict(zip(combinations_with_replacement(range(7), 2), weights, strict=True))
        for x in profiles:
            good = x[3] == x[6] == 0 and table[x[5], x[2]] <= limit
            labels = [i for i, size in enumerate(x) for _ in range(size)]
            assert sum(price[p] for p in combinations(labels, 2)) <= scale * good
        lower = min(sum(n * price[p] for p, n in c.items()) for c in counts)
        assert lower == expected
        total = (105 * lower + scale - 1) // scale
        print("Limit", limit, "minimum pair sum", lower, "guaranteed starts", total)
        assert total == {48: 108, 49: 904}[limit]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    verify(ceilings())
