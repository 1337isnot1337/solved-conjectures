"""Replay the distinct-mark tests on the existing one-factorizations (Python 3.10+)."""
from collections import Counter
from itertools import combinations

from anchor import EDGES, FULL, POINTS, cuts, examples


def mask(points):
    return sum(1 << i for i in points)


def subsets(points, n):
    return [mask(s) for s in combinations(points, n)]


# Precompute masks of triples of the nine positions. Bit i always indexes
# the i-th triple in lexicographic combination order, even after relabelling.
TRIPLES = subsets(range(9), 3)


def matching(test):
    return mask(i for i, t in enumerate(TRIPLES) if test(t))


STARS = [matching(lambda t: t & x) for x in subsets(range(9), 1)]
SEVENS = [matching(lambda t: t & x == t) for x in subsets(range(9), 7)]
EVEN = [matching(lambda t: not (t & x).bit_count() % 2) for x in subsets(range(9), 4)]
PAIRS = {e: matching(lambda t: t & e == e) for e in subsets(range(9), 2)}
FOURS = [[i for i, e in enumerate(PAIRS) if e & x == e] for x in subsets(range(9), 4)]
PARTS = [mask((i, j, k)) for i, j, k in combinations(range(84), 3)
         if TRIPLES[i] | TRIPLES[j] | TRIPLES[k] == 511]
assert len(PARTS) == 280 and all(len(row) == 6 for row in FOURS)


def statistics(marked):
    def largest(family):
        return max((marked & x).bit_count() for x in family)

    degrees = [(marked & x).bit_count() for x in PAIRS.values()]
    q = max(sum(degrees[i] for i in row) for row in FOURS)
    return marked.bit_count(), largest(STARS), q, largest(EVEN), largest(SEVENS)


def check(colours):
    cuts(colours)  # Check all fifteen full perfect matchings.
    factors = [[] for _ in POINTS]
    for (i, j), c in zip(EDGES, colours, strict=True):
        factors[c-1].append(mask((i, j)))
    closed = Counter(sum(edges) for f in factors for n in (2, 3)
                     for edges in combinations(f, n))
    for points in combinations(POINTS, 6):
        s = 1 | mask(points)
        inside = [[e for e in f if s & e == e] for f in factors]
        if any(len(es) > 2 for es in inside):
            continue
        doubles = [sum(es) for es in inside if len(es) == 2]
        h = sum(e & 1 for e in doubles)
        w = FULL ^ mask(points)
        outside = subsets([i for i in POINTS if w >> i & 1], 3)
        for i, j in combinations(points[1:], 2):
            a = mask((points[0], i, j))
            b = s ^ a ^ 1
            if closed[1 | a] or closed[1 | b]:
                continue
            crossings = sum(not e & 1 and (e & a).bit_count() == 2 for e in doubles)
            score = 36 + h + 3*crossings
            if not 43 <= score <= 45 and (a, b) != (14, 112):
                continue
            counts = [closed[1 | t] + closed[a | t] + closed[b | t] + closed[w ^ t]
                      for t in outside]
            assert sum(counts) == score
            marked = mask(k for k, n in enumerate(counts) if n)
            distinct, d, q, parity, seven = statistics(marked)
            successes = sum(not marked & p for p in PARTS)
            if (a, b) == (14, 112) and score == 40:
                assert (distinct, d, q, parity, seven, successes) == (38, 28, 31, 22, 22, 0)
                print("Trapped score 40", distinct, d, q, parity, seven)
                continue
            if not 43 <= score <= 45:
                continue
            first = d <= 27 and q <= (28 if distinct == 45 else 29)
            margin = min(45-distinct, 21-d, (34-q)//3, 30-parity, 34-seven)
            assert margin >= 0 and successes > margin
            yield score, first, margin + 1, successes


def trapped_splits(original):
    """Switch alternating cycles in Boruszewski's example and check actual cuts."""
    cases = {
        43: (4, 1, 41, 49, [(3, 11, 0), (5, 11, 0)]),
        44: (5, 1, 41, 44, [(2, 3, 1), (2, 7, 0), (2, 5, 0), (2, 11, 0), (7, 8, 1)]),
        45: (3, 2, 40, 46, [(2, 3, 1), (2, 7, 0), (7, 9, 0), (3, 7, 0), (2, 15, 1)]),
    }
    outside = subsets(range(7, 16), 3)
    w = mask(range(7, 16))
    for score, (h, j, distinct, regrouped, moves) in cases.items():
        colouring = dict(zip(EDGES, original, strict=True))
        for c, d, start in moves:
            cycle = {start}
            while True:
                reach = cycle.union(*(e for e, k in colouring.items()
                                      if k in (c, d) and cycle.intersection(e)))
                if reach == cycle:
                    break
                cycle = reach
            for e, k in colouring.items():
                if k in (c, d) and cycle.intersection(e):
                    assert cycle.issuperset(e)
                    colouring[e] = c + d - k
        rooted, ordinary = cuts(list(colouring.values()))
        inside = Counter()
        for (u, v), c in colouring.items():
            if v <= 6:
                inside[c] |= (1 << u) | (1 << v)
        assert max(e.bit_count() for e in inside.values()) == 4
        doubles = [e for e in inside.values() if e.bit_count() == 4]
        assert h == sum(e & 1 for e in doubles)
        assert j == sum(not e & 1 and (e & 14).bit_count() == 2 for e in doubles)
        assert score == 36 + h + 3*j and 126 not in ordinary
        for a, expected in [(14, 0), (22, regrouped)]:
            b = 126 ^ a
            assert a not in rooted and b not in rooted
            blocked = {t for t in outside if t in rooted or {a | t, b | t, w ^ t} & ordinary}
            if a == 14:
                assert len(blocked) == distinct
                assert all(t in blocked for t in outside if t & (1 << 15))
            else:
                assert not blocked.intersection((896, 13312, 51200))
            marked = mask(i for i, t in enumerate(outside) if t in blocked)
            assert sum(not marked & p for p in PARTS) == expected
        print("Trapped score", score, "distinct marks", distinct, "after regrouping", regrouped)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for certificate checks.")
    expected = {
        ("cyclic", 43): (2040, 2040, 7080, 84240, 36),
        ("cyclic", 44): (1140, 1140, 4020, 52080, 37),
        ("cyclic", 45): (960, 840, 3000, 34920, 27),
        ("Sharp40", 43): (1638, 1633, 6338, 84737, 29),
        ("Sharp40", 44): (1538, 1528, 5788, 76109, 25),
        ("Sharp40", 45): (1661, 1645, 6080, 77824, 27),
    }
    for name, colours in examples():
        if name not in ("cyclic", "Sharp40"):
            continue
        if name == "Sharp40":
            trapped_splits(colours)
        rows = list(check(colours))
        for s in (43, 44, 45):
            group = [row for row in rows if row[0] == s]
            _, first, guaranteed, actual = zip(*group)
            totals = len(group), sum(first), sum(guaranteed), sum(actual), min(actual)
            assert totals == expected.pop((name, s))
            print(name, s, *totals)
    assert not expected
