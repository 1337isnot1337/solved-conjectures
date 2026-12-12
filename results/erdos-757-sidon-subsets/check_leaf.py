"""The spoke and four-color reductions in PROOF.md. Standard library only."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import or_


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def degree(edges):
    return Counter(v for e in edges for v in bits(e))


def allowed(edges):
    # Test subcubic degree, linearity and exclusion of F.
    counts = degree(edges)
    if max(counts.values()) > 3:
        return False
    if any((a & b).bit_count() >= 2 for a, b in combinations(edges, 2)):
        return False
    for x, d in counts.items():
        if d == 3:
            pairs = [e ^ x for e in edges if e & x]
            for pick in product(*(bits(e) for e in pairs)):
                if sum(pick) in edges and sum(pairs)-sum(pick) in edges:
                    return False
    return True


def minimum_covers(edges):
    vertices = list(bits(reduce(or_, edges)))
    for k in range(1, len(vertices)+1):
        covers = [s for s in map(sum, combinations(vertices, k)) if all(e & s for e in edges)]
        if covers:
            return k, covers
    raise AssertionError("No cover")


def eligible_remainder(edges):
    k, covers = minimum_covers(edges)
    if k != 4:
        return False
    d = degree(edges)
    unavailable = [v for v in d if d[v] < 3 and not any(t & v for t in covers)]
    return (len(unavailable) >= 4 or
            len(unavailable) == 3 and min(d[v] for v in unavailable) == 1)


def small_extensions():
    # The two representatives in check_local.py.
    for extra in ("367 468 479 589", "367 468 569 789"):
        base = tuple(sum(1 << int(x) for x in e)
                     for e in ("012 134 235 " + extra).split())
        d = degree(base)
        pairs = [i+j for i, j in combinations(d, 2)
                 if max(d[i], d[j]) < 3 and not any(e & (i+j) == i+j for e in base)]
        totals = []
        for r in (2, 3):
            count = 0
            for choice in combinations(pairs, r):
                if reduce(or_, choice).bit_count() != 2*r:
                    continue
                new = base + tuple(pair + (1 << 10) for pair in choice)
                if not allowed(new):
                    continue
                count += 1
                if r == 2:
                    assert not eligible_remainder(new)
                elif min(degree(new).values()) >= 2:
                    assert minimum_covers(new)[0] != 5
            totals.append(count)
        print("Extensions of", extra, "by two or three spokes", *totals)


COLORS = range(4)
TRIPLES = list(combinations(COLORS, 3))


def supports():
    # Vertices sorted by the set of colors incident with them.
    masks = sorted(range(1, 15), key=lambda m: (-m.bit_count(), m))

    def extend(need, chosen, start):
        if not any(need):
            if sum(t.bit_count() == 3 for t in chosen) <= 4:
                yield chosen
            return
        for index in range(start, len(masks)):
            t = masks[index]
            rest = [n - ((t >> k) & 1) for k, n in enumerate(need)]
            if min(rest) >= 0:
                yield from extend(rest, chosen + (t,), index)

    for support in extend([4]*4, (), 0):
        sets = [tuple(i+4 for i, t in enumerate(support) if t & (1 << c)) for c in COLORS]
        if all(set(a).intersection(b) for a, b in combinations(sets, 2)):
            yield sets


def matchings(a, b, c, d):
    return ((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))


def options(tri, match, pairs, counts):
    # If there is a four-cycle no extra triple is needed.
    for x in tri:
        y, z = (i for i in tri if i != x)
        p, q = match[x]
        if any(sorted(a+b) == sorted(p+q) for a in match[y] for b in match[z]):
            return [0]
    # Otherwise try the center of an old three-spoke star, or mark this
    # triple for the sparsity test. Pairs are ordered with smaller end first.
    choices = [None]
    for center, d in counts.items():
        if d != 3:
            continue
        ends = tuple(sorted(sum(e)-center for i in tri for e in match[i] if center in e))
        if len(ends) != 3 or any(t in pairs for t in combinations(ends, 2)):
            continue
        if all(counts[x] < 3 for x in ends):
            choices.append(sum(1 << j for j in ends))
    return choices


def four_points():
    tight = boundary = 0
    for sets in supports():
        for match in product(*(matchings(*s) for s in sets)):
            pairs = {e for m in match for e in m}
            if len(pairs) != 8:
                continue
            counts = Counter(x for e in pairs for x in e)
            choices = [options(t, match, pairs, counts) for t in TRIPLES]
            for caps in product(*choices):
                if caps.count(None) > 1:
                    continue
                spokes = [(1 << k)+(1 << a)+(1 << b) for k in COLORS for a, b in match[k]]
                edges = spokes + list({t for t in caps if t})
                if not allowed(edges):
                    continue
                n = len(counts)+4
                if n <= len(edges)+2:
                    assert n == 10 and len(edges) == 8
                    tight += 1
                    continue
                assert caps.count(None) == 1
                required = sum(1 << k for k in TRIPLES[caps.index(None)])
                # The first four bits record exactly the three required colors.
                for s in range(required, 1 << n, 16):
                    if any(not any(e & x and not e & ~s for e in spokes)
                           for x in bits(required)):
                        continue
                    assert sum((e & s).bit_count() for e in edges if e & ~s) >= 4
                boundary += 1
    assert (tight, boundary) == (30, 96)
    print("Four-point patterns forcing a tight set or excess boundary", tight, boundary)


if __name__ == "__main__":
    small_extensions()
    four_points()
