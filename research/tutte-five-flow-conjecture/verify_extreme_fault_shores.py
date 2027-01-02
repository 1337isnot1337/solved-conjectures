"""Compare one-unit cut predictions with exact physical socket assignments."""

from collections import Counter, defaultdict
from itertools import permutations, product

from verify_fault_rectangles import enumerate_sectors


def split_sets(n, edges, b, d, shore):
    """Orient by the stored edge order. This applies to high sockets only."""
    splits = {}
    for i, (u, v) in enumerate(edges):
        left, right = 1 << u, 1 << v
        if not (shore & left and shore & right):
            continue
        mu = max(value for s, value in enumerate(d)
                 if s & shore == s and s & left and not s & right)
        mv = max(value for s, value in enumerate(d)
                 if s & shore == s and s & right and not s & left)
        splits[i] = set(range(max(2, 4+mu), min(4, 2-mv)+1))
        assert splits[i]
    labels = {i for i, values in splits.items() if 3 in values}
    covered = {v for i in labels for v in edges[i]}
    negative = {v for v in range(n) if shore >> v & 1 and not b >> v & 1}
    assert negative <= covered
    paired = {i for i in splits if set(edges[i]) <= negative}
    assert len({v for i in paired for v in edges[i]}) == 2*len(paired)
    for i in paired:
        assert {j for j in labels if set(edges[i]) & set(edges[j])} == {i}
    assert len(labels) >= len(negative)-len(paired)
    assert shore.bit_count()+3*(len(splits)-shore.bit_count()+1) == 5*len(negative)+4
    degrees = sorted(sum(v in edges[i] for i in splits) for v in range(n) if shore >> v & 1)
    assert bool(labels) != (not negative and degrees == [1, 1, 1, 3])
    return splits


def audit(name, n, edges):
    full = (1 << n)-1
    masks = [(1 << u) | (1 << v) for u, v in edges]
    widths = [sum((s & edge).bit_count() == 1 for edge in masks) for s in range(full+1)]
    expected = {}
    counts = Counter()
    for b in range(full+1):
        if 2*b.bit_count() != n:
            continue
        d = [(5*(2*(s&b).bit_count()-s.bit_count()) - 3*widths[s])//2 for s in range(full+1)]
        if max(d) != 1:
            continue
        left = right = full
        for s, value in enumerate(d):
            if value == 1:
                left &= s
                right &= full ^ s
        high = split_sets(n, edges, b, d, left)
        reverse = [d[full ^ s] for s in range(full+1)]
        low = split_sets(n, edges, full ^ b, reverse, right)
        expected[b] = {(i, j, x, 5-y) for i, xs in high.items() for j, ys in low.items()
                       for x, y in product(xs, ys)}
        missing = sum(not any(3 in xs for xs in sides.values()) for sides in (high, low))
        counts['sectors'] += 1
        counts['splits'] += len(expected[b])
        counts['one claw'] += missing == 1
        counts['two claws'] += missing == 2

    actual = defaultdict(set)
    for i, j in permutations(range(len(edges)), 2):
        if masks[i] & masks[j]:
            continue
        for x, y in product((2, 3, 4), (1, 2, 3)):
            for b, _ in enumerate_sectors(n, edges, i, j, (x, 6-x), (y, 4-y)):
                if b in expected:
                    actual[b].add((i, j, x, y))
    assert actual == expected, name
    print(name, dict(counts))
    return counts


if __name__ == '__main__':
    cube = [(v, v ^ bit) for v in range(8) for bit in (1, 2, 4) if v < v ^ bit]
    assert audit('cube', 8, cube)['two claws'] == 8
    prism = [(v, 5*(v//5)+(v%5+1)%5) for v in range(10)] + [(v, v+5) for v in range(5)]
    audit('pentagonal prism', 10, prism)
    hexagon = [(v, 6*(v//6)+(v%6+1)%6) for v in range(12)] + [(v, v+6) for v in range(6)]
    audit('hexagonal prism', 12, hexagon)
    tetrahedra = [(u, v) for shift in (0, 5) for u in range(shift, shift+4)
                  for v in range(u+1, shift+4) if (u, v) != (shift, shift+1)]
    tetrahedra.extend([(0,4),(1,4),(5,9),(6,9),(4,9)])
    audit('two subdivided tetrahedra', 10, tetrahedra)
