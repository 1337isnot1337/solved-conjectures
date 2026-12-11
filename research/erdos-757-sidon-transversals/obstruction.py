"""Verify the 52-point counterexample to the extra density condition."""

from collections import Counter
from itertools import combinations

from residual import components, degrees


def build():
    core = [0, 2, 16, 26]
    cap = [10, 0, 5, 4, -4, 37, 21, -29]
    ports = [1, 32, -26, 9, 50, 21]
    scales = [36, 120, 242, 339, 822, 1193]
    points = core.copy()
    triples = set()
    for (a, b), port, scale in zip(combinations(core, 2), ports, scales):
        block = [port + scale * (x - cap[0]) for x in cap]
        points.extend(block)
        triples.add(frozenset((a, b, port)))
        for edge in [(0, 1, 2), (1, 3, 4), (2, 5, 6), (3, 5, 7), (4, 6, 7)]:
            triples.add(frozenset(block[i] for i in edge))
    return sorted(points), triples


if __name__ == '__main__':
    assert __debug__, 'run without -O'
    points, triples = build()
    assert len(points) == len(set(points)) == 52
    for four in combinations(points, 4):
        assert len({b - a for a, b in combinations(four, 2)}) >= 5
    assert triples == {frozenset((a, b, c)) for a, b, c in combinations(points, 3)
                       if a + c == 2 * b}
    assert len(triples) == 36 and Counter(degrees(triples).values()) == {2: 48, 3: 4}
    assert len(list(components(triples))) == 1
    print('52 points, 270725 four-point tests, 36 triples, degrees 2^48 3^4')
