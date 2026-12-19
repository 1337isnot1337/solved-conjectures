"""Check the exchange witnesses against deletion on small labelled downsets."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from marker_check import cross, downsets


def systems(n):
    return [a for a in downsets(n) if a and cross(a, a, 2)]


def compatible(a, b):
    return cross(a, b, 2) and cross(b, a, 2)


def witnesses(a, b, n):
    """For a source in a and target in b, keep only maximal targets in b."""
    pairs, points = set(), set()
    full = (1 << n) - 1
    maximal = [t for t in b if not any(t != u and t & u == t for u in b)]
    rank = max(s.bit_count() for s in a | b)
    for t in maximal:
        assert t.bit_count() >= rank - 1
        for s in a:
            if t.bit_count() != s.bit_count() + 2:
                continue
            extensions = [x for x in coordinates(n) if x & t and not x & s and s | x in a]
            if len(extensions) != 1:
                continue
            x, = extensions
            points.add(x)
            pairs.update(x | y for y in coordinates(n) if y & s & (full ^ t))
    return pairs, points


def coordinates(n):
    return [1 << i for i in range(n)]


def omit(a, mask):
    return {s for s in a if s & mask != mask}


def single(n):
    total = blocked = 0
    for a in systems(n):
        pairs, _ = witnesses(a, a, n)
        for x, y in combinations(coordinates(n), 2):
            b = omit(a, x | y)
            bad = not cross(b, b, 2)
            assert bad == (x | y in pairs)
            total += 1
            blocked += bad
    return total, blocked


def double(n):
    total = blocked = 0
    for a, b in product(systems(n), repeat=2):
        if not compatible(a, b):
            continue
        pairs, points = witnesses(a, b, n)
        opposite, _ = witnesses(b, a, n)
        for x in coordinates(n):
            bad = not compatible(omit(a, x), b)
            assert bad == (x in points)
            total += 1
            blocked += bad
        for x, y in combinations(coordinates(n), 2):
            bad = not compatible(omit(a, x | y), omit(b, x | y))
            assert bad == (x | y in pairs | opposite)
            total += 1
            blocked += bad
    return total, blocked


if __name__ == "__main__":
    print("Single family on five points, tests and failures", single(5))
    print("Ordered pairs on four points, tests and failures", double(4))
