"""Cross-check the pinned window law and geometry of reflected attachments."""
from collections import Counter
from itertools import product
from math import prod


def neighbors(x, y):
    return {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)}


def closed(s):
    return s.union(*(neighbors(*v) for v in s))


def independent(rest):
    if not rest:
        yield set()
        return
    v = min(rest)
    yield from independent(rest - {v})
    for subset in independent(rest - {v} - neighbors(*v)):
        yield subset | {v}


def weight(s, a, b):
    return prod(a if (x + y) % 2 == 0 else b for x, y in s)


def box(d):
    return set(product(range(d), repeat=2))


def frame(d):
    return {v for v in box(d) if 0 in v or d - 1 in v}


def attached(rim, s):
    part = rim.copy()
    while extra := (closed(part) & s) - part:
        part |= extra
    return frozenset(part)


def pinned(d, a, b):
    square, rim = box(d), frame(d)
    choices = [list(independent(square - closed({v for v in rim if sum(v) % 2 == j}) - rim))
               for j in range(2)]
    counts = Counter()
    for first, second in product(*choices):
        shape = attached(rim, first ^ second)
        counts[shape] += weight(first, a, b) * weight(second, a, b)
    for shape, count in counts.items():
        z = sum(weight(s, a, b) for s in independent(square - closed(shape)))
        assert count == weight(shape - rim, a, b) * z**2
    if d == 3:
        assert counts[frozenset(square)] == a and sum(counts.values()) == 1 + a
    print(f"Side {d}, activities {a},{b}: {len(choices[0]) * len(choices[1])}"
          f" pairs and {len(counts)} pinned shapes")


def geometry(r):
    width = 20 * r + 6
    strip = set(product(range(width), range(5)))
    rim = {(x, y) for x, y in strip if x in (0, width - 1) or y in (0, 4)}
    gaps, holes = set(), set()
    x = 2
    for length in [3] * (3 * r) + [2] + [1] * (4 * r):
        holes.update((i, 2) for i in range(x, x + length))
        x += length
        if x < width - 2:
            gaps.add((x, 2))
        x += 1
    assert len(gaps) == 7 * r

    def reflect(s):
        return {(width - 1 - x, y) for x, y in s}

    left = set()
    start = 0
    for side in [3, 4, 5, 9]:
        end = start - 9
        left.update((x, 0) for x in range(end + 1, start))
        start = end - side + 1
        left.update((start + x, y) for x, y in frame(side))
    core = rim | left | reflect(left)
    assert attached({(0, 0)}, core) == core
    target = closed(core) | gaps
    assert closed(core) == reflect(closed(core))
    assert not holes & target
    possible = {v for v in target if closed({v}) <= target}
    forced = {v for w in target if len(closed({w}) & possible) == 1
              for v in closed({w}) & possible}
    assert all((x, y) in forced for x in range(width) for y in (0, 4))
    assert not any((x, 2) in possible for x in range(1, width - 1))
    for gap in gaps:
        choices = closed({gap}) & possible
        assert len(choices) == 2
        for v in choices:
            assert len(neighbors(*v) & possible) == 1
            assert closed({v}) - closed(forced) == {gap}
    print(f"Width {width}: forced rows, {len(gaps)} independent leaf pairs, reflected core")


if __name__ == "__main__":
    for size in (3, 4, 5):
        pinned(size, 3, 3)
        pinned(size, 4, 2)
    for copies in (1, 2, 4):
        geometry(copies)
