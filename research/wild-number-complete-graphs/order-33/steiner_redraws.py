"""Check the two sufficient bounds and a ten-colour redraw of a Bose STS."""

from collections import Counter
from itertools import combinations
from math import comb

ROOT = 33
POINTS = set(range(34))
CHANGED = range(1, 11)


def midpoint(x, y):
    return 6 * (x + y) % 11


def bose():
    """The point x in layer i has index 11*i+x."""
    blocks = [(x, x + 11, x + 22) for x in range(11)]
    for i in range(3):
        for x, y in combinations(range(11), 2):
            z = midpoint(x, y)
            blocks.append((11 * i + x, 11 * i + y, 11 * ((i + 1) % 3) + z))
    assert len(blocks) == 176
    assert len({p for b in blocks for p in combinations(sorted(b), 2)}) == 528
    mates = [{ROOT: d, d: ROOT} for d in range(33)]
    for block in blocks:
        for d in block:
            x, y = set(block) - {d}
            mates[d][x], mates[d][y] = y, x
    return mates


def redraw(old):
    g = (2, None, 3, 4, 5, 6, 4, 8, 4, 5, 9)
    new = old.copy()
    for d in CHANGED:
        mate = {ROOT: d, d: ROOT}
        for x in range(22, 33):
            y = old[3 * d % 11][x]
            mate[x], mate[y] = y, x
        for r, p in enumerate(g):
            if p is not None:
                x = d * r % 11
                y = 11 + (d * midpoint(r, p)) % 11
                mate[x], mate[y] = y, x
        new[d] = mate
    return new


def stats(mates):
    labels = Counter()
    for d, mate in enumerate(mates):
        assert set(mate) == POINTS and mate[ROOT] == d
        for x in POINTS:
            assert mate[mate[x]] == x
            if x < mate[x] < ROOT:
                labels[tuple(sorted((d, x, mate[x])))] += 1
    for x in POINTS:
        assert {m[x] for m in mates} == POINTS - {x}
    squares = Counter()
    for a, b in combinations(mates, 2):
        hits = sum(a[b[x]] == b[a[x]] for x in POINTS)
        assert hits % 4 == 0
        squares[hits // 4] += 1
    return len(labels), Counter(labels.values()), squares


def substitute(r, allowance, expected):
    """Multiply the sufficient inequality by 10000, using the incidence bound."""
    t = 16 * r - r * (r - 1)
    if r == 9:
        base = 3696 - 6 * comb(33 - r, 2) - r * (34 - 2 * r)
        slope = 2
    else:
        assert r == 10
        base = comb(33 - r, 2) + 7 * comb(r, 2) + 88 * r + r * (r - 1)
        slope = 4
    assert -10000 + 450 + 165 * slope < 0
    cost = 10000 * (176 + 16 * r) - 450 * t + 165 * (base + allowance)
    assert cost == expected < 3655500 <= cost + 165
    print("Colours, square base, incidence allowance, scaled cost", r, base, allowance, cost)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the example check.")
    substitute(9, 1060, 3655340)
    substitute(10, 443, 3655365)
    old = bose()
    new = redraw(old)
    assert stats(old) == (176, {3: 176}, {1: 528})
    assert {d for d in range(33) if new[d] != old[d]} == set(CHANGED)
    assert all(new[d][x] != old[d][x] for d in CHANGED for x in POINTS - {ROOT, d})
    result = stats(new)
    assert result == (336, {1: 205, 2: 70, 3: 61}, {0: 205, 1: 323})
    print("Ten-colour redraw, label histogram and square histogram", result)


if __name__ == "__main__":
    main()
