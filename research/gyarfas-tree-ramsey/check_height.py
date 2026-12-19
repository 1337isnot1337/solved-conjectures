"""Finite cross-checks for the bounded-depth theorem. No third-party packages."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import lcm


def scheduling():
    # k = 6, mean increase <= 1 per survivor, g = 12.
    # Five requests admitted, three still present, one more may enter.
    scale = lcm(*range(1, 13))
    prices = {a: scale // (12 - a) for a in range(12)}
    columns = [v for v in product(range(4), repeat=3) if sum(v) <= 3]
    cases = 0
    for a, b, c in combinations_with_replacement(range(12), 3):
        initial = prices[a] + prices[b] + prices[c]
        if initial > 5 * prices[0]:
            continue
        for left, right in product(columns, repeat=2):
            # The same choice determines BOTH increments. Remove c.
            options = [(prices[a] * x + prices[b] * y, x, y)
                       for x, y in zip(left, right)]
            total, x, y = min(options)
            assert 2 * total <= scale
            assert max(a + x, b + y) < 12
            assert prices[a + x] + prices[b + y] <= initial
            cases += 1
    return cases


def profiles():
    # Two levels, M = f = 3. Each prefix has two vertices. The six
    # bottom lists reuse the same vertices, in different orders.
    # Initially only 0..5 are colored. Vertices 6..11 are exceptions
    # in the bottom lists and later make up the three top prefixes.
    # Vertices 12..17 anchor the six bottom lists. 18 anchors the top.
    # All masses below are in units of 1/18.
    def record(c, x, y):
        return Counter({("color", c): 1, ("vertex", x): 1, ("vertex", y): 1})

    bottom = []
    top = Counter()
    petals = []
    for i in range(6):
        children = Counter()
        for c in range(3):
            x, y = (6 + (2 * c + i + j) % 6 for j in range(2))
            assert x != y
            children.update(record(c, x, y))
        assert max(children.values()) == 1
        bottom.append(Counter({t: 6 * w for t, w in children.items()}))
        top.update(children)
    for c in range(3):
        x, y = 12 + 2 * c, 13 + 2 * c
        prefix = {6 + 2 * c, 7 + 2 * c}
        petals.append(prefix | {x, y})
        for t in record(c, x, y):
            top[t] += 6
    assert sum(top.values()) == 18 * 6 and max(top.values()) <= 12

    measures = bottom + [top]
    colors = [0, 0, 1, 1, 2, 2] * 2 + [3, 3, 3, 0, 0, 0] + [None]

    def weight(mu, c, time):
        return mu["color", c] + sum(mu["vertex", v] for v in range(time)
                                    if colors[v] == c)

    def cost(mu, vertices, time):
        cs = {colors[v] for v in vertices if v < time}
        return sum(mu["vertex", v] for v in vertices) + sum(mu["color", c] for c in cs)

    for mu in measures:
        history = [[weight(mu, c, t) for c in range(4)] for t in range(12, 19)]
        assert all(sum(row) <= sum(mu.values()) for row in history)
        assert all(list(column) == sorted(column) for column in zip(*history))
        assert sum(cost(mu, p, 18) for p in petals) <= 3 * sum(mu.values())
    assert weight(top, 3, 12) == 0 < weight(top, 3, 18)
    for i, mu in enumerate(bottom):
        edge = petals[i // 2] | {18}
        for time in range(12, 19):
            assert cost(mu, edge, time) <= weight(mu, i // 2, 12) + 2 * 3 * 6

    # Subsets of the six former and six new exceptions and one
    # representative of each original prefix. Direct vertex intersection
    # is tested separately from the measure, which can overcount it.
    positions = [0, 2, 4] + list(range(6, 18))
    cases = 0
    for bits in range(1 << len(positions)):
        old = {v for j, v in enumerate(positions) if bits & (1 << j)}
        for time in (12, 18):
            damage = cost(top, old, time)
            sub = [cost(mu, old, time) for mu in bottom]
            for required, threshold in ((1, 5), (2, 8)):
                unusable = 0
                for c, petal in enumerate(petals):
                    good = sum(x <= threshold for x in sub[2 * c:2 * c + 2])
                    unusable += bool(petal & old) or good < required
                # beta = ((3 - required) / 2) * (threshold / 18)
                assert unusable * (3 - required) * threshold <= 6 * damage
                cases += 1
    return cases


def constants():
    cases = 0
    for h, b in product(range(1, 51), repeat=2):
        ell = h + 1
        f = 1 + 4 * b * ell
        for k in {max(h, b) + 1, 10000}:
            m = 128 * f * h * ell**2 * k
            assert 64 * ell * f * h <= m
            assert 2 * 8 * f * h * ell * k * 8 * ell == m
            assert h * (32 * f * h * ell + (2 * f - 1) * m) <= 8192 * b**2 * ell**6 * k
            for d in range(1, h):
                # Multiply beta and u_d + g by 16 * ell * (f - 1).
                beta = (f - b) * (8 * (d + 1) - 1)
                load = (f - 1) * (8 * d + 2)
                assert (beta - load) * 8 * ell >= 3 * beta
                cases += 1
    return cases


if __name__ == "__main__":
    print("Scheduling choices:", scheduling())
    print("Profile and collision checks:", profiles())
    print("Depth inequalities:", constants())
