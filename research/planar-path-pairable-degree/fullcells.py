"""Exact cycle-pricing check for integral planar path-pairability."""

from itertools import permutations, product
from pathlib import Path
from runpy import run_path


half = run_path(str(Path(__file__).with_name("exact-half.py")))
PAIRS, TYPES = half["PAIRS"], half["TYPES"]
SYMMETRIES = [a + b for a in permutations((0, 1)) for b in permutations((2, 3, 4))]
ORDERS = [tuple(PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS)
          for p in SYMMETRIES]
LETTERS = range(9)
SQUARE = tuple(map(int, "2011211112"))
BIPARTITE = tuple(map(int, "2111111222"))

# A ray in PAIRS order followed by twelve times its prices in TYPES order.
DATA = """
0001001011 0 0 12 0 0 12 0 12 12
0011011110 8 4 4 8 4 4 4 4 16
0111111000 4 4 4 4 4 4 8 8 8
0112112211 12 12 8 12 12 8 16 20 20
1000111000 0 0 0 12 12 12 0 0 0
1001110011 8 8 4 4 4 16 8 4 4
1012121121 16 12 8 12 16 20 12 8 20
1111112211 12 12 12 16 16 12 12 16 16
1112121111 12 16 12 12 12 16 12 12 16
1112221011 12 12 16 8 8 20 16 12 12
1112221211 16 16 8 20 20 16 20 16 16
1122213312 16 20 20 12 32 16 16 24 28
1123232121 20 12 16 20 16 28 16 20 28
2011211112 24 12 12 12 12 12 12 12 12
2111111222 12 12 12 12 12 12 24 24 24
2112112211 16 16 20 16 16 20 8 16 16
2113131222 20 28 18 20 18 28 18 18 24
2123321121 28 20 16 16 20 28 20 12 20
"""


def permute(z, order):
    return tuple(z[i] for i in order)


def distance(z, x, y):
    return 0 if x == y else z[PAIRS.index(tuple(sorted((x, y))))]


def alternatives(z, i, j):
    a, b = TYPES[i]
    c, d = TYPES[j]
    return (distance(z, a, c) + distance(z, b, d),
            distance(z, a, d) + distance(z, b, c))


def certificates(rays):
    zero = {tuple(int((i == v) != (j == v)) for i, j in PAIRS) for v in range(5)}
    zero.add(BIPARTITE)
    prices = {}
    special = set()
    for line in DATA.strip().splitlines():
        key, *values = line.split()
        rep = tuple(map(int, key))
        price = tuple(map(int, values))
        assert len(price) == 9 and rep in rays
        for order in ORDERS:
            z = permute(rep, order)
            p = tuple(price[i - 1] for i in order[1:])
            prices.setdefault(z, p)
            assert max(z) <= 3 and min(p) >= 0 and max(p) <= 36
            slack = [12 * d - v for d, v in zip(z[1:], p)]
            if z in zero:
                assert not any(slack)
            else:
                assert sum(slack) >= 0
                # If total slack vanishes, extra triangle cells supply slack.
                assert sum(slack) >= 8 or sum(slack[6:]) >= 8
            if rep in (SQUARE, BIPARTITE):
                special.add(z)
            for i, j in product(LETTERS, repeat=2):
                a, b = alternatives(z, i, j)
                residual = p[i] + p[j] - 12 * min(a, b)
                assert residual >= 0
                if rep not in (SQUARE, BIPARTITE) or i == j:
                    assert residual >= 4 * abs(a - b)
    assert set(prices) == rays and len(special) == 7
    return prices, special


def chambers(rays):
    # Keep the cones with an interior point strict on all twelve comparisons.
    cones = {frozenset(rays)}
    for h in half["SWITCHES"]:
        v = {z: half["dot"](z, h) for z in rays}
        parts = set()
        for cone in cones:
            for side in (-1, 1):
                group = frozenset(z for z in cone if side * v[z] >= 0)
                if group:
                    parts.add(group)
        cones = {a for a in parts if not any(a < b for b in parts)}
    assert len(cones) == 426
    return cones


def check_chamber(cone, prices):
    def entry(i, j, k, start, middle, end):
        return tuple(12 * (distance(z, TYPES[i][1 - start], TYPES[j][middle])
                           + distance(z, TYPES[j][1 - middle], TYPES[k][end]))
                     for z in cone)

    flip, slack, low = {}, {}, {}
    for i, j in product(LETTERS, repeat=2):
        choices = [alternatives(z, i, j) for z in cone]
        flip[i, j] = any(a < b for a, b in choices)
        assert not flip[i, j] or all(a <= b for a, b in choices)
        low[i, j] = tuple(12 * min(a, b) for a, b in choices)
        slack[i, j] = tuple(prices[z][i] + prices[z][j] - v
                            for z, v in zip(cone, low[i, j]))

    # Costs of using opposite parity across two steps, less their two minima.
    extra = {}
    for i, j, k in product(LETTERS, repeat=3):
        parity = flip[i, j] ^ flip[j, k] ^ 1
        options = set()
        for u, v in product((0, 1), repeat=2):
            a = entry(i, j, k, 0, u, parity)
            b = entry(i, j, k, 1, v, 1 - parity)
            options.add(tuple(x + y - l - r for x, y, l, r in
                              zip(a, b, low[i, j], low[j, k])))
        extra[i, j, k] = tuple(options)

    calls = 0

    def extend(word, arcs, total, parity, options):
        nonlocal calls
        calls += 1
        first, second = word[:2]
        i, j = word[-2:]
        for k in range(first, 9):
            arc = (j, k)
            if j != k and arc < (first, second):
                continue
            finish = arc == (first, second)
            if finish:
                if not parity or len(arcs) < 3:
                    continue
            elif arc in arcs and (j != k or i != j or arc in arcs[:-1]):
                continue
            budget = total if finish else tuple(x + y for x, y in zip(total, slack[arc]))
            choices = options + extra[i, j, k]
            if any(all(a <= b for a, b in zip(cost, budget)) for cost in choices):
                continue
            assert not finish, word
            extend(word + (k,), arcs + (arc,), budget, parity ^ flip[arc], choices)

    for i, j in product(LETTERS, repeat=2):
        if i < j:
            arc = (i, j)
            extend(arc, (arc,), slack[arc], flip[arc], ())
    return calls


def main():
    assert __debug__
    rays = half["metric_rays"]()
    prices, special = certificates(rays)
    cones = chambers(rays)
    representatives = {min(tuple(sorted(permute(z, order) for z in cone))
                           for order in ORDERS) for cone in cones}
    hard = [c for c in sorted(representatives) if special.intersection(c)]
    print(len(rays), "rays,", len(cones), "cones,", len(representatives),
          "representatives,", len(hard), "two-step checks", flush=True)
    calls = sum(check_chamber(c, prices) for c in hard)
    print(calls, "prefixes extended")


if __name__ == "__main__":
    main()
