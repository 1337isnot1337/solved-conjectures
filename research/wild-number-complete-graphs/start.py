"""Replay the rooted start bound via the minimum cost of an extension path."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path

REWARD = 100_000_000
ZERO = (0,) * 8


def pair_key(k, a, b):
    return (k, *sorted((a, b)))


def read_pairs(path):
    prices = {}
    for line in path.read_text().splitlines():
        k, a, b, price = line.split()
        key = pair_key(int(k), a, b)
        assert key not in prices
        prices[key] = int(price)
    return prices


def pair_sum(prices, x, m):
    k = sum(x[4:])
    if k < 2:
        return 0
    marked = []
    for j, n in enumerate(x):
        label = ("A" if j < 4 else "B") + str(j % 4)
        root = m[j] if j < 3 else 0
        ordinary = (*m[3:6], 0, *m[6:], 0)[j]
        assert root+ordinary <= n
        marked.extend([label] * (n-root-ordinary))
        marked.extend([label+"+"] * ordinary)
        marked.extend([label+"z"] * root)
    assert len(marked) == 15
    return sum(prices[pair_key(k, a, b)] for a, b in combinations(marked, 2))


def cycle_cost(prices, lengths):
    """Mean total price for two matchings with the specified alternating cycles."""
    first, second = [], []
    start = 0
    for n in lengths:
        for i in range(0, n, 2):
            first.append((1 << (start+i)) | (1 << (start+i+1)))
            second.append((1 << (start+i+1)) | (1 << (start+(i+2) % n)))
        start += n
    assert start == 16

    def label(edges, chosen, new):
        name = "A"
        count = 0
        mark = ""
        for edge in edges:
            if edge & chosen == edge:
                if edge & 1:
                    name = "B"
                else:
                    count += 1
            if edge & new and edge & chosen:
                mark = "z" if edge & 1 else "+"
        return name + str(count) + mark

    total = Fraction()
    for k in range(2, 6):
        partial = 0
        for old in combinations(range(1, 16), k):
            chosen = 1 + sum(1 << j for j in old)
            for v in range(1, 16):
                if chosen & (1 << v):
                    continue
                left = label(first, chosen, 1 << v)
                right = label(second, chosen, 1 << v)
                partial += prices[pair_key(k, left, right)]
        total += Fraction(partial, comb(15, k)*(15-k))
    return total


def cycles(n, minimum=4):
    if n == 0:
        yield ()
    for j in range(minimum, n+1, 2):
        for rest in cycles(n-j, j):
            yield (j, *rest)


def minimum_pair_cost(prices):
    cases = [(n, *v) for n in range(4, 17, 2) for v in cycles(16-n)]
    assert len(cases) == 11
    return min(cycle_cost(prices, case) for case in cases)


def read_prices(path):
    prices = {}
    for line in path.read_text().splitlines():
        direction, *numbers = line.split()
        row = tuple(map(int, numbers))
        assert direction in ("+", "-") and len(row) == 15
        key = (direction, row[:7])
        assert key not in prices
        prices[key] = row[7:]
    return prices


def moves(x):
    # Coordinates A0,...,A3, B0,...,B2. The B colours meet the root inside.
    k = sum(x[4:])
    for j in range(3):
        if not x[j]:
            continue
        y = list(x)
        y[j] -= 1
        y[4+j] += 1
        # Select colours from the old classes after removing the root-edge colour.
        slots = (0, 1, 2, 4, 5)
        bounds = [x[i] - (i == j) if k > 2*(i % 4) + (i >= 4) else 0 for i in slots]
        for counts in product(*(range(min(k, b)+1) for b in bounds)):
            if sum(counts) != k:
                continue
            z = y.copy()
            for i, t in zip(slots, counts, strict=True):
                z[i] -= t
                z[i+1] += t
            yield tuple(z), tuple(int(j == i) for i in range(3)) + counts


def gain(prices, x, z, m):
    k = sum(x[4:])
    a, b, c, _, d, e, _ = x
    up = (a, b, c, k*a, (k-2)*b, (k-4)*c, (k-1)*d, (k-3)*e)
    _, u, v, w, r, s, t = z
    down = (r, s, t, 2*u, 4*v, 6*w, 2*s, 4*t)
    plus, minus = prices.get(("+", x), ZERO), prices.get(("-", z), ZERO)
    return sum(p*(f-(15-k)*n)+q*(g-(k+1)*n)
               for p, q, f, g, n in zip(plus, minus, up, down, m, strict=True))


def suitable(x):
    return x[3] == x[6] == 0 and x[5] <= 4


def verify(prices, pairs):
    layer = {(15, 0, 0, 0, 0, 0, 0): 0}
    sizes, transitions = [len(layer)], []
    for k in range(6):
        following = {}
        total = 0
        for x, value in layer.items():
            for z, m in moves(x):
                assert min(z) >= 0 and sum(z) == 15 and sum(z[4:]) == k+1
                assert sum((i % 4)*n for i, n in enumerate(z)) == comb(k+1, 2)
                score = value+gain(prices, x, z, m)-pair_sum(pairs, x, m)
                if z not in following or score < following[z]:
                    following[z] = score
                total += 1
        layer = following
        sizes.append(len(layer))
        transitions.append(total)
    bound = min(v+REWARD*int(suitable(x)) for x, v in layer.items())
    print("Layer sizes", sizes)
    print("Transitions", transitions)
    print("Minimum path score including reward", bound)
    low = minimum_pair_cost(pairs)
    print("Minimum per colour pair", low)
    bound += 105*low
    print("Expected reward lower bound", bound)
    print("Guaranteed starts", -(-comb(15, 6)*bound//REWARD))
    assert comb(15, 6)*bound > 29*REWARD


if __name__ == "__main__":
    folder = Path(__file__).parent
    verify(read_prices(folder / "start-prices.txt"), read_pairs(folder / "start-pairs.txt"))
