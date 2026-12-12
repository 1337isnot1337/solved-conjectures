"""Replay the rooted start bound via the minimum cost of an extension path."""

from itertools import product
from math import comb
from pathlib import Path

REWARD = 100_000_000
ZERO = (0,) * 8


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


def verify(prices):
    layer = {(15, 0, 0, 0, 0, 0, 0): 0}
    sizes, transitions = [len(layer)], []
    for k in range(6):
        following = {}
        total = 0
        for x, value in layer.items():
            for z, m in moves(x):
                assert min(z) >= 0 and sum(z) == 15 and sum(z[4:]) == k+1
                assert sum((i % 4)*n for i, n in enumerate(z)) == comb(k+1, 2)
                score = value+gain(prices, x, z, m)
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
    print("Guaranteed starts", -(-comb(15, 6)*bound//REWARD))
    assert comb(15, 6)*bound > 5*REWARD


if __name__ == "__main__":
    verify(read_prices(Path(__file__).with_name("start-prices.txt")))

