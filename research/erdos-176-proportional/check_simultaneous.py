"""Exact boundary checks for the simultaneous progression bound.

Exercise the unsnapped first grid and selection of nested subwords.
These checks do not certify the probabilistic existence argument.
"""

from collections import Counter
from itertools import product


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def first_grid():
    q, dim, bins, k = 256, 3, 64, 13
    period = q**dim
    cuts = [0, period, *(q**j // 2 for j in range(1, dim+1))]
    starts = {a + t for a, t in product(cuts, range(-2, 3))}
    starts |= {-u for u in starts}
    steps = {j*q**e + t for j, e, t in product((1, 3), range(dim), (-1, 0, 1))}
    steps |= {period//(2*(k-1)) - t for t in (1, 2)}
    paths = repeats = 0
    for a, d in product(starts, steps):
        if not (1 <= d and 2*(k-1)*d < period):
            continue
        keys = []
        for n in range(a, a+k*d, d):
            y = tuple((n*q**i + period//2) % period - period//2 for i in range(dim))
            box = tuple((x + period//2)*bins // period for x in y)
            keys.append((box, q*q*sum(x*x for x in y) // period**2))
        multiplicity = max(Counter(keys).values())
        # No rounding gives a band of width one. On each half-line the
        # visits are spaced by at least 1/3 in the scaled coordinates.
        require(multiplicity <= 8, (a, d, keys))
        repeats += multiplicity > 1
        paths += 1
    require(repeats > 0, repeats)
    return paths, repeats


def nested_blocks():
    paths = 0
    for k in range(2, 12):
        grid = 64
        for a, d in product(range(-grid, grid), range(1, grid//(2*k)+1)):
            data = [tuple(n//(grid << j) for j in range(4))
                    for n in range(a, a+2*k*d, d)]
            require(len(set(data[:k])) == 1 or len(set(data[k:])) == 1, (a, d))
            paths += 1
    return paths


if __name__ == "__main__":
    print("First grid (paths, paths with repeated keys):", first_grid())
    print("Nested-grid paths:", nested_blocks())
