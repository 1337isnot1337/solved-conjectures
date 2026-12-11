"""Independent small-field checks for ALGEBRAIC.md. Run with Python 3.11+."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial, prod


def tuples(size, r):
    for indices in combinations_with_replacement(range(size), r):
        weight = factorial(r) // prod(factorial(m) for m in Counter(indices).values())
        yield indices, weight


def counts(points, p, r):
    frequencies = Counter()
    diagonal = 0
    for indices, weight in tuples(len(points), r):
        sums = tuple(sum(t) % p for t in zip(*(points[i] for i in indices)))
        frequencies[sums] += weight
        diagonal += weight**2
    assert sum(frequencies.values()) == len(points) ** r
    return sum(m**2 for m in frequencies.values()), diagonal


def split_space_count(p, r, d):
    # In a hyperbolic 2m-space, count nonzero (u,v) with u.v=0
    # by separating u=0. Successive isotropic quotients remove two
    # dimensions. Divide out the ordered bases of the chosen span.
    n = r - 1
    total = 0
    for j in range(min(n, d) + 1):
        choices = 1
        for a in range(j):
            m = n - a
            nonzero = p**m - 1 + (p**m - 1) * p ** (m - 1)
            choices *= p**a * nonzero
        planes, rem = divmod(choices, prod(p**j - p**a for a in range(j)))
        assert rem == 0
        total += planes * prod(p**d - p**a for a in range(j))
    return total * p**d


def moments(p, r, d):
    indices = list(combinations_with_replacement(range(d), 2))
    points = [x + tuple(x[i] * x[j] % p for i, j in indices)
              for x in product(range(p), repeat=d)]
    value, diagonal = counts(points, p, r)
    assert value == split_space_count(p, r, d)
    print(f"p={p} r={r} d={d}: V={value}")
    return value, diagonal


def average():
    p, r, d = 5, 3, 1
    v, diagonal = moments(p, r, d)
    # With b=h=1, all functions occur equally by interpolation.
    # Subtracting an affine function preserves all energy counts
    # because x is retained. Normalize f(0)=f(1)=0.
    energies = []
    for a in range(p):
        for tail in product(range(p), repeat=p - 2):
            f = (0, 0, *tail)
            points = [(x, a * x**2 % p, f[x]) for x in range(p)]
            energies.append(counts(points, p, r)[0])
    scaled = p**2 * diagonal + p * (v - diagonal) + p ** (2*r - 1) - v
    assert sum(energies) * p**2 == len(energies) * scaled
    print(f"{len(energies)} normalized graphs, exact mean {scaled}/{p**2}")


if __name__ == "__main__":
    average()
    for case in [(5, 3, 2), (5, 3, 3), (5, 4, 2), (7, 3, 2), (7, 5, 1)]:
        moments(*case)
