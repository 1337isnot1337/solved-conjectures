"""Independent small-field checks for ALGEBRAIC.md. Run with Python 3.11+."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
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
    # With b=h=1, subtracting the affine part of a cubic
    # preserves all energy counts because x is retained.
    energies = []
    for a in range(p):
        for u, w in product(range(p), repeat=2):
            points = [(x, a * x**2 % p, (u*x**2 + w*x**3) % p)
                      for x in range(p)]
            energies.append(counts(points, p, r)[0])
    scaled = p**2 * diagonal + p * (v - diagonal) + p ** (2*r - 1) - v
    assert sum(energies) * p**2 == len(energies) * scaled
    print(f"{len(energies)} normalized cubic graphs, exact mean {scaled}/{p**2}")


def frames():
    # Every signed affine frame of the plane over F_5.
    p = 5
    monomials = [(i, j) for i in range(4) for j in range(4-i)]
    seen = set()
    seconds = set()
    for points in combinations(product(range(p), repeat=2), 3):
        (a, b), (c, d), (e, f) = points
        if ((c-a)*(f-b) - (d-b)*(e-a)) % p == 0:
            continue
        for signs in product((-1, 1), repeat=3):
            moments = tuple(sum(w*x**i*y**j for (x, y), w in zip(points, signs)) % p
                            for i, j in monomials)
            assert moments not in seen
            seen.add(moments)
            seconds.add(tuple(t for t, (i, j) in zip(moments, monomials) if i+j <= 2))
    assert len(seen) == 25 * 24 * 20 * 8 // 6
    assert len(seconds) < len(seen)
    print(f"{len(seen)} signed frames, {len(seconds)} second-moment signatures")


if __name__ == "__main__":
    frames()
    average()
    for case in [(5, 3, 2), (5, 3, 3), (5, 4, 2), (7, 3, 2), (7, 5, 1)]:
        moments(*case)
