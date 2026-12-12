"""Exact finite checks for the simultaneous residue and two-scale arguments."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod


def primes_from(n, count):
    primes = []
    while len(primes) < count:
        if all(n % j for j in range(2, isqrt(n) + 1)):
            primes.append(n)
        n += 1
    return primes


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for j, a in enumerate(v):
            if not a:
                continue
            if j not in pivots:
                pivots[j] = [z / a for z in v]
                break
            for i in range(j, len(v)):
                v[i] -= a * pivots[j][i]
    return len(pivots)


def curve():
    # Nine points on the twisted cubic with unequal numbers of prime labels.
    t = [a for a in range(-4, 5) for _ in range(1 + a % 3)]
    primes = primes_from(257, len(t))
    modulus = prod(primes)
    basis = [(modulus // p) * pow(modulus // p, -1, p) for p in primes]
    n = [sum(b * a**j for a, b in zip(t, basis)) % modulus for j in range(1, 4)]
    groups = {}
    for p, a in zip(primes, t):
        v = tuple((z + p // 2) % p - p // 2 for z in n)
        assert v == (a, a**2, a**3)
        groups[v] = groups.get(v, 1) * p
    assert len(groups) == 9
    for degree in range(1, 5):
        exponents = [e for e in product(range(degree + 1), repeat=3) if sum(e) <= degree]

        def evaluate(v):
            return [prod(z**j for z, j in zip(v, e)) for e in exponents]

        rows = [evaluate(v) for v in groups]
        common = evaluate(n)
        quotients = []
        for v, row in zip(groups, rows):
            differences = [a - b for a, b in zip(common, row)]
            assert all(z % groups[v] == 0 for z in differences)
            quotients.append([z // groups[v] for z in differences])
        h = rank(rows)
        assert h == min(3 * degree + 1, 9)
        assert abs(h - rank(quotients)) <= 1


def separator():
    # (x+y-5) x^2 (x-1) and (x+y-5) y (y-1) have four isolated
    # zeros, including two double points, and a common line.
    def bezout(x, y, a, b):
        f = a**2 * (a - 1)
        g = y * (y - 1)
        ax = x**2 * (x - 1) + (a + y - 5) * (x**2 + x*a + a**2 - x - a)
        by = g + (a + b - 5) * (y + b - 1)
        return ax * by - f * g

    isolated = list(product(range(2), repeat=2))
    line = [(x, 5 - x) for x in range(-3, 9)]
    for a, b in isolated:
        for x, y in isolated + line:
            if a:
                value = bezout(x, y, a, b)
            else:
                # Extract the linear coefficient in a exactly (degree at most 3).
                value = sum(c * bezout(x, y, i, b) for i, c in
                            [(-2, 1), (-1, -8), (1, 8), (2, -1)])
            assert (value != 0) == ((a, b) == (x, y))


def mixture():
    for length in (3, 5, 9, 17):
        scales = [length, 4 * length]
        primes = primes_from(257, 32 * length)
        theta = [1 / sum(Q(p // s, p) for p in primes) for s in scales]
        assert sum(theta) <= Q(1, 2)
        mean = variance = Q(0)
        for p in primes:
            counts = [p // s for s in scales]
            assert max(counts) * length <= p
            mu = sum(t * a / (2 * p) for t, a in zip(theta, counts))
            mean += mu
            variance += sum(t * a * (2*a + 1) / (6*p*p)
                            for t, a in zip(theta, counts)) - mu**2
        assert mean == 1 and Q(1, 100) <= variance * length <= 1


if __name__ == "__main__":
    curve()
    separator()
    mixture()
    print("Grouped congruences and ranks, isolated separators, four mixtures passed.")
