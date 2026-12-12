"""Exact checks of the digit construction, independent of the asymptotic proof."""

from collections import Counter
from itertools import product
from math import log


def digits(n, d, p):
    return [(n // p**j) % p for j in range(d)]


def encode(word, base):
    return sum(x * base**j for j, x in enumerate(word))


def square(v, p, modulus):
    """Reduction modulo T^d + sum_i modulus[i] T^i, low degree first."""
    d = len(modulus)
    u = [0] * (2 * d - 1)
    for i, x in enumerate(v):
        for j, y in enumerate(v):
            u[i+j] += x*y
    for i in range(2*d-2, d-1, -1):
        for j, c in enumerate(modulus):
            u[i-d+j] -= c * u[i]
    return [x % p for x in u[:d]]


def powers(p, modulus, a, b):
    d = len(modulus)
    base = 2*(a+b)*(p-1) + 1
    points = []
    for t in range(p**d):
        v = digits(t, d, p)
        points.append(1 + encode(v + square(v, p, modulus), base))
    assert len(set(points)) == p**d and max(points) <= base**(2*d)
    return points


def profile(triple, weights):
    # Test triviality by the original per-value definition, including repeats.
    totals = Counter()
    for point, c in zip(triple, weights, strict=True):
        totals[point] += c
    return tuple(sorted(totals.items()))


def check(points, a=1, b=2):
    m = len(points)
    weights = (a, b, a+b)
    hit = {}
    repeated = 0
    for triple in product(points, repeat=3):
        total = sum(t*w for t, w in zip(triple, weights, strict=True))
        if total in hit:
            other = hit[total]
            assert profile(triple, weights) == profile(other, weights), (triple, other)
            repeated += 1
        else:
            hit[total] = triple
    assert repeated == m*(m-1)//2
    # Test the difference criterion separately, with both signs and zero.
    if (a, b) == (1, 2):
        diff = {x-y for x, y in product(points, repeat=2)}
        assert len(diff) == m*(m-1)+1
        if m <= 27:
            assert all(x == y for x, y in product(diff, repeat=2)
                       if (x + 2*y) % 3 == 0 and (x + 2*y)//3 in diff)
    print(f"weights={weights}, size={m}, triples={m**3}, duplicate totals={repeated}")


def main():
    print(f"exponent={log(3)/(2*log(13)):.10f}")
    # T, T^2+1, T^3-T+1, T^4+T+2 over the field of three elements.
    for modulus in ([0], [1, 0], [1, 2, 0], [2, 1, 0, 0]):
        check(powers(3, modulus, 1, 2))
    # The same construction with a different prime and a different split.
    for a, b in ((1, 4), (2, 3)):
        check(powers(5, [2, 0], a, b), a, b)


if __name__ == "__main__":
    main()
