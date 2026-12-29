"""Exact finite checks for the cube covariogram and its two-layer comparison."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def quadratic_period(p):
    # In Z[alpha], alpha^2 = alpha + 1. Phi_p(alpha) = u + v*alpha.
    powers = [(1, 0)]
    for _ in range(1, p):
        a, b = powers[-1]
        powers.append((b, a + b))
    u, v = map(sum, zip(*powers))
    order = abs(u * (u + v) - v * v)
    root = -u * pow(v, -1, order) % order
    assert (root * root - root - 1) % order == 0
    assert sum(pow(root, j, order) for j in range(p)) % order == 0
    # Evaluation is surjective and the norm gives exactly this quotient order.
    return powers, order, [pow(root, j, order) for j in range(p)]


def cube_pairs(p, layers):
    _, order, sites = quadratic_period(p)
    counts = Counter({0: 1})
    for site in sites * layers:
        previous = counts.copy()
        for residue, frequency in previous.items():
            counts[(residue + site) % order] += frequency
    pairs = sum(count**2 for count in counts.values())
    overlaps = 0
    for delta in product(range(-layers, layers + 1), repeat=p):
        if sum(u * v for u, v in zip(delta, sites)) % order == 0:
            overlaps += prod(comb(2 * layers, layers + u) for u in delta)
    assert pairs == overlaps
    assert order * pairs >= 4 ** (layers * p)
    return pairs


def dense_prefix():
    powers, order, sites = quadratic_period(31)
    length = 13
    a, b = powers[length - 1]
    assert (2 * 31) ** 2 * (a + 2 * b) < order
    ordinary_by_residue = {}
    for word in product(range(2), repeat=length):
        value = tuple(sum(digit * x[i] for digit, x in zip(word, powers)) for i in (0, 1))
        residue = sum(digit * x for digit, x in zip(word, sites)) % order
        assert ordinary_by_residue.setdefault(residue, value) == value
    return len(ordinary_by_residue)


def comparison_digit():
    masses = [Fraction(w, 5760) for w in [2275, 2824, 604, 56, 1]]
    assert sum(masses) == 1
    moments = [sum(w * j**(2 * k) for j, w in enumerate(masses)) for k in range(1, 9)]
    assert moments == [1, 3, 15, Fraction(205, 2), 864, Fraction(17019, 2),
                       94823, Fraction(2342073, 2)]
    assert all(moments[k - 1] < prod(range(1, 2 * k, 2)) for k in range(4, 9))
    # Both sides are polynomials of degree at most four in u = 1-cos(t).
    for u in map(Fraction, range(5)):
        c = 1 - u
        cosines = [1, c]
        for _ in range(2, 5):
            cosines.append(2 * c * cosines[-1] - cosines[-2])
        characteristic = sum(w * v for w, v in zip(masses, cosines))
        assert characteristic - (1 - u / 2) ** 2 == u**2 * (2 - u) * (30 - u) / 720


if __name__ == '__main__':
    for conductor in (5, 7):
        for m in (1, 2):
            print(f'p={conductor}, layers={m}, exact cube pairs={cube_pairs(conductor, m)}')
    print(f'p=31, 8192 ordinary and periodic words give {dense_prefix()} common classes')
    comparison_digit()
    print('All two-layer moments and the characteristic polynomial agree exactly.')
