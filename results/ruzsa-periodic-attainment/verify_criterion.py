"""Finite checks for the Fourier criterion and its reductions.

Python 3.10+, standard library, assertions enabled. The Fourier comparisons
use floating point. The modular graphs and the two-variable maxima are exact.
"""

from cmath import exp, pi
from functools import cache
from itertools import product
from math import gcd, prod


def near(x, y):
    assert abs(x - y) < 1e-9, (x, y)


def fourier(f):
    m = len(f)
    roots = [exp(-2j * pi * k / m) for k in range(m)]
    return [sum(f[x] * roots[x * k % m] for x in range(m)) / m
            for k in range(m)]


def spectral_count(coeff, b, hat):
    m = len(hat)
    return sum(exp(2j * pi * b * k / m) *
               prod(hat[a * k % m] for a in coeff) for k in range(m))


def check_equation(m, coeff, b):
    """Direct solutions, labeled cycles, projections and the Fourier count."""
    assert gcd(*coeff) == 1
    t = len(coeff)
    f = [(x * x + 5 * x + 2 * b) % 13 / 12 for x in range(m)]
    S = {x for x in range(m) if f[x] >= 0.5}
    total = 0.0
    solutions = good = 0
    marginals = [[0] * m for _ in coeff]
    for xs in product(range(m), repeat=t):
        if (sum(a * x for a, x in zip(coeff, xs)) - b) % m == 0:
            total += prod(f[x] for x in xs)
            solutions += 1
            good += all(x in S for x in xs)
            for i, x in enumerate(xs):
                marginals[i][x] += 1
    assert solutions == m ** (t - 1)
    assert max(map(max, marginals)) <= max(map(abs, coeff)) * m ** (t - 2)
    near(total / solutions, spectral_count(coeff, b, fourier(f)))
    for k in (2, 3):
        near(total / solutions, spectral_count(coeff, b, fourier(f * k)))

    # Translate the first edge by -b. For each cycle with a fixed start
    # we can count possible labelings as a product of edge multiplicities.
    edges = []
    for i, a in enumerate(coeff):
        layer = [0] * m
        for x in S:
            layer[(a * x - (b if i == 0 else 0)) % m] += 1
        assert max(layer) <= abs(a)
        edges.append(layer)
    paths = [1] + [0] * (m - 1)
    simple = paths[:]
    for layer in edges:
        paths = [sum(paths[x] * layer[(y - x) % m] for x in range(m))
                 for y in range(m)]
        simple = [sum(simple[x] for x in range(m) if layer[(y - x) % m])
                  for y in range(m)]
    assert simple[0] <= paths[0] == good
    return solutions


def check_transfer(m, new, a, r, b, L):
    """Transport a smoothed weight to another group, including collisions."""
    assert sum(c * d for c, d in zip(a, r)) == 1
    # Frequencies 0, ±1/m, ±2/m have the same small relations after
    # replacement by 0, ±1/new, ±2/new. All differences are represented
    # by integer multiples of 1/m of absolute value at most 4L.
    R = sum(map(abs, r))
    A = max(map(abs, a))
    assert min(m, new) > max(8 * L, 4 * L * (1 + A * R))
    f = [float(x < m // 3 or m // 2 < x < 2 * m // 3) for x in range(m)]
    hat = fourier(f)
    B = list(range(-2 * L, 2 * L + 1))
    k = len(B)
    for n in [m, new]:
        phases = [exp(2j * pi * x / n) for x in range(n)]
        g = [sum(hat[(x - y) % m] * phases[(x - y) * z % n]
                 for x in B for y in B) / k for z in range(n)]
        assert all(-1e-9 < val.real < 1 + 1e-9 and abs(val.imag) < 1e-9 for val in g)
        ng = fourier(g)
        expected = [0j] * n
        for z in range(1 - k, k):
            expected[z % n] = hat[z % m] * (k - abs(z)) / k
        near(max(abs(u - v) for u, v in zip(ng, expected)), 0)
        near(ng[0], hat[0])
        if n == m:
            old_norm = sum(map(abs, ng))
            assert old_norm <= sum(map(abs, hat)) + 1e-9
            old_T = spectral_count(a, b, ng)
            assert abs(old_T - spectral_count(a, b, hat)) <= (
                len(a) * A * max(abs(u - v) for u, v in zip(hat, ng)) + 1e-9)
        else:
            near(old_norm, sum(map(abs, ng)))
            error = abs(spectral_count(a, b, ng) - old_T)
            bound = A * 2 * pi * abs(b) * 4 * L * R * abs(1/m - 1/new)
            assert error < bound + 1e-9


def binary_maximum(m, a, d, b):
    neighbors = [0] * m
    allowed = (1 << m) - 1
    for x, y in product(range(m), repeat=2):
        if (a * x + d * y - b) % m:
            continue
        if x == y:
            allowed &= ~(1 << x)
        else:
            neighbors[x] |= 1 << y
            neighbors[y] |= 1 << x

    @cache
    def search(mask):
        if not mask:
            return 0
        bit = mask & -mask
        residual = mask ^ bit
        return max(search(residual),
                   1 + search(residual & ~neighbors[bit.bit_length() - 1]))
    return search(allowed)


def check_binary():
    count = 0
    for v in range(1, 9):
        for u in range(1, v + 1):
            if gcd(u, v) != 1:
                continue
            for d, m in product([-v, v], range(2, 17)):
                for b in range(m):
                    size = binary_maximum(m, u, d, b)
                    if v > 1:
                        assert size * (v + 1) < m * v
                    elif d == 1:
                        fixed = sum((2 * x - b) % m == 0 for x in range(m))
                        assert 2 * size == m - fixed
                    else:
                        length = m // gcd(b, m)
                        assert size == m // length * (length // 2)
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    cases = [((1, 1, -2), (1, 0, 0)),
             ((2, 3, -5), (-1, 1, 0)),
             ((2, -4, 3), (-1, 0, 1)),
             ((6, 10, -15), (1, 1, 1)),
             ((2, 3, -4, -6), (-1, 1, 0, 0))]
    tests = solutions = transfers = 0
    for coeff, r in cases:
        for m in list(range(2, 14)) + ([30] if len(coeff) == 3 else []):
            for b in (-5, 0, 1, 6):
                solutions += check_equation(m, coeff, b)
                tests += 1
        for b in (0, 2, -3):
            check_transfer(383, 409, coeff, r, b, 2)
            transfers += 1
    print("Equation checks:", tests, "solving tuples:", solutions)
    print("Frequency transfers:", transfers)
    print("Exact binary maxima:", check_binary())
