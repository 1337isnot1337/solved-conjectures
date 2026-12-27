"""Check the two-by-two weighted inertia identity over the rationals.

The factor S cancels. After p2=1-p1 and q2=1-q1, the claimed equality is
bilinear in the coordinate arrays and has degree at most two separately
in p1 and q1. Test basis arrays and three values of each scalar.
"""

from fractions import Fraction
from itertools import product


def average(z, p, q):
    return sum(p[i] * q[j] * z[2 * i + j] for i, j in product(range(2), repeat=2))


def mixed(z):
    return z[0] - z[1] - z[2] + z[3]


def expanded(z, w, p, q):
    pp, qq = p[0] * p[1], q[0] * q[1]
    value = average(z, p, q) * average(w, p, q)
    value += pp * sum(q[j] * (z[j] - z[j + 2]) * (w[j] - w[j + 2])
                      for j in range(2))
    value += qq * sum(p[i // 2] * (z[i] - z[i + 1]) * (w[i] - w[i + 1])
                      for i in (0, 2))
    return value - pp * qq * mixed(z) * mixed(w)


def main():
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    weights = [(Fraction(i, 4), Fraction(4 - i, 4)) for i in (1, 2, 3)]
    count = 0
    for z, w, p, q in product(basis, basis, weights, weights):
        lhs = average([x * y for x, y in zip(z, w)], p, q)
        assert lhs == expanded(z, w, p, q), (z, w, p, q)
        count += 1
    print(f"checked {count} rational bilinear basis and interpolation cases")


if __name__ == "__main__":
    main()
