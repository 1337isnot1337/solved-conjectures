"""Optional integer Bernstein check of inequality (4), independent of the quartic."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, prod


class Poly(dict):
    """Sparse integer polynomials in U,V,F,B, indexed by exponent tuples."""

    def __add__(self, other):
        terms = Poly(self)
        for key, value in as_poly(other).items():
            terms[key] = terms.get(key, 0) + value
        return terms

    __radd__ = __add__

    def __neg__(self):
        return Poly((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        terms = defaultdict(int)
        for (i, j, k, l), x in self.items():
            for (a, b, c, d), y in as_poly(other).items():
                terms[i + a, j + b, k + c, l + d] += x * y
        return Poly(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        result = 1
        for _ in range(n):
            result = result * self
        return result


def as_poly(value):
    return value if isinstance(value, Poly) else Poly({(0, 0, 0, 0): value})


SCALE = 16 * 3**12


def cleared(P, V, F, B):
    """SCALE times 4 d (1-f)^2 W^2 times (4), P=3p, B=9b/4."""
    j = F * (1 - F)
    D = V * (3 + 4 * B * j**2)              # 3d
    M = D**2 * j                             # 9m
    T = 27 + 4 * B * M                      # 27W
    H = P * M                                # 27h
    Z = 18 - 6 * F - P * D * (1 - F)        # 18 Z_0
    L = (81 + H) * P**2 - 324 * P + 324 * B  # 243 ((3+h)p^2 - 4p + 3b)
    K = 9 - P * D * j                        # 9 (1-pdj)
    return (16 * D * (1 - F)**2 * T**2 * L
            + (4 * SCALE // (27 * 9 * 324)) * T * K * Z**2
            - (28 * SCALE // (81 * 18**4)) * B * M * Z**4)


def check_scaling(p, v, f, b):
    j = f * (1 - f)
    d = v * (1 + 3 * b * j**2)
    m = d**2 * j
    h, s = p * m, b * m
    W = 1 + 3 * s
    Z0 = 1 - p * d * (1 - f) / 2 - f / 3
    R = Z0 / (1 - f)
    val = ((3 + h) * p**2 / 4 - p + 3 * b / 4
           + R**2 / (d * W) * (1 - p * d * j - 7 * s * Z0**2 / (4 * W)))
    assert cleared(3 * p, v, f, 9 * b / 4) == SCALE * 4 * d * (1 - f)**2 * W**2 * val


def check_bernstein(poly):
    degrees = tuple(max(key[i] for key, c in poly.items() if c) for i in range(4))
    # Replace x^a by the binomial expansion of x^a (x + (1-x))^(n-a).
    # Rotate that axis to the end. After four passes all axes are converted.
    for n in degrees:
        terms = defaultdict(int)
        for (a, b, c, d), value in poly.items():
            if value:
                for k in range(a, n + 1):
                    terms[b, c, d, k] += value * comb(n - a, k - a)
        poly = terms
    assert degrees == (4, 7, 36, 9)
    assert all(c >= 0 for c in poly.values())
    print(degrees, prod(n + 1 for n in degrees), "nonnegative coefficients including zeros")


if __name__ == "__main__":
    check_scaling(Q(7, 9), Q(1), Q(2, 3), Q(1, 5))
    check_scaling(Q(9, 7), Q(3, 5), Q(1, 11), Q(4, 9))
    U, V, F, B = [Poly({key: 1}) for key in
                  [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]]
    for P in (3 * U, 3 + U):
        check_bernstein(cleared(P, V, F, B))
