"""Exact cubic coefficient checks for the top-edge obstruction."""

from sympy import Poly, Rational as Q, expand, symbols


def main():
    h, i, j = symbols("h i j")
    third = Q(1, 3)
    c = Q(3, 125)
    nodes = [((third + c) / 2, c), (third - c, c), (Q(2, 9), Q(1, 9))]
    a, d = (sum(t * p[q] for t, p in zip((h, i, j), nodes)) for q in range(2))
    n = h + i + j
    m = a + n / 3
    v = third - c
    small = a * ((a + d) * (Q(608, 1000) * n + 2 * d - m)
                 + c * n * (m - d / 2)) - Q(3, 10) * d * n * (a + v * n)
    big = a * ((a + d) * (Q(6152, 10000) * n + d - m)
               + c * n * (n + d - m)) - d * v * n * (Q(6152, 10000) * n - a)
    for f in (small, big):
        poly = Poly(expand(f), h, i, j)
        assert len(poly.terms()) == 10 and poly.total_degree() == 3
        assert all(sum(e) == 3 and value > Q(1, 5000) for e, value in poly.terms())
        print(min(poly.coeffs()))


if __name__ == "__main__":
    main()
