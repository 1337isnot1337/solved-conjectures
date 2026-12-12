"""Exact diagnostics for the Domb coefficient estimates. Standard library only."""

from fractions import Fraction as Q
from math import comb, factorial


def determinant(rows):
    """Fraction-free elimination for positive definite leading minors."""
    previous = 1
    while len(rows) > 1:
        pivot = rows[0][0]
        rows = [
            [(pivot * u - row[0] * v) // previous
             for u, v in zip(row[1:], rows[0][1:])]
            for row in rows[1:]
        ]
        previous = pivot
    return rows[0][0]


def leading(m, e):
    """Interpolate the unshifted determinant at consecutive positive points."""
    degree = m * (m - 1)
    moments = [
        [comb(n, k)**2 * comb(2*k, k) * comb(2*n-2*k, n-k)**e
         for k in range(n+1)]
        for n in range(2*m-1)
    ]
    values = []
    for x in range(1, degree+2):
        seq = [sum(a * x**k for k, a in enumerate(row)) for row in moments]
        values.append(determinant([seq[i:i+m] for i in range(m)]))
    # The jth forward difference multiplies (x-1)...(x-j) / j!.
    coeff = [Q(0)] * (degree + 1)
    basis = [1]
    for j in range(degree+1):
        for k, a in enumerate(basis):
            coeff[k] += Q(values[0] * a, factorial(j))
        values = [b-a for a, b in zip(values, values[1:])]
        basis = [a-(j+1)*b for a, b in zip([0]+basis, basis+[0])]
    return coeff


def main():
    for m, e, pos, expected in [(4, 0, 8, -576),
                                (8, 1, 28, -63283755721271659826786034399232)]:
        c = leading(m, e)
        n = len(c) - 1
        shifted = [sum(comb(j, k) * c[j] for j in range(k, n+1))
                   for k in range(n+1)]
        if not (c[pos] == expected and min(shifted) > 0
                and c[-1] == 2**(m-1)
                and (3+e)*shifted[1] == 2*n*shifted[0]):
            raise ArithmeticError(f"normalization or example failed at order {m}")
    u, v = Q(25, 39), Q(25, 18)
    def inverse(p, a):
        return 1 / ((p-a)*(1-p))

    c1 = inverse(Q(1, 9), Q(1, 64))
    c3 = inverse(Q(4, 9), Q(1, 5))
    checks = [
        (5*c1 + 4*c3)/1296 == Q(3, 44) < Q(3, 32),
        Q(28, 9) < 2 + Q(4, 3),
        Q(20, 17)*(u+v+Q(5, 34)*u*v) < Q(8, 3),
        2 + Q(5, 12) < Q(8, 3),
        Q(49, 45)*Q(4, 3)**2 + Q(53, 384) < Q(5, 2),
        Q(16, 15)*Q(25, 21)**2 + Q(17, 140) < 2,
    ]
    if not all(checks):
        raise ArithmeticError("cut comparison failed")
    print("Both interpolated leading minors and six rational bounds passed.")


if __name__ == "__main__":
    main()
