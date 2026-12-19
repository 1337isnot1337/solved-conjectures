"""Finite exact checks for the five-polynomial argument. No asymptotic claim."""

from fractions import Fraction as Q
from math import comb, factorial

N = 16
U, V = 42, 18
FREQ = (-1, 0, 1, -1, 1)


def eliminate(rows):
    """Echelon basis with pivot one, over the rationals."""
    basis = {}
    for row in rows:
        row = list(map(Q, row))
        for j, a in enumerate(row):
            if not a:
                continue
            if j not in basis:
                basis[j] = [x / a for x in row]
                break
            for k in range(j, len(row)):
                row[k] -= a * basis[j][k]
    return basis


def auxiliary():
    # The derivative of order i of exp(w*z) z^j/j! at zero.
    rows = []
    for order, support in ((U, (0, 1, 2)), (V, (1, 3)), (V, (1, 4))):
        for i in range(order):
            rows.append([
                comb(i, j) * w ** (i-j) if j <= i and a in support else 0
                for a, w in enumerate(FREQ) for j in range(N+1)
            ])
    basis = eliminate(rows)
    coeff = [Q(1)] * len(rows[0])
    for j in sorted(basis, reverse=True):
        coeff[j] = -sum(a * c for a, c in zip(basis[j][j+1:], coeff[j+1:]))
    assert any(coeff)
    assert all(sum(a*c for a, c in zip(row, coeff)) == 0 for row in rows)
    return [coeff[i:i+N+1] for i in range(0, len(coeff), N+1)]


def jet(poly, w, j, m):
    return sum(comb(j, i) * w ** (j-i) * sum(
        a * Q(m ** k, factorial(k)) for k, a in enumerate(poly[i:]))
        for i in range(min(j, N)+1))


def check():
    polys = auxiliary()
    assert U > 2*N + 1 and U+V-4 > 3*N and U+2*V-9 > 4*N
    for m in (1, 2, 7, 19):
        rows = [[jet(p, w, j, m) for p, w in zip(polys, FREQ)]
                for j in range(5*N-U-2*V+17)]
        assert len(eliminate(rows)) == 5
        # Substitute a rational parameter for the exponential to check
        # the exact endpoint shifts, differential signs and error term.
        t, q = Q(2*m+3, 2), 2*m+1
        p = t*q + (t-1/t)/(6*q)
        x, y, z = 6*q*q+2, 6*p*q, 6*p*p+2
        for a, b, c, d, e in rows:
            f, g, h = a/t+b+t*c, b+d/t, b+t*e
            assert a*x+b*y+c*z-d-e == (
                t*x*f-t*g-h/t+c*(t-1/t)**2/(6*q*q))
    print("Taylor conditions, five-column rank and exact pairings passed at four points.")


if __name__ == "__main__":
    check()
