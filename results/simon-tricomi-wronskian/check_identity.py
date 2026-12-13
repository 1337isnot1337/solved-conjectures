"""Exact algebraic regression for the Tricomi determinant identity."""

from fractions import Fraction as Q
from math import prod


def det(matrix):
    # Gaussian elimination on rational inputs, including singular examples.
    rows = [list(map(Q, row)) for row in matrix]
    result = Q(1)
    for j in range(len(rows)):
        k = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if k is None:
            return Q(0)
        if k != j:
            rows[k], rows[j] = rows[j], rows[k]
            result = -result
        result *= rows[j][j]
        for i in range(j + 1, len(rows)):
            factor = rows[i][j] / rows[j][j]
            for k in range(j + 1, len(rows)):
                rows[i][k] -= factor * rows[j][k]
    return result


def check(n, a, z):
    # Slots k correspond to s = a+k. Choose formal data at level b+1.
    v = [Q((-1)**(k // 3) * (k+3), 2*k+1) for k in range(2*n+2)]

    def lower(values):
        return [z*x + (a+k)*y for k, (x, y) in
                enumerate(zip(values, values[1:]))]

    u = lower(v)
    w = lower(u)

    def matrix(order, shift, values):
        return [[prod(a+shift+j+k for k in range(i)) *
                 values[shift+i+j] for j in range(order+1)]
                for i in range(order+1)]

    def pair(order, shift):
        rows = matrix(order, shift, u)
        # I_b'(s) / b = -I_{b+1}(s). Replace one row at a time.
        deriv = matrix(order, shift, v)
        return det(rows), -sum(det(rows[:i]+[row]+rows[i+1:])
                               for i, row in enumerate(deriv))

    d, dp = pair(n, 0)
    e, ep = pair(n-1, 2)
    f = det(matrix(n-1, 1, w))
    g = det(matrix(n, 1, v))
    assert z*(dp*e - d*ep) + d*e == a*f*g
    return bool(d*e*f*g)


if __name__ == "__main__":
    total = nonzero = 0
    for n in range(1, 7):
        for a in [Q(7, 4), Q(-1, 3), Q(1, 2)-n, *range(1-n, 1)]:
            for z in [Q(3, 5), Q(7, 2)]:
                nonzero += check(n, a, z)
                total += 1
    print(f"{total} exact identities, {nonzero} with all four determinants nonzero")
