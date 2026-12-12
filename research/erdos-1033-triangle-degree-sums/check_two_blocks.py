"""Exact Bernstein certificate for equation (7) in two-block-scalar.md."""
from itertools import combinations_with_replacement, product
from math import comb

# Endpoints on the four small grids have denominator 8. Use a common
# denominator Q for their coefficients, including a product of four means.
Q = 16**4
# S, Y, H have common denominator J on all interpolation grids.
J = 500 * 32
H = 6421 * 32


def coefficients(points):
    """Return the square scaled by Q and the complement scaled by 16."""
    pairs = [(i, i) for i in points] + list(zip(points, points[1:]))
    return [(i * j * (Q // 64), 16 - i - j) for i, j in pairs]


def interpolate(values):
    """36 times the degree-four Bernstein coefficients from five samples."""
    a, b, c, d, e = values
    return (36*a, -39*a + 144*b - 108*c + 48*d - 9*e,
            26*a - 128*b + 240*c - 128*d + 26*e,
            -9*a + 48*b - 108*c + 144*d - 39*e, 36*e)


def bisect(values):
    """Coefficients on the left and right halves, scaled by 16."""
    a, b, c, d, e = values
    m = a + 4*b + 6*c + 4*d + e
    return ((16*a, 8*(a+b), 4*(a+2*b+c), 2*(a+3*b+3*c+d), m),
            (m, 2*(b+3*c+3*d+e), 4*(c+2*d+e), 8*(d+e), 16*e))


def verify(rows, depth=0):
    if min(map(min, rows)) >= 0:
        return 1, depth
    if depth >= 7:
        raise ArithmeticError("unproved rectangle")
    left, right = zip(*(bisect(row) for row in rows))
    n, i = verify(list(zip(*left)), depth + 1)
    m, j = verify(list(zip(*right)), depth + 1)
    return n + m, max(i, j)


def check(first, second):
    (aa, ac), (bb, bc) = first
    (dd, dc), (ee, ec) = second
    A, B = Q - aa, Q - dd
    R, V = A + bb, B + ee
    if (A * B) % Q:
        raise ArithmeticError("inexact coefficient")
    M = A * B // Q - ac * bc * dc * ec
    sharp = A == B == M == Q and {bb, ee} == {0, Q}

    def sample(i, j):
        # T in [0,H] or [H/2,H], q in [0,1], at quarter steps.
        T = H // 8 * ((4 + i) if sharp else 2*i)
        S, Y = T * j // 4, T * (4-j) // 4
        I = H - T
        C = 2*Q*J + R*S + V*Y
        L = C + Q*I
        F1, F2 = S*(C + I*R), Y*(C + I*V)
        K = (S*A + Y*B)*J + M*S*Y
        # (7) times Q^2 J^4.
        return 12*J*L*(J*L + F1 + F2) - 16*L*I*K - (F1-F2)**2

    grid = [interpolate([sample(i, j) for j in range(5)]) for i in range(5)]
    return verify([interpolate(row) for row in zip(*grid)])


if __name__ == "__main__":
    for j in range(5):
        samples = [comb(4, j) * i**j * (4-i)**(4-j) for i in range(5)]
        if interpolate(samples) != tuple(36*256*int(i == j) for i in range(5)):
            raise ArithmeticError("interpolation matrix")
    pairs = list(product(coefficients([0, 1, 2, 4, 8]),
                         coefficients([0, 1, 3, 5, 8])))
    runs = [check(f, s) for f, s in combinations_with_replacement(pairs, 2)]
    print("Verified", len(runs), "pairs,", sum(n for n, _ in runs),
          "rectangles, maximum depth", max(d for _, d in runs))
