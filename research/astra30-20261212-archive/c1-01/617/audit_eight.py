"""Exact checks for eight.md, using the Python 3 standard library.

All tests below order 1000 use integers. Cost bounds with a possible
denominator of two are stored doubled. Uniform estimates for larger
orders use rational arithmetic.
"""

from fractions import Fraction as Q
from math import isqrt


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


SPECIAL = {19: 8, 20: 8, 28: 11}


def special_row(r, d, tau, A, z):
    """Allow nonedges between the s outside vertices with a sole label."""
    w = r - 1
    S = 0
    X2 = 0
    # First forbidden total number of outside labels is z.
    for s in range(z):
        for m in range(z - s):
            lhs2 = s * (2 * (w - A) - s + 1)
            lhs2 += m * (2 * (tau + d - s) - m - 1)
            if lhs2 > 2 * w * d:
                continue
            S = max(S, s)
            if not m:
                require(s <= d, r, d, "sole labels alone", s)
                continue
            # Twice the extra cost binom(s,2)/m, rounded upwards.
            penalty2 = (s * (s - 1) + m - 1) // m
            X2 = max(X2, m + 2 * s - 1 + penalty2)
    return S, X2


def finite_order(r):
    w, v = r - 1, (r - 1) // 9
    g = max(r, r + v * v - 2 * v)
    tau = SPECIAL.get(r, (r - v - isqrt(g) + 1) // 2)
    L = r - v - 2 * (tau - 1)
    require(1 <= tau <= r - v and L > 0, r, "threshold")
    require((r - v - tau + 1) ** 2 > g, r, "double has a label")
    if r not in SPECIAL:
        require(L * L > g, r, "sole label clique")
    A = g // (r - v - tau + 1)
    require(A < w, r, "positive denominator")

    rows = []
    for d in range(v + 1):
        # Least z in [1,r] forbidden by the elementary subset inequality.
        for z in range(1, r + 1):
            if z * (2 * (tau + d) - z - 1) > 2 * w * d:
                break
        else:
            raise AssertionError((r, d, "no forbidden size"))
        if r in SPECIAL:
            rows.append(special_row(r, d, tau, A, z))
        else:
            S = w * d // (w - A)
            require(2 * S <= z, r, d, "too many sole labels")
            require(r - A - 2 * tau - 2 * d + z >= 0,
                    r, d, "coefficient of s")
            rows.append((S, z - 2))

    S = max(s for s, _ in rows)
    X2 = max(x2 for _, x2 in rows)
    Y2 = max(x2 - 2 * d for d, (_, x2) in enumerate(rows))
    E2 = 2 * (r - tau) + Y2
    require(2 * S + E2 <= 2 * w, r, "cell member")
    require(2 * A + X2 + E2 <= 2 * w, r, "one support label")
    for a in range(r - tau + 1):
        b = min(a, g // a) if a else 0
        require(min(2 * a + X2, E2) + 2 * b + X2 <= 2 * w,
                r, "two support labels", a, b)
    if r in SPECIAL:
        print(f"r={r}, tau={tau}, A={A}, S={S}, X={Q(X2, 2)}, Y={Q(Y2, 2)}")


def large_orders():
    rho, c, p = Q(1, 1000), Q(1, 9), Q(".38")
    g = Q(".0134")
    require(rho + c**2 < g, "edge cap")
    require(0 < p and p + rho <= 1 - c, "threshold range")
    L = 1 - c - 2 * p
    require(L > Q(".128") and L**2 > g, "sole label clique")

    A = Q(".027")
    require(g / (1 - c - p) < A, "miss bound")
    D = 1 - rho - A
    S = Q(".115")
    require(D == Q(".972") and c / D < S, "sole label bound")

    extra = Q(".18")
    require(2 * c * (1 / D - 1) < extra, "2s <= z")
    require(2 * c + extra + rho <= 1, "z <= r")
    require(1 - A - 2 * (p + rho) + extra > 0, "coefficient of s")
    factor = p - extra / 2 - rho
    require(factor == Q(".289") and 0 < 2 * factor < 1, "subset factor")
    require((2 * c + extra) * factor > c, "excluded z at d/r=1/9")

    X, Y = Q(".202"), Q(".09")
    require(Y == extra / 2 and c + Y < X, "outside costs")
    E = 1 - p + Y
    require(E == Q(".71"), "general outside bound")
    require(S + E == Q(".825") <= 1 - rho, "cell member")
    require(A + X + E == Q(".939") <= 1 - rho, "one support label")
    split = Q(".25")
    require(2 * split + 2 * X == Q(".904") <= 1 - rho, "small a")
    require(g / split < Q(".054"), "large a implies small b")
    require(E + Q(".054") + X == Q(".966") <= 1 - rho, "large a")


def main():
    for r in range(13, 1000):
        finite_order(r)
    large_orders()
    print("All 987 orders 13..999 and all rational bounds for r >= 1000 passed.")


if __name__ == "__main__":
    main()
