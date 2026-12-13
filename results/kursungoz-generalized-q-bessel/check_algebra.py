"""Rational algebra and one-dimensional constant checks for MOMENTS.md,
INTERVALS.md and PROOF.md. No floating-point arithmetic.
"""

from flint import fmpq_mpoly_ctx as ctx, fmpq as F
from itertools import combinations as cmb, permutations as per
from math import prod, factorial

if not __debug__:
    raise RuntimeError("Assertions are required")
R = ctx.get(("a", "b", "c", "d"))
a, b, c, d = R.gens()
X = (a, a + b, a + b + c, a + b + c + d)


def quotient(u, v):
    t, r = divmod(u, v)
    assert not r
    return t


def nonnegative(g):
    assert all(z >= 0 for z in g.coeffs()), g


def ks(x):
    """M times the local cubic K and the corresponding share L of N times
    the variance surplus. These formulas sum over labelled occurrences."""
    M = prod(
        sum(U) ** (5 - len(x) if j == 2 else 1)
        for j in range(2, len(x) + 1)
        for U in cmb(x, j)
    )
    k = len(x)

    def f(num, den):
        return num * quotient(M, den)

    if k == 2:
        a, b = x
        W = f((a * b) ** 2, (a + b) ** 2)
        K = f((a * b) ** 2 * (a - b) ** 2, 12 * (a + b) ** 3)
        L = (a + b) * (a * b * M / 4 - W + (a**2 + b**2) * M / 36)
    elif k == 3:
        a, b, c = x
        W = f(4 * (a * b * c) ** 2, (a + b) * (a + c) * (b + c) * sum(x))
        T = (a * b + a * c + b * c) * M / 18 - W
        pairs = list(cmb(x, 2))
        K = sum(f(2 * a * b * c * u * v, sum(x) * (u + v)) for u, v in pairs)
        K -= 2 * f((a * b * c) ** 2, (a + b) * (a + c) * (b + c))
        K -= sum(
            f((u * v) ** 2 * w * z, (u + v) ** 2 * (w + z))
            for (u, v), (w, z) in per(pairs, 2)
        )
        L = sum(x) * T + sum(
            t
            * (u * v * M / 4 - f((u * v) ** 2, (u + v) ** 2) + (u * u + v * v) * M / 36)
            / 2
            for t, u, v in per(x)
        )
    else:
        assert k == 4
        K = -f(6 * prod(x), sum(x))
        L = 0
        for a, b, c, d in per(x):
            # Each triple and crossing edge occurs twice. Each path
            # occurs twice and each star six times.
            K += f(2 * a * b * b * c * d, 2 * (a + b) * (b + c + d))
            K -= f(a * b * b * c * c * d, 2 * (a + b) * (b + c) * (c + d))
            K -= f(a**3 * b * c * d, 3 * (a + b) * (a + c) * (a + d))
            T = (a * b + a * c + b * c) * M / 18 - f(
                4 * (a * b * c) ** 2, (a + b) * (a + c) * (b + c) * (a + b + c)
            )
            L += d * T / 6
    return M, K, L


def support(f, Z):
    """Inclusion and exclusion selects monomials meeting every index in Z."""
    return sum((-1) ** (len(Z) - j) * f(U) for j in range(len(Z) + 1) for U in cmb(Z, j))


def cubic():
    caps = [172, 267, 340, 458, 552, 608, 640, 660]  # units of 1/100000
    for k in (2, 3, 4):
        x = X[:k]
        M, K, L = ks(x)
        nonnegative(K)
        nonnegative(L - 20 * K)
        for i, a0 in enumerate(x):
            Y = x[:i] + x[i + 1 :]
            J = support(lambda U: (a0 + sum(U)) ** 3, Y)
            nonnegative(878 * J * M - 100000 * K)
            den = prod((a0 + b) ** 2 for b in Y)

            def marked(U):
                return (a0 + sum(U)) ** 2 * sum(
                    b * (a0 - b) ** 2 * quotient(den, (a0 + b) ** 2) for b in U
                )

            g = support(marked, Y) * M - 24 * K * den
            if i in (0, k - 1):
                nonnegative(g)
            else:
                # Cover each weak ordering of the successive gaps.
                for sig in per(R.gens()[1:k]):
                    sub = [a] + [sum(sig[: sig.index(u) + 1]) for u in R.gens()[1:k]]
                    nonnegative(g.compose(*sub, *R.gens()[k:]))
        # Fixed first length, all others >=1 in sorted order.
        for t, cap in enumerate(caps, 1):
            Y = tuple(1 + v for v in X[: k - 1])
            M, K, _ = ks((0 * a + t,) + Y)
            J = support(lambda U: (t + sum(U)) ** 3, Y)
            nonnegative(cap * J * M - 100000 * K)


def unit_interval(g):
    """Clear denominators on the 32 adjacent closed subintervals."""
    n = 32
    degree = max(u[0] for u in g.to_dict())
    for i in range(n):
        nonnegative(
            sum(
                z * (i + a * (i + 1)) ** u[0] * (n + n * a) ** (degree - u[0])
                for u, z in g.terms()
            )
        )


def kernel():
    x = a
    den = (2 - x) * (1 + x)
    t = x * (1 - x) ** 2 * (2 * x - 1)
    for g in (
        37 * den + 1000 * t,
        12 * den - 1000 * t,
        114 * (2 - x) - 1000 * x * x * (1 - x),
        172 * (2 - x) - 1000 * x * (1 - x),
    ):
        unit_interval(g)
    # Reference tangent with slope bound min(.192,1.25/A).
    # Divide by b=B-1 after clearing the positive denominators.
    for A in [j + 0 * a for j in range(1, 7)] + [a + 7]:
        B = 1 + b
        top = quotient(
            2 * B * A**2 * (A + 1) * (A + 2) - A**2 * (A + B) * (1 + B) * (A + 1 + B), b
        )
        t = A * (A + 1) * (A + 2) * (1 + B) * (A + 1 + B)
        g = top * A + F(5, 4) * t if A == 7 + a else top + F(192, 1000) * t
        # The resulting quadratic is nonnegative even on all real b.
        q = g.compose(a, 0 * a, c, d)
        z = quotient(g - q, b)
        r = z.compose(a, 0 * a, c, d)
        p = quotient(z - r, b)
        nonnegative(p)
        nonnegative(q)
        nonnegative(4 * p * q - r * r)
        assert p.compose(a, 0 * a, c, d) == p


def collisions():
    # Bound W2 - (W3(a,a,b)+W3(a,b,b))/2 by ab/12.
    u, v = X[:2]
    den = 6 * (u + v) ** 2 * (2 * u + v) * (u + 2 * v)
    g = u * v * den / 12 - 6 * (u * v) ** 2 * (2 * u + v) * (u + 2 * v)
    g += 6 * (u**3 * v**2 * (u + 2 * v) + u**2 * v**3 * (2 * u + v))
    nonnegative(g)
    # G >= H/6 where H is the sum of the three pair distances.
    u, v, w = X[:3]
    pair = (u + v) * (v + w) * (u + w) * (u + v + w)
    M = u * v * w * pair
    G = sum(quotient(M, z) for z in (u, v, w)) / 3 - (u * v * w) ** 2 * 24
    H = sum((q - r) ** 2 * quotient(M, q * r * (q + r)) for q, r in cmb((u, v, w), 2))
    nonnegative(6 * G - H)

    # Numerator of 3abc G on (1,u,v).
    def num(u, v):
        D = (1 + u) * (1 + v) * (u + v) * (1 + u + v)
        return (u + v + u * v) * D - 72 * (u * v) ** 2, D

    u, v = 2 + a, 2 + a + b
    g, D = num(u, v)
    nonnegative(5 * g - 2 * D * (2 * u * v - u - v))
    g, D = num(1, u)
    nonnegative((1 + u) * (g - D * (u - 1)) - D * (u - 1) * (u - 2))


def first_inequality():
    # (PROOF.md) Substitute eta=b/(1+b), s=sqrt(t).
    # Clear by multiplying by 30000*s^4*(1000*(1+b)*D)^3*(1+b).
    for left, right in [(98, 115), (115, 130), (130, 160), (160, 200), (200, None)]:
        s = F(left, 100) + a
        H = (400 * s * s + 380) * (1 + b) + 220 * b
        g = (59 * s**4 - 66 * s * (s * s - F(29, 30))) * H**3 * 30 * (1 + b)
        g -= 1296 * b * s**6 * 10**9 * (1 + b) ** 3 + 460 * H**3
        if right:
            # Replace a by (right-left)*a/(100*(1+a)).
            assert max(u[0] for u in g.to_dict()) <= 10
            g = sum(
                w * a**i * (100 + 100 * a) ** (10 - i) * (right - left) ** i * b**j
                for (i, j, _, _), w in g.terms()
            )
        nonnegative(g)


def constants():
    def series(x, n):
        return sum(F(1, factorial(i)) * x**i for i in range(n + 1))

    def above(x):
        assert 0 <= x < 10
        return series(x, 18) + x**19 / factorial(19) / (1 - x / 20)

    # Standard pi bounds, and lower/upper bounds for phi(0).
    pi = F(314159, 100000)
    low, high = F(39894, 100000), F(39895, 100000)
    assert 2 * F(314160, 100000) * low**2 < 1 < 2 * pi * high**2
    assert 4 * pi**2 > F(394, 10)
    assert 8 / pi < F(2547, 1000) and 15 * high < F(5985, 1000)
    assert 3 * high < F(1197, 1000)
    assert 1 / (12 * pi) < F(266, 10000) and high / 4 < F(1, 10)
    e = F(2719, 1000)
    assert above(F(1)) < e
    u = F(11, 2)
    assert 1 / series(u**2 / 72, 12) < F(657, 1000)
    assert above(u**2 / 36) < F(232, 100)
    assert 1 - F(7, 20) ** 2 / 6 > F(978, 1000)
    assert F(7, 20) * (1 - F(7, 20) ** 2 / 6) > F(34, 100)
    assert above(u**2 / 24) < (pi + 1) * (1 - F(17, 80) ** 2 / 6)
    # Phase tail and log-sinc tail multipliers.
    ratio = (u / 2 + u * u / 12 + 3 * F(878, 100000) * u**3) / 24
    assert ratio < 1 and 2 * ratio**2 < (1 - ratio) ** 2
    assert 1 / (1 - u * u / F(394, 10)) < F(44, 10)
    # All-p sign margins, p >= 32.
    for j in (1, 2):
        power = j + 1
        z = F(17, 2)
        V = F(29 if j == 1 else 31, 36)
        sig = F(232, 100)
        assert sig**2 > F(32, 6) + F(4, 100)
        mid = F(657, 1000) ** 31 * (F(232, 100) if j == 1 else 1)
        C = e ** (32 + (j == 1))
        H = mid * (z**power - u**power) / (power * pi)
        H += C * (2 / (F(978, 1000) * z)) ** 32 * z**power / ((32 - power) * pi)
        H += C * F(3142, 1000) ** j / (power * 33 ** (32 - power) * F(34, 100) ** 32)
        # At the minimum variance u*sqrt(V) lies between 4 and 6.
        assert 16 < u * u * V < 36
        G = (1 if j == 1 else F(25, 4)) / pi / series(u * u * V / 2, 50)
        disc = (F(266, 10000) if j == 1 else F(1, 10)) / (V * 33**2)
        assert sig**power * H + G + disc < (F(4, 10000) if j == 1 else F(2, 1000))
    # Gaussian curvature and local cubic term.
    w = F(7, 10)
    assert (1 - w * w) * low / above(w * w / 2) > F(159, 1000)
    R = F(9, 8)
    assert (F(23, 10000) * 1296 / 32) ** 2 * R**3 / (F(2, 5) * R + F(3, 5)) ** 7 < F(
        94, 1000
    ) ** 2
    assert F(3, 10) ** 2 * 4 / 27 < F(116, 1000) ** 2
    assert (F(2547, 1000) * F(116, 1000)) ** 2 / 31 < F(54, 1000) ** 2
    # First derivatives. The signed distance lies between .157 and 1.31.
    assert F(539, 1000) ** 2 > F(9, 31)
    assert (w - F(539, 1000)) ** 2 > F(157, 1000) ** 2 * (1 + F(4, 100) * 36 / 31)
    assert (w + F(539, 1000)) ** 2 < F(131, 100) ** 2 * (1 - F(3, 31))
    for t in (F(157, 1000), F(131, 100)):
        assert t * low / above(t * t / 2) > F(61, 1000)
    assert (F(1197, 1000) * 6 / 20) ** 2 / 30 < F(66, 1000) ** 2
    assert F(1, 2 * 33) + F(3, 33**2) < F(2, 100)
    bound = f = F(1)
    for i in range(1, 8):
        f *= (4 + 2 * i) * F(36, 29) / F(394, 10)
        bound += 2 * f / (i + 2) * (F(44, 10) if i == 7 else 1)
    assert F(2548, 1000) * 1296 * bound / (2880 * F(294, 100)) < F(46, 100)


if __name__ == "__main__":
    cubic()
    kernel()
    collisions()
    first_inequality()
    constants()
    print("Cubic, kernel, collision, slope and constant checks passed.")
