"""Certified estimates for the middle coefficients of BKS 8.1.

Python 3.12 and python-flint 0.9.0, using real balls throughout.
Run with assertions enabled. See MIDDLE.md.
"""

from functools import lru_cache

from flint import arb, ctx

ctx.prec = 80
zero = arb(0)
one = arb(1)


def q(a, b=1):
    return arb(a) / b


def ball(a, b):
    return a.union(b)


def target(N, c, d):
    return (c + d * (arb(N) / 79).log()) / N


# p cap in thousandths, lower n, lower sqrt(n)*theta in hundredths.
TABLE = [
    (360, 79, 174),
    (460, 79, 210),
    (666, 79, 350),
    (680, 80, 350),
    (700, 84, 350),
    (720, 90, 350),
    (740, 96, 350),
    (760, 103, 350),
    (780, 112, 350),
]
HS = q(17, 20)
DEPTH = 64


@lru_cache(None)
def factors(cap):
    P = q(cap, 1000)
    out = []
    for l in range(1, DEPTH + 1):
        u = HS * l
        z = (-u).exp()
        e = (-P * u).exp()
        if cap < 500:
            h = (1 - e, 1 - e, 1 - ((2 * P - 1) * u).exp())
        else:
            h = (1 - e, 1 - ((P - 1) * u).exp(), zero)
        out.append((l, u, z, h))
    return out


def hcoeff(cap, w):
    out = []
    for l, u, z, (f, g, h) in factors(cap):
        y = w * u
        e = (-y).exp()
        a = (y / 2).sinh() ** 2
        A = y / y.expm1()
        D = A + y / 2
        H = A * (f + e * (g + e * h))
        out.append((l, u, a, A * z, D, H))
    return out


@lru_cache(None)
def fixed_coeff(cap, N):
    return hcoeff(cap, (one / N).upper())


def harmonic_bound(cap, N, X, lo, hi):
    # w is a common upper bound for 1/n. For small angles we also
    # retain 1/n <= theta^2/X^2 to avoid a loss at zero.
    w = (hi / X) ** 2
    outer = one / N
    fixed = w >= outer
    if fixed:
        w = outer
    else:
        w = w.min(outer)
    w = w.upper()
    theta = ball(lo, hi)
    total = zero
    terms = []
    for l, u, a, az, D, H in fixed_coeff(cap, N) if fixed else hcoeff(cap, w):
        b = (theta * l / 2).sin().abs_lower()
        wb = None
        if b > 0:
            wb = w / (b * b)
        if l * hi <= 5:
            m = 1 / (X * (l * hi / 2).sin() / hi) ** 2
            wb = m if wb is None else wb.min(m)
        if wb is None:
            t = -one
        else:
            C = u * wb
            if b > 0:
                C = C.min(1 / b)
            G = (1 + a) / 4 * C
            z = (H - G).max(zero) - D
            v = 1 / (1 + wb * a / w)
            t = (z.min(z * v) + az * (1 - (wb * a / w * v).sqrt())).max(-one)
        h = (t / (l * u)).lower()
        terms.append(h)
        total += h
    score = total - 1 / (HS * DEPTH)
    # Drop the whole subsum on multiples of d. The tail estimate
    # takes credit for the omitted multiples above DEPTH as well.
    for d in range(2, 10):
        tail = (one / DEPTH - 1 / (d * arb(DEPTH + d))) / HS
        score = score.max(total - sum(terms[d - 1 :: d]) - tail)
    return score - HS**2 / 72


def high_case(cap, N, c):
    X = q(c, 100)

    def verify(a, b, bound, level=0):
        lo = harmonic_bound(cap, N, X, a, b)
        if lo > bound:
            return 1
        if level > 18:
            raise ArithmeticError((cap, N, c, a, b, lo * N, bound * N))
        mid = (a + b) / 2
        return verify(a, mid, bound, level + 1) + verify(mid, b, bound, level + 1)

    cnt = 0
    for a, b, d in [
        (zero, q(294, 100), q(184, 10)),
        (q(294, 100), arb.pi(), q(159, 10)),
    ]:
        cnt += verify(a, b, target(N, d, q(9, 2)))
    print("high", cap, N, c, cnt, flush=True)


def high_angles():
    assert 3 * (q(360, 1000) * 79 - 1) - 79 >= 2
    previous = 0
    for cap, N, c in TABLE:
        assert cap > previous and (N <= 79 or 27000 >= N * (1000 - previous))
        high_case(cap, N, c)
        previous = cap
    assert previous == 780


def exchange(a, N, s):
    # p >= a, n >= N. Bound (1/n) sum of the missing R's.
    b = 1 - a
    r = (b / N).sqrt()
    h = a - r
    if not h > 0:
        return None
    M = -(s * h / 2).tanh().log()
    excess = ((1 + 2 * N / s).log() - M).max(one)
    A = r * M
    B = b / (h * N) * excess
    if A >= 2 * B:
        return A
    return B + A * A / (4 * B)


def gaussian(a, b, x, y, N, theta, s):
    # a <= L/n <= b and x <= n*angle <= y, with y=None for infinity.
    # theta bounds the angle itself.
    cost = exchange(a, N, s)
    if cost is None or not cost < 1:
        return -one
    K = 12
    while K < 96 and K * s * a < 5 and 2 * K * theta < 5:
        K *= 2
    assert K * theta < 5
    P = a.min(1 - b)
    total = zero
    for l in range(1, K + 1):
        u = s * l
        c = (-u * P).exp()
        d = (-u * (1 - P)).exp()
        w = u / (2 * N)
        v = l * theta / 2
        r = s / x * (w.sinh() / w) * (v / v.sin())
        z = r / (1 + r * r).sqrt()
        H = (1 - c) * (1 - d)
        Y = H - z * z - (c + d + c * d) * z
        if l <= 3 and y is not None and c + d < 1:
            W = ball(x, y) * l
            U = (-u * a).exp().union((-u * b).exp())
            V = (-u * (1 - a)).exp().union((-u * (1 - b)).exp())
            J = (
                U * (W * ball(a, b)).sin()
                + V * (W * ball(1 - b, 1 - a)).sin()
                - (-u).exp() * W.sin()
            )
            R = (1 + w * w / 3) * z * z * (1 + c) * (1 + d) + s / x * J.upper().max(
                zero
            )
            Y = Y.max(H - R)
        total += Y / (l * u)
    tail = 2 * ((-s * K * P).exp() + (-s * K * (1 - P)).exp()) / (s * K)
    return total - tail - cost - s * s / 72


def short_hooks(a, b, x, y, N):
    if y is None:
        return -one
    F = q(1, 2) * (1 + (x / HS) ** 2).log()
    h = b * b / 3 + (q(4, 3) - 5 * a / 6) / N + one / (3 * N * N)
    return F * (1 - h * (y / q(54, 10)) ** 2) - q(148, 100) - HS**2 / 72


def moderate_case(p1, p2, cap):
    X = q(cap, 100)

    def verify(a, b, f, g, goal, power, level=0):
        # f <= 1/x <= g
        x = 1 / g
        y = 1 / f if f > 0 else None
        N = arb(79).max(27 / (1 - a)).max((x / X) ** 2)
        threshold = target(N, goal, power)
        lo = short_hooks(a, b, x, y, N)
        if lo > threshold:
            return 1
        theta = X / N.sqrt()
        for s in (q(18, 10), q(14, 10), q(21, 10), q(11, 10)):
            h = gaussian(a, b, x, y, N, theta, s)
            if h > threshold:
                return 1
            lo = lo.max(h)
        if level > 26:
            raise ArithmeticError((p1, p2, a, b, x, y, N, lo * N, threshold * N))

        def sub(c, d, u, v):
            return verify(c, d, u, v, goal, power, level + 1)

        if (b - a) * g > (g - f) * a:
            m = (a + b) / 2
            return sub(a, m, f, g) + sub(m, b, f, g)
        mid = (f + g) / 2
        return sub(a, b, f, mid) + sub(a, b, mid, g)

    for f, g, c, d in [
        (q(1, 10), q(25, 157), q(90, 10), q(3, 2)),
        (zero, q(1, 10), q(125, 10), q(3)),
    ]:
        cnt = verify(q(p1, 1000), q(p2, 1000), f, g, c, d)
        print("moderate", p1, p2, c, cnt, flush=True)


def moderate_angles():
    for lower, upper, X in [(40, 360, 174), (360, 460, 210), (460, 780, 350)]:
        moderate_case(lower, upper, X)


def thin_cell(b, c, gamma):
    # Upper endpoint b of q=m/n.
    # c bounds the normalized geometric sum, gamma gives radius gamma*q.
    u = 2 * gamma * c
    v = q(1176, 1000) * gamma**2
    assert 2 * v > u * u + 2 * u * v * b + 2 * v * v * b * b
    h = -(1 - b) * (1 - b).log() / b
    m = q(27)
    F = h + gamma.log() - (1 + u * b + v * b * b).log() / (2 * b)
    R = (2 * ((1 - b) / 2).cosh() / (1 - b)).log()
    return (
        F
        - ((2 * arb.pi() * m).log() / 2 + q(12, 100) / m) / m
        - R / m.sqrt()
        - b * b / 72
    )


def thin_angles():
    P = arb.pi()
    assert q(1).sinh() < q(1176, 1000)
    assert q(85, 20) * q(22, 2700) < q(1, 25)
    assert q(1, 25).sinc() > q(999, 1000)
    # For 6.28 <= x <= 8.5 the sine oscillation helps.
    for j in range(628, 850):
        z = ball(q(j, 200), q(j + 1, 200))
        c = (
            (q(1, 2).sinh() ** 2 + z.sin() ** 2) / (q(1, 4) + q(999, 1000) ** 2 * z**2)
        ).sqrt()
        assert c < q(27, 100)
    assert q(1, 2).cosh() / q(999, 1000) / q(85, 20) < q(27, 100)
    steps = [q(157, 25), q(10), q(14), q(20), q(30), q(45), q(60), q(90), q(120)]
    for i, j in [
        (0, 20),
        (20, 50),
        (50, 100),
        (100, 150),
        (150, 185),
        (185, 205),
        (205, 220),
    ]:
        lo, b = q(i, 1000), q(j, 1000)
        N = 27 / b
        total = zero
        for k, X in enumerate(steps):
            if k + 1 == len(steps) and i == 0:
                break
            Y = steps[k + 1] if k + 1 < len(steps) else P * 27 / lo
            c = q(1, 2).cosh() / (N * (X / (2 * N)).sin())
            c = c.min(q(27, 100))
            best = thin_cell(b, c, q(2))
            assert best * 27 > 5
            total += (
                q(8, 10) * q(27, 12) ** q(3, 2) * (Y**3 - X**3) / 3 * (-27 * best).exp()
            )
        if i == 0:
            assert P * q(1, 2).cosh() < q(355, 100)
            m = q(27)
            z = q(98, 100) + q(2).log() - 2 * q(355, 100) / 120 - q(1176, 1000) * 2 * b
            z -= ((2 * P * m).log() / 2 + q(12, 100) / m) / m
            z -= (2 * ((1 - b) / 2).cosh() / (1 - b)).log() / m.sqrt() + b * b / 72
            assert z > q(5, 4)
            total += (
                q(8, 10)
                * q(27, 12) ** q(3, 2)
                * (120**3 / (m - 3) + (P * m / b) ** 3 / 3)
                * (-5 * m / 4).exp()
            )
        assert total < q(6, 100)
        print("thin", i, j, total)


def totals():
    n = arb(79)
    c = q(4, 5) * (n / 36) ** q(3, 2)
    contrib = [
        c * (1000 - q(157, 25) ** 3) / 3 * arb(-9).exp(),
        c * (q(35, 10) * n.sqrt()) ** 3 / 3 * q(-125, 10).exp(),
        c * 2 * arb.pi() * n**3 * q(-184, 10).exp(),
        c * 4 * (arb.pi() - q(294, 100)) * n**3 * q(-159, 10).exp(),
    ]
    assert sum(contrib) < q(39, 100)
    print("sum", sum(contrib))


def constants():
    pi = arb.pi()
    X = q(157, 25)
    # Core integral bounds.
    r = q(7, 5)
    n = arb(79)
    s = HS
    d = (s / (2 * pi)) ** 2
    assert 27 * (1 - 28 / n) / 12 > r and n / 48 - 15 / q(144) > r
    assert X < 2 * pi and 1 / (1 + d) * s > q(83, 100)
    assert ((1 - d) / (1 + d)) > q(96, 100) and (1 - d) / (1 + d) ** 2 > q(94, 100)
    assert 2 * q(96, 100) ** 2 - 4 * 16 / (3 * (2 * pi) ** 2) > 1
    assert (2 * q(96, 100) - 1) / (4 * (1 + d)) > q(22, 100)
    a = 4 * r.sqrt()
    err = 15 / (120 * r * (1 - (4 / (2 * pi)) ** 2))
    assert err < q(151, 1000)
    assert 3 / (24 * n * n * r) < q(1, 10000)
    assert q(4, 5) * (a + 1 / a) * (-a * a / 2).exp() < q(1, 1000)
    assert q(-32, 100).exp() > q(726, 1000)
    e = 4 * pi * pi - 16
    B = 1 / (q(94, 100) ** 2 * r * e)
    assert B < q(35, 1000) and s * s / (q(94, 100) * e) < q(33, 1000)
    assert q(4, 5) * (1 / a + q(127, 100)) * q(1) / q(44, 100) * (
        -q(22, 100) * a * a
    ).exp() < q(21, 1000)
    # Quadratic minorant and numerator bound.
    k = q(1, 2) * (1 + (X / s) ** 2).log()
    assert k > q(2)
    h = q(27, 10)
    assert -(h.sin() / h).log() + (h * s / X) ** 2 / 6 < k
    C = q(35, 10) / n.sqrt()
    for l in [1, 2]:
        y = l * s / (2 * n)
        v = l * C / 2
        r = s / X * y.sinh() / y * v / v.sin()
        assert r / (1 + r * r).sqrt() < q(14, 100)
        assert 2 * y / (2 * y).expm1() > q(989, 1000)
    assert (
        pi * pi / 6 - q(989, 1000) * q(86, 100) * ((-s).exp() + (-2 * s).exp() / 4)
    ) / s < q(148, 100)
    # Very small ratios of width to size.
    a = q(174, 100)
    assert a * a * (q(13, 3) + q(1, 1875)) < q(54, 10) ** 2 / 2
    assert (
        20**2 * (q(1, 25) ** 2 / 3 + q(4, 3 * 625) + q(1, 3 * 625**2))
        < q(54, 10) ** 2 / 20
    )
    assert q(1, 4) * (1 + (20 / s) ** 2).log() - q(148, 100) - s * s / 72 > q(5, 100)
    assert target(625, q(125, 10), 3) < q(5, 100)
    assert target(5625, q(125, 10), 3) < q(9, 1000)
    assert q(9, 10) / 4 * (1 + (112 / s) ** 2).log() - q(148, 100) > q(6, 10)
    assert s.sinh() / s < q(1126, 1000)
    assert 2 * (s / 2).cosh() / q(999, 1000) / q(45, 10) < q(49, 100)
    assert (q(174, 100) / 150).sinc() > q(999, 1000)
    assert q(2, 100) - s * s / 72 > q(9, 1000)
    # Lower bound for the Cauchy estimate divided by the width.
    v = q(2, 45)
    a = q(4, 5)
    L = arb(225)
    rem = (
        -q(1, 2) * q(10, 9).log()
        + 1
        - v
        + a.log()
        - a * q(49, 100) * v.sqrt()
        - q(1126, 1000) * a * a / 2
    )
    rem -= ((2 * pi * L).log() / 2 + q(12, 100) / L) / L
    assert rem > q(1, 5)
    assert (1 + q(1, 3) * (s / 75) ** 2) * 3 / s < q(358, 100)
    assert q(1, 6) * q(25).log() + q(1, 5) - q(358, 100).log() / 3 - q(9, 100) > q(1, 5)
    assert ((18 / s + q(1, 625)) * s * s / 9).log() < q(54, 100)
    print("scalar inequalities passed")


if __name__ == "__main__":
    constants()
    totals()
    thin_angles()
    high_angles()
    moderate_angles()
