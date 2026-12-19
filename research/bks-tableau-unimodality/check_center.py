"""Outward-rounded certificates for the central estimates, BKS 8.3(1).

Uses python-flint 0.9.0, with 80-bit real and complex balls. All input
endpoints are rational and all comparisons use strict enclosure.
"""

from flint import acb, arb, ctx

ctx.prec = 80


def q(m, n=1):
    return arb(m) / n


def f(u):
    if u == 0:
        return arb(1)
    return (u / 2 / (u / 2).sinh()) ** 2


def variance(a, d):
    # d = 3 is the bound for *all* d >= 3.
    b = q(2, 1024) if d == 2 else q(1, 32)
    N = 1024
    return sum(f(a * (q(k + 1, N * d) + b)) - f(a * q(k, N)) for k in range(N)) / (
        a * a * N
    )


def center():
    x = q(7, 2)
    for d in (2, 3):
        for a in range(1, 9):
            v = variance(a, d)
            u0 = q(1, 48 if d == 2 else 36)
            u = u0
            if a > 1:
                u = min(u0, q(1, (a - 1) * (8 if d == 2 else 4)))
            rho = (a - 1) ** 2 + 4 * arb.pi() ** 2
            E = 1024 * rho * v
            P = (u / v) / (4 * (1 - x * x / rho))
            Q = P * 4 / 3
            C = 1 - 2 * P * x * x / rho
            assert v > q(45, 10000) and C > q(63, 100)
            assert (
                3 * P + q(15, 2) * Q**2 / C ** q(7, 2) + q(903, 100) * Q / C ** q(5, 2)
            ) / E < q(34, 100)
            assert C * v * x * x / 2 > q(18, 1000)
            if a <= 2:
                assert C * v * x * x / 2 - 2 * u0 > q(33, 1000)
    print("16 variance and central-arc enclosures passed")


def G(x):
    z = (-x).exp()
    return z.polylog(2) - (-z).polylog(2)


def base(d, s0, s1):
    # s0 <= s <= s1, 2 <= d <= 14.
    w0 = s0 / d
    w1 = s1 / d
    c = q(d, 1024)

    def lo(h):
        a = w1 * h
        return q(d - 1, d) * (-a * d * c / 2).exp() * ((1 - (-a).exp()) / a - c)

    def loss(h):
        return q(d - 1, d) * (1 + (-w0 * h * (1 - c)).exp()) / (h * 14 * q(99, 100))

    upper = (G(w0) - G(s0)) / s0
    a = lo(1) + lo(2) / 2 - upper
    b = lo(1) + lo(3) / 3 - upper
    target = q(9, 100) if s0 == 2 else q(2, 100)
    assert a - loss(1) - loss(2) / 2 > target
    assert b - q(d - 1, 1024) * (q(100, 95) + 1 / (3 * q(58, 100))) > target
    return a


def oscillating(d, s, y):
    c = q(d, 1024)
    u = arb(0).union((d - 1) * c)
    result = arb(0)
    for h in (1, 2):
        w = acb(s / d, -y) * h
        integral = (1 - (-w).exp()) / w
        phase = (-u * w).exp()
        error = c + abs(w * c) ** 2 / 12
        result += ((phase * integral).real + error) / h
    return result * q(d - 1, d)


def outer():
    count = 0
    for j in range(120):
        s0 = 2 + q(j, 20)
        s1 = s0 + q(1, 20)
        s = s0.union(s1)
        target = q(9, 100) if j == 0 else q(2, 100)
        # d >= 15.
        theta = s1 * (q(1, 15) + q(15, 1024)) / 2
        assert -q(367, 1000) * theta.tanh().log() - arb.pi() ** 2 / (6 * s0) > target
        for d in range(2, 15):
            a = base(d, s0, s1)
            for k in range(52, 280):
                y = q(k, 20).union(q(k + 1, 20))
                if y * (1 + q(d * d, 1024)) < arb.pi():
                    continue
                assert a - oscillating(d, s, y) > target
                count += 1
    print(f"120 tilt intervals and {count} compact outer boxes passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    center()
    outer()
