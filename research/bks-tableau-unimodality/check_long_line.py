"""Scalar checks and optional examples for LONG-LINE.md.

Python 3.12, python-flint 0.9.0, assertions enabled.
"""

from flint import arb, ctx

ctx.prec = 80
pi = arb.pi()


def q(a, b=1):
    return arb(a) / b


def B(u):
    return -(u / 2).tanh().log()


def K(z):
    return (1 + z * z).log() / 2


def var(u):
    return (u / (2 * (u / 2).sinh())) ** 2


def core():
    assert 1 + q(2, 27) ** 2 / 12 < q(1001, 1000)
    assert (2 / pi).sqrt() < q(8, 10)
    assert (1 / arb(27).sqrt()) < q(235, 1000)
    assert 2 / (q(14, 10) ** 3 * 27).sqrt() < q(235, 1000)
    a = q(23, 10)
    r = q(235, 1000)
    c = q(1001, 1000)
    assert (
        1
        - (2 * a / 27) ** 2 / (8 * 27)
        - r * r * a**6 / 18
        - c * r * a**4 / (3 * arb(27).sqrt())
        > 0
    )
    first = (
        1
        - q(8, 10) * (-a * a / 2).exp() / a
        - q(4, 8 * 27**3)
        - r * r * 15 / 18
        - c * r / arb(27).sqrt()
    )
    d = q(175, 1000)
    second = q(8, 10) * arb(2).sqrt() * (-d * a * a).exp() / (2 * d * a)
    d = q(2, 10)
    sharper = q(8, 10) * arb(2).sqrt() * (-d * a * a).exp() / (2 * d * a)
    assert sharper < q(43, 100)
    print("core", first, second, sharper)
    assert first > q(88, 100) and second < q(56, 100)


def small():
    # 0 < y <= 2.
    assert B(4 * arb(1)) + q(1, 81) < q(5, 100)
    assert var(arb(3)) < q(1, 2)
    assert var(arb(4)) + q(1, 27) < q(344, 1000)
    assert q(28 * 55, 6 * 27**2) < q(353, 1000)
    assert q(353, 1000) * (-arb(1).sin().log() + q(1, 6)) / 2 < q(61, 1000)
    for u in [q(50, 172), arb(1)]:
        assert (1 + u).log() / 2 - q(5, 100) > q(261, 1000) * u
    # z >= 1 and Y <= 4.
    loss = arb(0)
    m = arb(27)
    for X, Y in [(arb(1), q(5, 2)), (q(5, 4), arb(3)), (q(3, 2), arb(4))]:
        J = K(X) - q(353, 1000) * ((Y / 2 / (Y / 2).sin()).log() + q(1, 6)) - q(5, 100)
        assert m * J > 3
        loss += (
            q(8, 10)
            * m.sqrt()
            * (-m * J).exp()
            * (X / (m / 2 - 1) + X * X / (m / 2 - 2))
        )
    print("short arc", loss)
    assert loss < q(3, 100)
    # Y >= 4.
    assert 1 / (3 * (1 + 1 / pi**2)) > q(3, 10)
    assert q(1, 4).exp() < q(13, 10)
    total = arb(0)
    for A, D in [(4, 6), (6, 10), (10, 20), (20, 40), (40, None)]:
        r = 1 / (2 * m) + 1 / (2 * m * (A / (2 * m)).sin())
        assert r < q(27, 100)
        assert (1 - r) / 2 - (1 - r**3) / 12 > q(28, 100)
        J = ((1 - r) + r * r.log() + (1 - r**3) / 12) / 2 - q(5, 100)
        assert m * J > 3
        W = (q(D - A, 2) + q(D * D - A * A, 8)) if D is not None else pi * m / 2 + m * m
        part = q(8, 10) * m.sqrt() * W * (-m * J).exp()
        print(A, r, J, part)
        total += part
    print("large angles", total)
    assert total < q(34, 100)


def large():
    # 2 <= y <= (log m)/2.
    assert arb(4).exp() > 54
    assert (2 - q(1, 27)) * var(arb(2)) > q(14, 10)
    assert 2 * var(arb(6)) < q(18, 100)
    assert 8 * B(arb(6)) / q(14, 10) < q(3, 100)
    a = arb(1).sin() ** 2 * K(arb(1)) - q(18, 100) / (2 * q(14, 10))
    assert a > q(175, 1000)
    b = K(arb(2)) * (arb(1).sin() ** 2) - q(3, 100)
    assert arb(2).sin() > arb(1).sin()
    assert b > q(53, 100)
    v = (q(14, 10) * 27).sqrt() / 2
    assert v > 3
    loss = q(8, 10) * arb(5).sqrt() * 2 * v * (-q(53, 100) * v * v).exp()
    assert loss < q(8, 100)
    assert q(1, 108) + 1 / (108 * q(4, 108).sin()) < q(27, 100)
    h = q(27, 100)
    assert (1 - (-2 * (1 - h)).exp() - 2 * B(arb(6)) * (2 * h).exp()) > q(74, 100)
    U = arb(4).exp() / 2
    d = q(74, 100) * U * (-2 * h).exp()
    assert d > 11
    out = q(8, 10) * arb(2).exp() * (pi * U + 4 * U * U) * (-d).exp()
    print("larger y", a, b, loss, out)
    assert out < q(16, 100)
    assert (2 - h - q(1, 2)) * d > 5


def growth():
    assert var(arb(1)) > q(9, 10)
    assert q(1, 10) * (q(27, 2) - 2) > 1 + q(1, 27)
    assert q(3, 27) + q(1, 2) + q(5, 9) < q(117, 100)
    d = q(18, 10)
    assert (-(q(283, 100) - q(20, 9)) * d).exp() + (-q(183, 100) * d).exp() < q(4, 10)


if __name__ == "__main__":
    core()
    small()
    large()
    growth()
    print("PASS")
