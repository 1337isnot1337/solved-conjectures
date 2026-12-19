"""Rational checks for hundred.md. Run in this directory with assertions enabled."""

from fractions import Fraction as F

from check_localization import PI_HI, PI_LO, exp_bounds, q

N = 100
P = F(N - 1, N)
H = q(0.03142)
DELTA = q(0.0471)
LOW = 1 - DELTA
TAU = q(0.262)
D_MAX = q(0.00304)
GAP = q(3.65)


def localization():
    assert PI_HI / N < H
    alpha = q(1.039)
    assert (alpha - 1) ** 2 > F(2, 3) * q(2.2) * H**2
    # On each cell use an upper bound for the right and a lower one for the left.
    cells = 0
    for lam, first, b in [(q(0.164), 310, F(0)), (q(0.105), 0, q(1.8))]:
        d = P - lam * alpha
        base = lam * P / 2 + d**2 / 3
        u = 4 * lam - 50 * H**2 / 3
        v = 2 * lam * (q(0.495) - q(1.4) * q(0.4) * H**2 - 3 * lam)
        assert min(u, v, d) > 0
        for j in range(first, 400):
            lo, hi = F(j, 1000), F(j + 1, 1000)
            x = q(0.36) * hi + F(1, 3)
            y = q(0.45) * H * hi + q(0.036)
            z = base + u * lo + v * b - x - y * y
            assert z > 0 and z * z > 4 * x * y * y
            cells += 1
    return cells


def geometry():
    f, b = q(1.096), q(0.4)
    assert f * f > q(1.2) and (f + b) * H < DELTA
    assert F(3, 2) * PI_HI * (1 + f * H) * q(2.7) * H**2 < q(0.236) ** 3
    assert (q(0.236) + b * H) / LOW < TAU
    arc = q(3.475)
    assert (arc - 1) ** 2 > q(0.62) * PI_HI**2 and arc / LOW < GAP
    assert arc * H < LOW
    dq = q(2.78) / LOW**2
    assert dq < q(3.07) and dq * H**2 < D_MAX
    assert LOW * (1 - H**2 / 8) > q(0.9527)
    assert 1 - q(0.05) + q(0.05) ** 2 / 2 < q(0.9527)
    # -log cos(h/2) <= (h^2/8)/(1-h^2/8)
    assert F(1, 8) / (1 - H**2 / 8) < q(0.126)
    r2 = q(0.38) + DELTA * q(2.78) / LOW
    assert q(1.2) + (1 + 1 / LOW**2) * r2 / 2 + q(0.126) < q(1.88)
    assert q(1.753) ** 2 > q(3.07)
    assert 2 * H * (q(1.88) + 2 * GAP * q(1.753) / PI_LO) < b
    assert 1 + (arc + 2) * q(0.62) * PI_HI * H < q(1.34)
    assert q(1.34) / LOW**3 < q(1.56)


def transport_and_perimeter():
    assert exp_bounds(q(0.6935))[0] > 2
    assert q(0.4) * q(1.387) + q(0.6) * F(4, 13) < q(0.74)
    assert 1 + F(1, 18) - q(0.6) * F(9, 25) < q(0.87)
    # log(a) at the last endpoint and log(a/2).
    assert exp_bounds(q(1.295))[0] > GAP
    assert exp_bounds(q(0.602))[0] > GAP / 2
    cost = q(0.26) * (GAP - 1 - q(1.295)) + q(0.26) * (GAP / 2 - 1 - q(0.602))
    assert 2 * cost > q(0.115) * (GAP - 1) ** 2
    assert F(15, 8) * H < q(0.059)
    assert 2 + 2 * H + 2 * PI_HI**2 / N < q(2.275)
    assert 2 * (1 + H) < q(1.44) ** 2
    assert 1 - q(0.05) / 3 > q(0.98)
    assert 2 * q(0.9527) / (2 + TAU**2 / 2) - q(0.98) * (2 * GAP * H) ** 2 / 12 > q(
        0.932
    )
    assert F(1, 3) / (1 - H**2 / 6) < q(0.335)
    assert PI_HI**2 / 3 - 2 < q(1.136) ** 2
    assert (2 * q(0.335) * H**2 * (1 + DELTA) * q(1.136)) ** 2 * 2 * N < q(0.012) ** 2
    assert (1 + DELTA) / (1 - H**2 / 6) < q(1.048)
    assert q(1.048) * H**2 * N * (GAP + 2) / 3 < q(0.196)


def radial():
    # The two absolutely convergent series. Integrate tail majorants.
    k = 16
    sigma = sum(1 / (1 + 2 * PI_LO**2 * j * j / 27) for j in range(1, k + 1))
    assert sigma + 27 / (2 * PI_LO**2 * k) < q(1.35)
    weight = sum(F(1, j * (1 + 3 * j) ** 2) for j in range(1, k + 1))
    assert weight + F(1, 18 * k * k) < q(0.081)
    assert PI_HI < 6 and PI_HI**2 / (3 * N) < q(0.182) ** 2
    eps = q(0.15)
    assert (1 - 3 * eps) / P < q(0.556)
    assert 2 * eps / P < q(0.304)
    assert (eps + 2 * q(0.081) / (N * eps) + q(5.4) / N + q(0.182) ** 2) / P < q(0.252)
    assert (2 * D_MAX / eps + 3 * TAU**2) / P < q(0.251)
    assert 2 * TAU * q(0.182) / P < q(0.098)


def elimination():
    assert 2 - q(0.251) > q(1.745)
    assert q(1.745) * q(0.115) > q(0.196)
    assert (q(0.098) + q(0.012)) ** 2 < q(0.126) ** 2 * q(0.77)
    assert q(0.932) - q(0.252) == q(0.68)
    assert q(0.98) - q(0.304) == q(0.676)
    assert q(0.556) ** 2 < 4 * q(0.676) * (q(0.68) - q(0.565))
    assert 8 * (F(1, 2) + q(0.059)) < (q(2.242) - q(0.126)) ** 2
    z = q(0.95)
    assert 2 * z * q(1.745) > q(2.242)
    assert q(1.745) * z * z + q(0.565) > q(2.242) * z
    assert z * z < q(0.77) * q(1.1) ** 2
    assert q(0.556) / 2 + q(0.304) / 4 + q(0.252) == q(0.606)
    # Large derivative energy.
    assert 2 * (F(1, 2) + q(0.059)) < q(1.058) ** 2
    assert q(0.303) + q(1.107) ** 2 / (4 * q(0.874)) < q(0.66)
    assert 1 - q(0.251) / 2 > q(0.874)
    assert (1 + DELTA) * F(2, 3) * q(1.56) < q(1.1)
    cut = q(0.013)
    assert D_MAX < q(0.056) ** 2
    assert q(0.66) * q(0.056) + q(1.1) * H**2 / cut < q(0.14)
    # Small derivative energy.
    assert F(1, 2) / (1 - (1 + H) ** 2 / 8) ** 2 < q(0.8)
    assert F(1, 2) / (1 - H**2 / 2) < q(0.501)
    assert q(1.2) ** 2 * H**2 * q(9.1) < q(0.115) ** 2
    assert q(0.8) * q(9.1) - 2 == q(5.28)
    w = q(1.1)
    B = q(0.606) + q(0.251) * w * w + q(0.098) * w
    assert B < q(1.02)
    assert q(0.501) * ((q(5.28) * w * w + q(1.02)) * cut + q(0.115) * w) + q(
        1.44
    ) * w * cut < q(0.14)
    # Final quadratic.
    assert F(1, 3) + F(4, 3) * q(0.14) ** 2 < q(0.36)
    assert 8 * (q(0.36) + q(0.059)) < (q(1.958) - q(0.126)) ** 2
    assert q(1.958) ** 2 < 4 * q(1.745) * q(0.565)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cells = localization()
    geometry()
    transport_and_perimeter()
    radial()
    elimination()
    print(f"Passed {cells} localization cells and the bounds for the 100 cutoff.")
