"""Rational bounds for the shifted pair kernels and the resulting sixth moment."""
from fractions import Fraction as Q


def cosh(e):
    return (e + 1/e)/2


def sinh(e):
    return (e - 1/e)/2


def enclose_kernel(r):
    # The shift is 3 log r, so k^3 = cosh(3 log r)^(-2).
    cube = 1/cosh(r**3)**2
    lo, hi = Q(0), Q(1)
    for _ in range(60):
        mid = (lo + hi)/2
        if mid**3 <= cube:
            lo = mid
        else:
            hi = mid
    assert lo**3 <= cube < hi**3
    v_lo, v_hi = cosh(r**2) - hi, cosh(r**2) - lo
    slope = sinh(r**3)*sinh(r**5)/3
    assert 0 < v_lo < v_hi < slope
    return lo, hi, v_lo, v_hi, slope - v_hi, slope - v_lo


def check():
    ks, Ks, vs, Vs, _, _ = enclose_kernel(Q(13, 11))
    kt, Kt, vt, Vt, ct, Ct = enclose_kernel(Q(3, 2))
    a_lo, a_hi = vt/Vs, Vt/vs
    factor = Q(2, 3)*Q(5, 3)*Q(8, 3)*Q(11, 3)/8
    assert factor == Q(110, 81)
    lower = factor*(kt - 1 + a_lo*(1 - Ks))/Ct
    upper = factor*(1 - kt + a_hi*(1 + Ks))/ct
    gain, loss = Q(66, 1000), Q(112, 10)
    assert lower > gain and upper < loss

    # f(c) = c^2 + 64 c^3/(p c - q).
    p = 16 + 8100*(Q(1791, 10000) + loss/2)
    q = 8100*(gain + loss)
    d = 2*p - q
    assert p > 0 and d > 0
    assert 4 + 64*(12*d - 8*p)/d**2 > 0
    kappa = Q(42134, 10000)
    assert 4 + 512/d > kappa
    assert 5*kappa < 24
    gap = 108 - (24 - kappa)**2/4
    assert gap == Q(1012261511, 100000000) > 108*Q(937, 10000)
    assert 36 + 6*kappa == Q(612804, 10000)
    print("gain >", gain, "loss <", loss, "kappa =", kappa, "tail =", gap)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()
