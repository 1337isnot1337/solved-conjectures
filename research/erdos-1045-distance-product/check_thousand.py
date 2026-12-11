"""Exact arithmetic checks for thousand.md and radial-pairs.md."""

from fractions import Fraction as F


def q(s):
    return F(str(s))


def check_resolvent():
    rows = [(0, .15, 1), (.15, .20, .72), (.20, .24, .59), (.24, .28125, .48)]
    for l, r, b in rows:
        p, a, bound = map(q, (l, r, b))
        # (1-sqrt(8p^3))^2 <= bound*(1-p^2)
        x = 1 + 8 * p**3 - bound * (1 - p**2)
        assert x <= 0 or x*x <= 32 * p**3
        t = (1 - a) / (1 + a)
        psi_lower = a - 1 + 2 * sum(t**k / k for k in range(1, 16, 2))
        assert psi_lower > bound
    assert q(rows[-1][1]) == F(9, 32)
    assert sum(F(1, j*(1+2*j)**2) for j in range(1, 5)) + F(1, 128) < q(.17)

    p = F(355, 113)
    n, tau = 1000, q(.38)
    assert tau**2 * q(1.387) < q(.448)**2
    assert p**2 / (2*n) < q(.071)**2
    assert q(.17) * tau**2 < q(.02455)
    assert 2 * q(.448) * q(.071) < q(.064)
    assert q(.064)**2 < 4 * q(.022) * q(.047)
    factor = F(n, n - 1)
    assert factor * q(.4) < q(.402)
    for d, jd, ja in [
        (q(.0086), q(.02455), tau**2),
        (q(.001), q(.071)**2 + q(.022), q(.448)**2 + q(.047)),
    ]:
        assert factor * (q(.2) + q(17.7)/n + jd) < q(.25)
        assert factor * (10*d + tau**2 + ja) < q(.41)


def check_geometry():
    n, p = 1000, F(355, 113)
    h = p/n
    v = q(.031623)
    assert v*v*n > 1
    assert (2 + F(1, n) + v)**2 + 2 + F(1, n) < q(6.2)
    assert F(9, 8)*q(6.2) == q(6.975)
    assert q(6.975)/9 == q(.775)
    assert q(3.1)/n < q(.056)**2
    assert F(3, 2)*p*q(1.056)*q(6.975)/n < q(.327)**3
    assert q(3.1) < q(1.761)**2 and q(2.461)*v < q(.078)
    low = q(.922)
    assert 1 - q(.082) + q(.082)**2/2 < low*(1-h*h/2)
    assert (q(.327) + q(.7)*v)/low < q(.38)
    assert (q(6.975) + q(.245))/low**2 < q(8.6)
    t = q(.165)/4
    assert (14/low)**7 < n**6 * (t-t**3/6)**7
    assert (1+1/low**2)/2 < q(1.09)
    assert q(3.1) + q(1.09)*(q(1.02)+q(.078)/low*q(7.22)) + p*p/n < 5
    assert 2*(5*v+q(.165)/3*3) < q(.7)
    assert 2 + 2*h + 2*p*p/n < q(2.03)
    assert low*(1-h*h/2) > q(.921)
    assert (1-q(.082)/3)/2 > q(.48)
    assert h**4*2*n*q(1.078)**2*p**2/3 < q(.001)**2
    assert q(1.078)/(1-h*h/6) < q(1.079)
    assert 2*q(1.079)*p/3*(q(.165)/2+2*h) < q(.204)
    assert 2*q(.921)/(2+q(.38)**2/2)-q(.96)*q(.165)**2/12-q(.001) > q(.88)


def check_elimination():
    h = F(355, 113000)
    assert q(.402)*F(3, 4)+q(.25) < q(.552)
    assert q(.88)-q(.25) == q(.63)
    assert q(.96)-q(.402) == q(.558)
    assert 2-q(.21)-q(.41) == q(1.38)
    assert 1+2*h < q(1.004)**2
    assert 2*q(1.004) < q(1.38)*q(1.5)
    assert q(1.078)/6*4*F(355, 113)*(q(.165)+4*h) < q(.41)
    assert q(1.078)*2/3 < q(.72)
    assert 1 - q(.41) - q(.41)/2 == q(.385)
    assert q(.276) + q(1.004)**2 / (4*q(.385)) < q(.931)
    assert q(.093)**2 > q(.0086) and q(.000316)**2 < F(1, 10**7)
    assert q(.931)*q(.093) + q(.72)*h**2/q(.000316) < q(.11)
    assert F(1, 2)/(1-(1+h)**2/8)**2 < q(.8)
    assert q(.4)*q(8.12) < q(3.25) and q(.6)*h*3 < q(.006)
    assert F(1, 2)/(1-h*h/2) < q(.501)
    z, d = q(1.5), q(.000317)
    assert d*d > F(1, 10**7)
    assert q(.501)*((q(4.91)*z**2+q(.552))*d+q(.012)*z)+2*z*d < q(.02)
    x = q(.35)
    assert F(1, 3)+F(4, 3)*q(.11)**2 <= x
    assert 2*q(.558)*x < q(.402)
    assert q(.63)+q(.558)*x*x-q(.402)*x > q(.55)
    assert 2*(x+h)/q(1.38) < q(.512)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_resolvent()
    check_geometry()
    check_elimination()
    print("All rational checks for the 1,000 cutoff passed.")
