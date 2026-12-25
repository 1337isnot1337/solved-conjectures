"""Rational scalar checks for the large odd degrees supplement, using Python 3.

This checks the new numeric bounds. It does not replay the source papers'
certificates, their fixed-grid walk calculation or the combinatorial argument.
"""

from fractions import Fraction as F


def nums(s):
    return tuple(map(F, s.split()))


ROWS = tuple(map(nums, [
    ".49 .865 .785 .24 .92 0 .01 6.5 -.0085840402 .01 0",
    ".865 1.03 .95 .545 .599 .31 .008 5.1 -.0034109793 .0056 0",
    "1.03 1.14 1.08 .545 .599 .385 .008 5.1 -.002853072 .0056 0",
    "1.14 1.2 1.17 .56 .55 .24 .008 5.1 -.0025482423 .0056 .12",
    "1.2 1.25 1.22 .56 .55 .21 .008 5.1 -.0036 .006 .43",
]))
PARAMS = tuple(map(nums, ["1100 3.4 .0142 4.203 9.175", "1100 3.4 .0142 4.203 8.10"]))


def cubic_bound(f, left, right):
    # Maximum Bernstein coefficient of a polynomial of degree at most three.
    s = (right - left) / 3
    a, b, c, d = (f(left + i * s) for i in range(4))
    return max(a, d, (-5*a + 18*b - 9*c + 2*d)/6,
               (-5*d + 18*c - 9*b + 2*a)/6)


def sampling(param):
    n, _, alpha, base, slope = param
    dense = slope<9
    a, cap = nums(".027 .021")

    def bmax(z):
        return min(F("2.021") - z, F("2.552") - 2*z)

    breaks = {F(".531")}
    for b in (cap/a, cap/alpha):
        breaks.update([F("2.021") - b, (F("2.552") - b)/2])
    result = []
    for l, u, q, k, B, T, mu, c, ep, g, xi in ROWS:
        if dense:
            low = max(l, F('1.14'))
        else:
            low, u0 = l, min(u, F('1.161'))
        high = u if dense else u0
        if low >= high:
            continue
        assert c * (4 + 8*a)/n < F(".06")*(B + k*l)**2/2

        def bound(z, b):
            tau = min(a*b, cap)
            H = ((base + slope * (F("1.25")-z+tau))/n - F(".8")*(tau-alpha*b)
                 + F("1.2")*max(alpha*b-tau, 0) + 2/n**2 + F(".001")*tau)
            c0 = 3 if dense else 2
            lower = (1-H+F(".799")*c0*z/n)/(1+c0/n)
            nu = (z*(F("1.25")-z)+(lower-F(".8")*z)/F("1.6")-F(".35")*z/n)/4
            return (-mu*nu+z*(ep-g*(u-z)+F(".001")*F(".133")*xi)
                    -(u-z)*(B**2*(z-q)**2/(2*q**2*u)+z*T*(z-l))
                    +c*((14*z+32*tau)/n**2+2*tau**2)+(B+k*z)**2*H/2)

        pts = sorted([low, high]+[x for x in breaks if low < x < high])
        for low, high in zip(pts, pts[1:]):
            for bfun in (lambda z: 0, bmax, lambda z: min(cap/a, bmax(z))):
                for i in range(16):
                    lo = low + (high-low)*i/16
                    hi = low + (high-low)*(i+1)/16
                    result.append(cubic_bound(lambda z: bound(z, bfun(z)), lo, hi))
    assert max(result) < 0, (n, float(max(result)))
    print("Sampling: dense =", dense, "maximum Bernstein coefficient", float(max(result)))
    assert ((2 + 2/n)*F(".46") + 4*alpha
            < 1-(base+slope*F("1.25"))/n)
    assert 2*alpha*F(".06")*F("1.25") < F(".01")
    assert ((base+slope*F(".81"))/n+2*max(0, alpha*F("1.54")-cap)
            +2/n**2+F(".001")*cap < F(".017"))
    assert (2 + 2/n)*F(".49") < F(".983")
    assert F("1.133")+F(".054")*F(".117")+F(".00027") < F("1.14")


def transfer():
    n, r = F(1100), F(".799")
    for _, a, alpha, base, slope in PARAMS:
        dense = slope < 9
        if dense:
            psi, intercept = F("3.4")*F("1.02")**2, F("2.35")
        else:
            psi, intercept = F("1.998")*F(".97")**2, F("1.25")
        assert psi < (F("3.54") if dense else 2)
        b = psi/(2-r)
        assert r*b > intercept
        assert b < (3 if dense else 2)
        for v in nums("0 3.8"):
            beta = F("3.42")+F("1.02")*v
            bp = beta + F(".003")
            x = a+v+1/n
            assert x/(1-2*x/n) < bp
            assert 1/(1-2*x/n) < F("1.014")
            c = (2+r)*bp-b
            assert c*(1-base/n)-r*(2*bp-b)*F("1.25") < F(".794")*bp
            assert c*F(".07") < F("1.5")
            assert base-F(".794")*bp >= F("4.2")-F(".794")*beta
            assert slope-F("1.598")*bp+intercept >= F("10.42")-F("1.598")*beta
        assert alpha*F(".065")*n > F("1.014")
    assert F("10.42")/F("1.598") < F("6.53")
    assert 1/(1-2*F("6.53")/n) < F("1.0125")
    assert F("2.028")*(F(".468")+F("1.532")/F("71.5")) < 1-F(6, 1100)
    assert F(".35")*F("2.028")*(1+F("7.5")/n)+F("4.056")/F("71.5") < F(".88")
    assert F(".35")*F("2.028")*F("1.594") < F("1.598")-F(".12")*F("2.397")
    assert F("2.028")*F("1.01") < 3*r*F(".972")*F(".999")
    assert F("1.16") < F(".98")*(F(".55")+F(".56")*F("1.14"))
    assert F(".005")*n >= F("3.4")


def closing():
    ell = F(1, 1100)
    d, v, m0, E, h, m = nums(".168 .416 .00036 .0848 .090 .00655")
    assert (F(".318")+F("2.5")*ell)*ell/(2*(v-4*ell)) < m0
    assert d/2+2*m0 < E
    assert d/2-d*d/2+2*d*(d-F(".16"))+2*m0 < F(".074")
    assert (d+2*m0/v)/(2-F(".046")/v) < h
    assert m0 + F(".046")*h + h*h/4 < m
    assert h + 2*ell < F(".0929")
    assert 2*m/(F(".29")-ell) < F(".046")
    assert F(".821")**2/(4*F(".81")) + ell < F(".21")
    assert (F(".821")-F(".81")*F(".71"))*F(".71")+ell < F(".355")-d-4*ell
    assert v-2*ell >= F(".414") and v-2*m0/v > F(".414")
    for H in (0, h):
        for X in nums(".046 .29"):
            for c0, bound in ((F(".1406"), E), (F(".148"), F(".074"))):
                assert X*(v-X) > (4*m0+F(".092")*H+ell**2
                                  +(c0+F(".81")*X)*(bound-F(".784")*H))

        def margin(b, c, t):
            left = (F(".414")-b)*(F(".414")-c+F(".88")*H)
            right = (2*m0+F(".092")*H+ell**2 +
                     (F(".821")-F(".81")*t)*(E-F(".784")*H))
            return left-right

        r, s = nums(".21 .355")
        assert min(margin(r,0,0), margin(0,r,0)) > 0
        assert F(".414")-r > 2*F(".81")*E
        assert margin(r,r,3*r) > 0
        assert max(-margin(b,0,2*b) for b in (r,s)) < 0
        assert cubic_bound(lambda b: -margin(b,b,3*b), r, F(1,3)) < 0
        assert cubic_bound(lambda b: -margin(b,1-2*b,1), F(1,3), s) < 0

    f = F("1.25")-ell/2
    assert d+F(".046")+4*ell < F(".221")
    assert 1+F(".216")+F(".216")*h < f
    assert 1+d+6*ell+F(".821")*E+ell**2 < f
    assert 1+F(".221")+F(".216")*h+F(".005") < f
    assert 1+F(".16")+2*ell+E < f
    assert 1+d+2*ell+F(".074") < f
    assert 4*F(".216")+2*m+E < f
    assert f-2*m-E-2*F(".216") > F(".6")+h
    assert E/F(".6") < F(".143")

    def cover(L, height=h):
        return 1+v-(5*m0+F(".092")*height+L+ell/2)/v

    assert cover(F(".143")) > 1
    for L in nums(".074 .143"):
        assert L*cover(L) > E
    for L in nums(".0042 .074"):
        assert F(".821")*L*cover(L, (E-L)/F(".784")) > L+ell/2
    assert cover(F(".0042")) > 1/F(".725")
    assert F(".0042")+ell/2 < F(".00473")
    assert F(".0042")+2*ell < F(".0064")

    e = F(1, 1100)
    assert F(".355")-F(".17")-4*e > F(".18")
    assert F(".725")*F(".70")*F(".30")+F(".036")*F(".70")+e < F(".18")
    assert (1+h/F(".415"))/F(".036") < 34
    assert F(".5")-19*e/(2*F(".415")) > F(".475")
    assert 17*e/F(".475")**2 < F(".08")
    assert F("1.5")-(14*e+F(".00473"))/F(".475") > 1/F(".69")
    assert 17*e/F(".475")+3*F(".1368") < F(".221")+F(".35")
    table = [
        (F(".475"), 17*e, e, F(".00473"), *nums(".34 .10 .30")),
        (F(".498"), F("1.8")*e, F(".149")*e, F("1.8")*e, *nums(".40 .01 .39")),
    ]
    for a, E0, upper, T, s, th, pair in table:
        assert (a-s-F(".05"))*(a-s) > 2*upper+T
        for b in (F(1, 3), F(".40")):
            assert (a-b-F(".05"))*(a-1+2*b) > 2*upper+T
        assert s-upper/F(".05") >= pair
        assert F(".20")+upper/a < F(".203")
        for x in nums(".046 .203"):
            den = x*(a-x)-4*upper-T
            assert den > 0
            assert E0/a + (1-a+2*x)*upper/den < th
    assert F(".35")-40*e > F(".30")
    assert 40*F(".149")*e < F(".007")
    assert F(".5")-e/2 > F(".499")
    assert e+F(".1368") < F(".138")
    assert F("1.69")*e < (F(".499")-F(".138")-F(".297"))**2
    assert F(".5")-3*e/2 > F(".498")
    assert F("1.5")-(F(".9")*e+F("5.5")*F(".149")*e+F(".00473"))/F(".498") > 1/F(".676")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    transfer()
    closing()
    for params in PARAMS:
        sampling(params)
    print("Scalar checks passed.")
