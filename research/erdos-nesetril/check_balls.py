"""Rational scalar checks for the local growth supplement, using Python 3.

This checks the new numeric bounds. It does not replay the source papers'
certificates or the combinatorial argument.
"""

from fractions import Fraction as F
from math import factorial


def nums(s):
    return tuple(map(F, s.split()))


ROWS = tuple(map(nums, [
    ".49 .865 .785 .24 .92 0 .01 6.5 -.0085840402 .01 0",
    ".865 1.03 .95 .545 .599 .31 .008 5.1 -.0034109793 .0056 0",
    "1.03 1.14 1.08 .545 .599 .385 .008 5.1 -.002853072 .0056 0",
    "1.14 1.2 1.17 .56 .55 .24 .008 5.1 -.0025482423 .0056 .12",
    "1.2 1.25 1.22 .56 .55 .21 .008 5.1 -.0036 .006 .43",
]))
PARAMS = tuple(map(nums, ["850 2.2 .0093 3.02 5.82", "1050 3.2 .0075 3.82 7.42"]))


def cubic_bound(f, left, right):
    # Maximum Bernstein coefficient of a polynomial of degree at most three.
    s = (right - left) / 3
    a, b, c, d = (f(left + i * s) for i in range(4))
    return max(a, d, (-5*a + 18*b - 9*c + 2*d)/6,
               (-5*d + 18*c - 9*b + 2*a)/6)


def sampling(param):
    n, _, alpha, base, slope = param
    a, cap = nums(".027 .021")

    def bmax(z):
        return min(F("2.021") - z, F("2.552") - 2*z)

    breaks = {F(".531")}
    for b in (cap/a, cap/alpha):
        breaks.update([F("2.021") - b, (F("2.552") - b)/2])
    result = []
    for l, u, q, k, B, T, mu, c, ep, g, xi in ROWS:
        assert c * (4 + 8*a)/n < F(".08")*(B + k*l)**2/2

        def bound(z, b):
            tau = min(a*b, cap)
            H = ((base + slope * (F("1.25")-z+tau))/n - F(".8")*(tau-alpha*b)
                 + F("1.2")*max(alpha*b-tau, 0) + 2/n**2 + F(".001")*tau)
            nu = (z*(F("1.25")-z)+(1-H-F(".8")*z-2*z/n)/F("1.6")-F(".35")*z/n)/4
            return (-mu*nu+z*(ep-g*(u-z)+F(".006")*F(".133")*xi)
                    -(u-z)*(B**2*(z-q)**2/(2*q**2*u)+z*T*(z-l))
                    +c*((14*z+32*tau)/n**2+2*tau**2)+(B+k*z)**2*H/2)

        pts = sorted([l, u]+[x for x in breaks if l < x < u])
        for low, high in zip(pts, pts[1:]):
            for bfun in (lambda z: 0, bmax, lambda z: min(cap/a, bmax(z))):
                for i in range(16):
                    lo = low + (high-low)*i/16
                    hi = low + (high-low)*(i+1)/16
                    result.append(cubic_bound(lambda z: bound(z, bfun(z)), lo, hi))
    assert max(result) < 0, (n, float(max(result)))
    print("Sampling: n =", n, "maximum Bernstein coefficient", float(max(result)))
    assert ((2 + 2/n)*F(".46") + 4*alpha
            < 1-(base+slope*F("1.25"))/n)
    assert 2*alpha*F(".08")*F("1.25") < F(".01")
    assert ((base+slope*F(".81"))/n+2*max(0, alpha*F("1.54")-cap)
            +2/n**2+F(".001")*cap < F(".017"))
    assert (2 + 2/n)*F(".49") < F(".983")
    assert F("1.133")+F(".054")*F(".117")+F(".00027") < F("1.14")



def rate(v):
    return F("1.20")-F(".83")*v-F(".8")*max(F("1.65")*v-F("3.16"), 0)


def walk():
    assert rate(F("3.1")) > -3
    previous = now = F(".13")
    for i in range(580):
        v = F(i+1, 200)
        derivative = previous*(rate(v)+F("1.58")*previous)-F(".00002")
        assert derivative > 0
        step = F((derivative*10**12)//200, 10**12)
        assert step > 0
        previous, now = now, now+step
        if i == 380:
            assert now >= F('1.1')
        if now >= 100:
            print("Walk reached 100 by cell", i+1)
            break
    assert now >= 100
    assert F(381, 200) + F(4, 850) < 2
    assert -3 + F("1.58")*100 - F(".00002")/100 > F("1.54")*100
    assert F("1.54")/(1+2*F("1.54")) > F(".37")
    assert F("2.9")+F(2, 850)+F(1, 37) < F("3.1")


def transfer():
    r = F(".799")
    b = F("1.5")*F(".97")**2/(2-r)
    assert r*b > F(".935")
    assert (2+r)-2*r*F("1.25") < F(".802")
    for n, a, alpha, base, slope in PARAMS:
        for v in nums("0 3.1"):
            beta = a+F(".04")+F("1.03")*v
            x = a+v+1/n
            assert 1/(1-2*x/n) < F("1.02")
            assert x/(1-2*x/n) < beta
            assert ((2+r)*beta-b)*F(".09") < F("1.6")
            assert base-F(".802")*beta >= F("1.20")-F(".83")*v
            assert F("1.598")*beta-F(".935")-slope <= F("1.65")*v-F("3.16")
        assert alpha*F(".13")*n > F("1.02")
        assert 4*(F(".13")+F(".01")/n)/(1-2*a/n) < F(".524")
        assert F("1.1")-2/n >= F("1.097")
    assert F("2.04")*(F(".45")+F("1.55")/F("97.5")) < F(".98")
    assert 1-F("1.2")/850 > F(".98")
    assert F(".018")*850 > 3*F("1.58")
    assert F(".09")+F("1.6")/850 < F(".10")
    assert F(".35")*F("2.04")*(1+F("1.2")/850)+F("4.08")/F("97.5") < F(".86")
    assert F(".35")*F("2.04")*F("1.58") < F("1.598")-F(".14")*F("2.397")
    assert factorial(7)/F("97.5")**5 < F(".00002")
    assert 1-2/F("97.5") > F(".979")
    assert F(".14")*r*F(".979")*F(".999") > F(".10")
    assert F("2.04") < 3*r*F(".979")*F(".999")
    x, y = nums("1.097 .524")
    z = (x-y)/(x+y)
    assert 2*x*sum(z**i/i for i in range(1, 42, 2))-x+y > F(".236")



def exp_lower(x, terms=180):
    term = total = F(1)
    for i in range(1, terms+1):
        term *= x/i
        total += term
    return total


def error():
    n = F(850)
    assert F("2.04")*2*(F("3.2")+1+1/n) < 18
    assert 12*(2+1/n) < 25
    assert exp_lower(F(".055")*n-18) > 2500*n**3
    assert exp_lower(F(".235")*n) > 4*(2*n**2)**4
    assert exp_lower(F(".001")*n) > 2


def row_bound():
    n = F(850)
    assert 2*n*(2*n+2) < F("4.005")*n**2
    assert F(".75")+F(".5")/n < F(".751")
    for k in (F(26), F(".11")*n):
        assert F(".1245")-F("1.249")/k >= k/n
    for t in nums(".11 .5"):
        assert (2+4*t)/(t*(1-t)) <= 25
    for l, u, q, k, B, T, mu, c, ep, g, xi in ROWS:
        b = F("8.01")/l
        h = mu*n/2
        err = h*(50+b)/n**2+(c-h)*(1/n+b/n**2)
        assert h<c and ep+err+xi*F(".006")*F(".133") < 0
    z = F("1.2495")
    b = F("8.01")/z
    assert z/(F("1.2505")+(1/n+b/n**2)/2) > 1-F(".0013")
    assert F("3.4")*(50+b)/n**2+F("1.7")*(1/n+b/n**2) < F(".00232")
    assert -F(".0036")+F(".00232")+F(".625")*F(".0013")+F(".43")*F(".006")*F(".133") < 0


def closing():
    ell = F(1, 850)
    d, v, m0, E, h, m = nums(".158 .421 .00052 .0801 .085 .0063")
    assert (F(".313")+F("2.5")*ell)*ell/(2*(v-4*ell)) < m0
    assert d/2+2*m0 < E
    assert (d+2*m0/v)/(2-F(".046")/v) < h
    assert m0 + F(".046")*h + h*h/4 < m
    assert h + 2*ell < F(".0929")
    assert 2*m/(F(".29")-ell) < F(".046")
    assert F(".821")**2/(4*F(".81")) + ell < F(".21")
    assert (F(".821")-F(".81")*F(".71"))*F(".71")+ell < F(".355")-d-4*ell
    assert v-2*ell >= F(".418") and v-2*m0/v > F(".418")
    for H in (0, h):
        for X in nums(".046 .29"):
            assert X*(v-X) > 4*m0+F(".092")*H+ell**2 + (F(".14")+F(".81")*X)*(E-F(".784")*H)

        def margin(b, c, t):
            left = (F(".418")-b)*(F(".418")-c+F(".88")*H)
            right = (2*m0+F(".092")*H+ell**2 +
                     (F(".821")-F(".81")*t)*(E-F(".784")*H))
            return left-right

        r, s = nums(".21 .355")
        assert min(margin(r,0,0), margin(0,r,0)) > 0
        assert F(".418")-r > 2*F(".81")*E
        assert margin(r,r,3*r) > 0
        assert max(-margin(b,0,2*b) for b in (r,s)) < 0
        assert cubic_bound(lambda b: -margin(b,b,3*b), r, F(1,3)) < 0
        assert cubic_bound(lambda b: -margin(b,1-2*b,1), F(1,3), s) < 0

    f = F("1.25")-ell/2
    assert d+F(".046")+4*ell < F(".221")
    assert 1+F(".216")+F(".216")*h < f
    assert 1+d+6*ell+F(".821")*E+ell**2 < f
    assert 1+F(".221")+F(".216")*h+F(".005") < f
    assert 1+d+2*ell+E < f
    assert 4*F(".216")+2*m+E < f
    assert f-2*m-E-2*F(".216") > F(".6")+h
    assert E/F(".6") < F(".143")

    ell = F(1, 1050)

    def cover(L):
        return 1+v-(5*m0+F(".092")*h+L+ell/2)/v

    for L in nums(".067 .143"):
        assert L*cover(L) > E
    for L in nums(".0042 .067"):
        assert F(".821")*L*cover(L) > L+ell/2
    assert cover(F(".0042")) > 1/F(".725")
    assert F(".0042")+ell/2 < F(".00473")
    assert F(".0042")+2*ell < F(".0064")

    # The even case has closed by this stage.
    e = F(1, 1050)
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
    walk()
    transfer()
    error()
    row_bound()
    closing()
    for params in PARAMS:
        sampling(params)
    print("Scalar checks passed.")
