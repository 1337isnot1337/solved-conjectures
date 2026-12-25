"""Rational scalar checks for the smaller even degree supplement, using Python 3.

This checks the new numeric bounds. It does not replay the source papers'
certificates or the combinatorial argument. It checks the new walk grid.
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
PARAMS = tuple(map(nums, ["960 2.4 .01625 3.417 7.573"]))


def cubic_bound(f, left, right):
    # Maximum Bernstein coefficient of a polynomial of degree at most three.
    s = (right - left) / 3
    a, b, c, d = (f(left + i * s) for i in range(4))
    return max(a, d, (-5*a + 18*b - 9*c + 2*d)/6,
               (-5*d + 18*c - 9*b + 2*a)/6)


def sampling(param):
    n, _, alpha, base, slope = param
    a, cap = nums(".027 .022")

    def bmax(z):
        return min(F("2.022") - z, F("2.554") - 2*z)

    breaks = {F(".532")}
    for b in (cap/a, cap/alpha):
        breaks.update([F("2.022") - b, (F("2.554") - b)/2])
    result = []
    for l, u, q, k, B, T, mu, c, ep, g, xi in ROWS:
        assert c * (4 + 8*a)/n < F(".06")*(B + k*l)**2/2

        def bound(z, b):
            tau = min(a*b, cap)
            H = ((base + slope * (F("1.25")-z+tau))/n - F(".8")*(tau-alpha*b)
                 + F("1.2")*max(alpha*b-tau, 0) + 2/n**2 + F(".001")*tau)
            lower = (1-H+F(".799")*2*z/n)/(1+2/n)
            nu = (z*(F("1.25")-z)+(lower-F(".8")*z)/F("1.6")-F(".35")*z/n)/4
            return (-mu*nu+z*(ep-g*(u-z)+F(".005")*F(".133")*xi)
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
    assert 2*alpha*F(".06")*F("1.25") < F(".01")
    assert ((base+slope*F(".81"))/n+2*max(0, alpha*F("1.54")-cap)
            +2/n**2+F(".001")*cap < F(".017"))
    assert (2 + 2/n)*F(".49") < F(".983")
    assert F("1.133")+F(".054")*F(".117")+F(".00027") < F("1.14")


def exp_lower(x, count=80):
    # Positive Taylor series, with no rounding.
    term = total = F(1)
    for i in range(1, count + 1):
        term *= x/i
        total += term
    return total


def closing():
    ell = F(1, 960)
    d, v, m0, E, h, m = nums(".160 .420 .00042 .0809 .086 .0063")
    assert (F(".314")+F("2.5")*ell)*ell/(2*(v-4*ell)) < m0
    assert d/2+2*m0 < E
    assert (d+2*m0/v)/(2-F(".046")/v) < h
    assert m0 + F(".046")*h + h*h/4 < m
    assert h + 2*ell < F(".0929")
    assert 2*m/(F(".29")-ell) < F(".046")
    assert F(".821")**2/(4*F(".81")) + ell < F(".21")
    assert (F(".821")-F(".81")*F(".71"))*F(".71")+ell < F(".355")-d-4*ell
    assert v-2*ell >= F(".417") and v-2*m0/v > F(".417")
    for H in (0, h):
        for X in nums(".046 .29"):
            assert X*(v-X) > 4*m0+F(".092")*H+ell**2 + (F(".141")+F(".81")*X)*(E-F(".784")*H)

        def margin(b, c, t):
            left = (F(".417")-b)*(F(".417")-c+F(".88")*H)
            right = (2*m0+F(".092")*H+ell**2 +
                     (F(".821")-F(".81")*t)*(E-F(".784")*H))
            return left-right

        r, s = nums(".21 .355")
        assert min(margin(r,0,0), margin(0,r,0)) > 0
        assert F(".417")-r > 2*F(".81")*E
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

    def cover(L):
        return 1+v-(5*m0+F(".092")*h+L)/v

    for L in nums(".067 .143"):
        assert L*cover(L) > E
    for L in nums(".0042 .067"):
        assert F(".821")*cover(L)>1
    assert cover(F(".0042"))>1/F(".725")
def transfer():
    n, a, alpha, base, slope = PARAMS[0]
    r, psi = F(".799"), F("1.998") * F(".97")**2
    b0 = psi/(2-r)
    assert r*b0 > F("1.25")
    assert F(".065")*n == F("62.4")
    assert F(".05")*n - 2 > n/37
    for v in nums("0 3.8"):
        beta = F("3.42") + F("1.02")*v
        A = F("4.21")-F(".794")*beta-F(".79")*max(F("1.598")*beta-F("10.42"), 0)
        K = max(F("10.42")-F("1.598")*beta, 0)/F("1.35")
        assert A > F("-2.6") and K < F("3.68")
        assert A+K+F("1.594")*F("1.2") < F("7.1")
        assert A+F("1.35")*K*F(".9") < 6
        bp = beta-1
        x = a+v+1/n
        assert x/(1-2*x/n) < bp
        assert 1/(1-2*x/n) < F("1.014")
        c = (2+r)*bp-b0
        assert c*(1-base/n)-r*(2*bp-b0)*F("1.25") < F(".794")*bp
        assert c*F(".07") < F("1.5")
        assert base-F(".794")*bp >= F("4.21")-F(".794")*beta
        assert slope-F("1.598")*bp+F("1.25") >= F("10.42")-F("1.598")*beta
    assert alpha*F(".065")*n >= F("1.014")
    assert F("10.42")/F("1.598") < F("6.53")
    assert 1/(1-2*F("5.53")/n) < F("1.0125")
    assert F("7.1")/(2*n) < F(".004")
    assert F(".006")*n > F("2.6")*F("1.594")
    assert F("2.028")*(F(".46")+F("1.54")/F("62.4")) < 1-6/n
    assert F("1.0125")*4/3*F("1.25")*F(".07") < F(".12")
    assert F(".07")+(F("1.5")+F(".12")*F("3.68"))/n < F(".08")
    assert F(".35")*F("2.028")*(1+F("7.5")/n)+F("4.056")/F("62.4") < F(".88")
    assert F(".35")*F("2.028")*F("1.594") < F("1.6")-F(".12")*F("2.4")
    assert factorial(7)/F("62.4")**5 < F(".00002")
    assert 1-2/F("62.4") > F(".967")
    assert F(".12")*r*F(".967")*F(".999") > F(".09")
    assert F("2.028")*F("1.01") < 3*r*F(".967")*F(".999")
    assert 1/(1-2*(a+F("2.9")+1/n)/n) <= F("1.012")
    assert F("1.012")*(F(".8")*F("2.902")*(a+F("1.452"))
                       +F("1.2")*F("5.303")*F(".572")) < 13
    assert 6*2*8*(F("2.9")+2/n)*4 < 1120
    assert exp_lower(F("1.387")) > 4
    assert exp_lower((F(".884")-F(".57")*F("1.387"))*n-13, 200) > 56000*n**9
    assert exp_lower(F(".884")*n) > 4*(2*n**2)**4
    assert exp_lower(F(".001")*n) > 2
    x, y = nums("1.198 .2616")
    assert 4*(F(".065")+F(".02")/n)/(1-2*a/n) < y
    assert F("1.2")-F("1.8")/n > x
    z = (x-y)/(x+y)
    assert 2*x*sum(z**i/i for i in range(1, 42, 2))-x+y > F(".885")


def grid():
    step, A0, L = 500, F("4.21"), F("10.42")
    c, t, gamma, ceiling = F(".065"), F("1.2"), F(".996"), F(".79")
    # All grid quantities below are integers in units of 10**(-10).
    R = 10**10
    A, K = [], []
    for i in range(4*step):
        v=F(i+1,step)
        b=F("3.42")+F("1.02")*v
        x=A0-F(".794")*b-ceiling*max(F("1.598")*b-L,0)
        y=max(L-F("1.598")*b,0)/F("1.35")
        A.append(int(x*R//1))
        K.append(int(y*R//1))

    def seq(mult, target):
        zs=[int(c*R)]
        for i in range(4*step):
            s=zs[max(0,i-1)]
            inc=mult*(s*(A[i]+1594*s//1000)-R**2//50000)//(step*R**2)
            assert inc > 0
            zs.append(zs[-1]+inc)
            if zs[-1] >= int(target*R):
                return zs
        return None

    un = seq(R,100)
    base = seq(int(R*gamma),t)
    assert un[-1]>=100*R and base[-1]>=int(t*R)
    maximum = 0
    cont=int(R*gamma)
    target_t=int(t*R)
    # Delay the control to each possible grid index before the crossing.
    for i in range(len(base)-1):
        last=base[max(i-1,0)]
        curr=base[i]
        for j in range(i,4*step):
            inc=cont*curr*(A[j]+K[j]+1594*last//1000-31*R//100000)//(step*R**2)
            assert inc>0
            last,curr=curr,curr+inc
            if curr>=target_t:
                maximum=max(maximum,j-i+1)
                break
        else:
            raise AssertionError('no crossing')
    assert len(un)-1 <= 1875 and len(base)-1 <= 1450 and maximum <= 284
    return len(un)-1, len(base)-1, maximum


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    closing()
    transfer()
    sampling(PARAMS[0])
    print("Grid indices:", grid())
