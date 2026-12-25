"""Rational scalar checks for the joint family supplement, using Python 3.

This checks the new numeric bounds. It does not replay the source papers'
certificates or the combinatorial argument. It checks the two walk grids.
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
PARAMS = tuple(map(nums, [
    "900 2.4 .01734 3.417 7.573",
    "1050 3.2 .01386 3.999 10.644",
    "1050 3.2 .01386 3.999 9.674",
]))


def cubic_bound(f, left, right):
    # Maximum Bernstein coefficient of a polynomial of degree at most three.
    s = (right - left) / 3
    a, b, c, d = (f(left + i * s) for i in range(4))
    return max(a, d, (-5*a + 18*b - 9*c + 2*d)/6,
               (-5*d + 18*c - 9*b + 2*a)/6)


def sampling(param):
    n, _, alpha, base, slope = param
    odd, dense = n == 1050, slope == F("9.674")
    delta = F(".001") if odd else F(".002")
    cuts = nums(".90 .710")
    a, cap = nums(".027 .024")

    def bmax(z):
        return min(F("2.024") - z, F("2.558") - 2*z)

    breaks = {F(".534"), F(".59")}
    for b in (cap/a, cap/alpha, *cuts):
        breaks.update([F("2.024") - b, (F("2.558") - b)/2])
    result = []
    for row, (l, u, q, k, B, T, mu, c, ep, g, xi) in enumerate(ROWS):
        low = max(l, F("1.125")) if dense else l
        high = min(u, F("1.1321")) if odd and not dense else u
        if low >= high:
            continue
        if dense:
            assert (B+k*low)*F(".98") > F("1.16")
        assert c*(4+8*a)/n < F(".06")*(B + k*l)**2/2

        def bound(z, b, theta):
            tau = min(a*b, cap)
            H = ((base + slope * (F("1.25")-z+tau))/n - F(".8")*(tau-alpha*b)
                 + F("1.2")*max(alpha*b-tau, 0) + 2/n**2 + F(".001")*tau)
            c0 = 3 if dense else 2
            lower = (1-H+F(".799")*c0*z/n)/(1+c0/n)
            nu = (z*(F("1.25")-z)+(lower-F(".8")*z)/F("1.6")-F(".35")*z/n)/4
            L = B+k*z
            gain = F(0)
            if theta:
                k0 = 1 if row == 0 else F(".99")
                tax = 0 if row == 0 else F(".68")*theta
                adj = L-k0*(F("2.5")-z+tau-b+2/n)
                assert 0 <= adj <= L and z-tau > F(".5") and mu >= tax
                gain = 2*theta*(z-tau-F(".5"))*adj-z*theta**2-tax*nu
            return (-mu*nu+z*(ep-g*(u-z)+delta*F(".133")*xi)
                    -(u-z)*(B**2*(z-q)**2/(2*q**2*u)+z*T*(z-l))
                    +c*((2*z+8*tau)/n**2+2*tau**2)+L**2*H/2-gain)

        pts = sorted([low, high]+[x for x in breaks if low < x < high])
        for low, high in zip(pts, pts[1:]):
            use = not odd and (row == 1 or (row == 0 and low >= F(".59")))
            mid = (low+high)/2
            t = F(".03") if row == 0 else F(".01175")
            ends = []
            for bf in (lambda z: 0, bmax, lambda z: min(cap/a, bmax(z))):
                ends.append((bf, t if use and bf(mid) > cuts[row] else 0))
            if use and bmax(mid) > cuts[row]:
                # Test the cut with and without the retained square.
                ends.extend((lambda z: cuts[row], r) for r in (0, t))
            for bfun, theta in ends:
                for i in range(16):
                    lo = low + (high-low)*i/16
                    hi = low + (high-low)*(i+1)/16
                    result.append(cubic_bound(lambda z: bound(z, bfun(z), theta), lo, hi))
    assert max(result) < 0, (n, float(max(result)))
    print("Sampling: n =", n, "dense =", dense, "maximum Bernstein coefficient", float(max(result)))
    assert ((2 + 2/n)*F(".46") + 2*alpha*F("1.54")
            < 1-(base+slope*F("1.25"))/n)
    assert 2*alpha*F(".06")*F("1.25") < F(".01")
    assert ((base+slope*F(".814"))/n+2*max(0, alpha*F("1.54")-cap)
            +2/n**2+F(".001")*cap < F(".017"))
    assert (2 + 2/n)*F(".49") < F(".983")
    assert F("1.125")+F(".054")*F(".125")+F(".00027") < F("1.1321")
    assert F("1.133")+F(".054")*F(".117")+F(".00027") < F("1.14")


def exp_lower(x, count=80):
    # Positive Taylor series, with no rounding.
    term = total = F(1)
    for i in range(1, count + 1):
        term *= x/i
        total += term
    return total


def closing(odd):
    ell = F(1, 1050 if odd else 900)
    if odd:
        d, v, m0, E, h, m, blue, E2, cut = nums(".168 .416 .00038 .0848 .090 .00655 .318 .074 .148")
    else:
        d, v, m0, E, h, m, blue, E2, cut = nums(".166 .417 .00044 .0839 .089 .00652 .317 .073 .146")
    assert (blue+F("2.5")*ell)*ell/(2*(v-4*ell)) < m0
    assert d/2+2*m0 < E
    assert d/2-d*d/2+2*d*(d-F(".16"))+2*m0 < E2
    assert (d+2*m0/v)/(2-F(".046")/v) < h
    assert m0 + F(".046")*h + h*h/4 < m
    assert h + 2*ell < F(".0929")
    assert 2*m/(F(".29")-ell) < F(".046")
    assert F(".821")**2/(4*F(".81")) + ell < F(".21")
    assert (F(".821")-F(".81")*F(".71"))*F(".71")+ell < F(".355")-d-4*ell
    assert v-2*ell >= F(".414") and v-2*m0/v > F(".414")
    for H in (0, h):
        for X in nums(".046 .29"):
            for c0, bound in ((F(".1406"), E), (cut, E2)):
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
    assert 1+d+2*ell+E2 < f
    assert 4*F(".216")+2*m+E < f
    assert f-2*m-E-2*F(".216") > F(".6")+h
    assert E/F(".6") < F(".143")

    if not odd:
        def even_cover(L):
            return 1+v-(5*m0+F(".092")*h+L)/v
        for L in nums(".071 .143"):
            assert L*even_cover(L) > E
        assert F(".821")*even_cover(F(".071")) > 1
        return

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


def walk_constants(odd):
    if odd:
        return nums("4.156 12.21 .07 1.1 1.352 .426")
    return nums("4.21 10.42 .065 1.2 1.35 .57")


def transfer(param):
    n, a, alpha, base, slope = param
    odd, dense = n == 1050, slope == F("9.674")
    A0, L, start, t, scale, limit = walk_constants(odd)
    if odd:
        cap, direct, shift = nums("8.2 7.6 .198")
        prob, err, x, y, power = nums(".6758 .04 1.098 .2819 15")
    else:
        cap, direct, shift = nums("7.1 6 1")
        prob, err, x, y, power = nums(".885 .02 1.198 .2615 13")
    if dense:
        co, cutoff, target = nums("3.21 .98 2.22")
        p, s = nums("1.119 .0035")
        assert F("1.125")-2/n-s > p
        assert 3/(1-2/(n*p)-2*s/p**2) < F("3.04")
        assert (p-1-F("3.04")/n)**2 > F("3.04")*s
        assert n*s > co
    else:
        co, cutoff, target = nums("1.998 1.03 1.25")
    r = F(".799")
    b0 = co*(2-cutoff)**2/(2-r)
    assert r*b0 > target and b0 < (3 if dense else 2)
    assert start*n >= F("58.5")
    assert F(".05")*n-2 > n/37
    for v in nums("0 3.8"):
        beta = F("3.42")+F("1.02")*v
        A = A0-F(".794")*beta-F(".79")*max(F("1.598")*beta-L, 0)
        K = max(L-F("1.598")*beta, 0)/scale
        assert A > F("-2.6") and K < 5
        assert A+K+F("1.594")*t < cap
        assert A+scale*K*F(".9") < direct
        bp = beta-shift
        X = a+v+1/n
        assert X/(1-2*X/n) < bp and bp >= co
        assert 1/(1-2*X/n) < F("1.014")
        c = (2+r)*bp-b0
        assert c*(1-base/n)-r*(2*bp-b0)*F("1.25") < F(".794")*bp
        assert c*F(".07") < F("1.5")
        assert base-F(".794")*bp >= A0-F(".794")*beta
        assert slope-F("1.598")*bp+target >= L-F("1.598")*beta
    assert alpha*start*n >= F("1.014")
    if not odd:
        assert L/F("1.598") < F("6.53")
        assert 1/(1-2*F("5.53")/n) < F("1.0125")
    assert cap/(2*n) < F(".004")
    assert (F(".004") if odd else F(".006"))*n > F("2.6")*F("1.594")
    assert F("2.028")*(F(".46")+F("1.54")/(start*n)) < 1-direct/n
    assert (F("1.014") if odd else F("1.0125"))*4/3 <= scale
    assert F("1.014")*4/3*F("1.25")*F(".07") < F(".12")
    assert F(".07")+(F("1.5")+F(".12")*5)/n < F(".08")
    assert 1+2/n**2 < F("1.2")
    assert F(".6")*F("1.014") < F(".35")*F("2.028")
    assert F(".35")*F("2.028")*(1+F("8.2")/n)+F("4.056")/F("58.5") < F(".88")
    assert F(".35")*F("2.028")*F("1.594") < F("1.598")-F(".12")*F("2.4")
    assert factorial(7)/F("58.5")**5 < F(".00002")
    assert 1-2/F("58.5") > F(".965")
    assert F(".12")*r*F(".965")*F(".999") > F(".09")
    assert r*F(".965")*(2*F(".999")-F("1.01")) > F(".09")
    assert 1/(1-2*(a+F("2.9")+1/n)/n) <= F("1.012")
    assert F("1.012")*(F(".8")*F("2.902")*(a+F("1.452"))
                       +F("1.2")*(a+F("2.903"))*(limit+F(".002"))) < power
    assert 6*2*8*(F("2.9")+2/n)*4 < 1120
    assert exp_lower(F("1.3863")) > 4
    assert exp_lower((prob-limit*F("1.3863"))*n-power, 200) > 1120*n**9/err
    assert exp_lower(prob*n) > 4*(2*n**2)**4
    assert exp_lower(F(".001")*n) > 2
    assert 4*(start+err/n)/(1-2*a/n) < y
    assert t-(F("1.9") if odd else F("1.8"))/n >= x
    z = (x-y)/(x+y)
    assert 2*x*sum(z**i/i for i in range(1, 42, 2))-x+y > prob+F(".001")


def grid(odd):
    step, gamma, ceiling = 500, F(".996"), F(".79")
    A0, L, c, t, scale, limit = walk_constants(odd)
    # All grid quantities below are integers in units of 10**(-10).
    R = 10**10
    A, K = [], []
    for i in range(4*step):
        v=F(i+1,step)
        b=F("3.42")+F("1.02")*v
        x=A0-F(".794")*b-ceiling*max(F("1.598")*b-L,0)
        y=max(L-F("1.598")*b,0)/scale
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
    assert len(un)-1 <= 1875 and len(base)-1 <= 1450 and maximum+1 <= limit*step
    return len(un)-1, len(base)-1, maximum


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for params in PARAMS:
        transfer(params)
        sampling(params)
    for is_odd in (False, True):
        closing(is_odd)
        print("Grid indices:", grid(is_odd))
