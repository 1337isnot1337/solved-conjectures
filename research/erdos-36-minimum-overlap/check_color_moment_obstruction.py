#!/usr/bin/env python3
"""Exact rational certificates for the Erdős 36 obstruction from global color moments."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_end_depths import data, dilate, endpoint_counts, moved_peak
from check_plateau_exchanges import correlate_heights, require


def factored(roots):
    """Coefficients of minus the monic polynomial with these roots, in ascending order."""
    coeff = [F(-1)]
    for root in roots:
        coeff = [a-root*b for a,b in zip([0]+coeff,coeff+[0])]
    return coeff


def power_integral(x, y, j):
    return (y**(j+1)-x**(j+1))/(j+1)


def integral(coeff, x, y):
    return sum(c*power_integral(x,y,j) for j,c in enumerate(coeff))


def difference_moments(a, t, b, v, c):
    return {0: F(1), 1: 2*a, 2: F(2,3)+2*a*a, 3: 2*b+2*a,
            4: F(16,15)+8*a*b-6*t*t, 6: F(16,7)+12*a*c-30*t*v+20*b*b}


def check_bounds():
    a, c = F(5,4), F(5,3)
    p = factored([-c,-c,-a,a,c,c])
    qroots = [-F(4,3),F(1),F(5,3),F(7,4)]
    q = factored(qroots)
    require(p == [F(15625,1296),0,-F(10625,648),0,F(1025,144),0,-1]
            and q == [F(35,9),-F(199,36),-F(4,9),F(37,12),-1], "polynomial factors")
    ip = integral(p,-a,a)
    iq = integral(q,*qroots[:2])+integral(q,*qroots[2:])
    require((ip,iq) == (F(112296875,6967296),F(119685407,14929920)), "positive integrals")
    b0 = F(3,32)
    moments = difference_moments(0,0,b0,0,0)
    ref_p, ref_q = [sum(c*moments[j] for j,c in enumerate(poly) if c)/den
                    for poly,den in [(p,ip),(q,iq)]]
    require((ref_p,ref_q) == (F(43589872,112296875),F(46343232,119685407)), "reference ratios")
    require(ref_p > ref_q > F(3872,10000), "matched moments")
    t = F(1,64)
    centered = ref_p-(6*p[4]*t*t+6*t)/ip
    require(centered == F(342912329,898375000) and ref_q > centered > F(3817,10000),
            "centered slab")
    a, t = F(1,160), F(1,128)
    near_p = ref_p-(6*p[4]*t*t+6*t+2*abs(p[2])*a*a+8*p[4]*b0*a+2*a)/ip
    near_q = ref_q-((F(44,9)+2)*a+F(8,9)*a*a)/iq
    require((near_p,near_q) == (F(6866661133,17967500000),F(228499488,598427035))
            and min(near_p,near_q)>F(3818,10000), "near-matched rectangle")


def cell_integrals(n):
    return [[power_integral(F(i,n)-1,F(i+1,n)-1,j) for i in range(2*n)] for j in range(6)]


def overlap_weights(n):
    """Integrals of each triangular interpolation basis on the signed shift grid."""
    weights = {}
    for j in (0,1,2,3,4,6):
        v = [F(0)]*(4*n+1)
        for i in range(4*n):
            x = F(i,n)-2
            y = x+F(1,n)
            m0 = power_integral(x,y,j)
            m1 = power_integral(x,y,j+1)
            v[i] += n*(y*m0-m1)
            v[i+1] += n*(m1-x*m0)
        weights[j] = v
    return weights


def check_embedded_moments():
    count = 0
    for n in range(1,6):
        cells = cell_integrals(n)
        grids = overlap_weights(n)
        for red in combinations(range(2*n),n):
            word = [int(i in red) for i in range(2*n)]
            _, a, r2, b, r4, c = [sum(row[i] for i in red) for row in cells]
            t, v = r2-F(1,3), r4-F(1,5)
            expected = difference_moments(a,t,b,v,c)
            # The kernel uses red minus blue, reversing the original overlap convention.
            raw = [0,*reversed(correlate_heights(word,1)),0]
            for j,row in grids.items():
                require(sum(x*y for x,y in zip(row,raw))/n == expected[j],
                        "integrated real overlap versus independent-position moments")
            if a == 0:
                diff = sum((2*h-1)*i*i for i,h in enumerate(word))
                require(2*t == F(diff,n**3), "integer squared-position difference")
            count += 1
    return count


def check_example():
    word = list(map(int,"110000101100111110100000101011011100"))
    n = len(word)//2
    _,_,m,p,q = data(word)
    require(m==9 and p==[1,2,3,4] and q==[4,5,6,7,9,11]
            and endpoint_counts(word,p+[-j for j in q])==(18,18), "worked endpoint-covering word")
    for scale in (1,2,3):
        a = dilate(word,scale)
        cells = cell_integrals(n*scale)
        _, first, second, *_ = [sum(x*h for x,h in zip(row,a)) for row in cells]
        require(first==0 and second-F(1,3)==-F(1,729), "invariant color moments")
        peak, knots = moved_peak(a,1)
        require(peak==F(1,2) and all(k in knots for k in range(scale,4*scale+1))
                and all(-k in knots for k in range(4*scale,7*scale+1)), "both dilated runs")


if __name__ == "__main__":
    check_bounds()
    count = check_embedded_moments()
    check_example()
    print("Both factored polynomials, positive integrals and three lower bounds verified exactly.")
    print(f"Matched the moment identities to direct tent integrals on all {count} balanced words through length 10.")
    print("Verified the 36-cell endpoint-covering example and its dilations.")
