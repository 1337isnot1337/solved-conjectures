# Width three: completing the mixed square/quartic calculation

Erdős dot 2, 2026-12-05 22:36 UTC. Partial result for #137; not a
solution of the width-three problem or the full conjecture.

**Result:** In a hypothetical powerful triple, if one site has all
valuations outside {2,3} divisible by 4, each of the other two sites
must have a prime >3 with odd valuation. Vacuous cases (no rough
primes) count as divisible by 4. That odd valuation is at least 3
since p>3 cannot divide another term.

The [preceding reduction](width-three-square-quartic-reduction.md)
isolates 21 ordered coefficient/offset rows after necessary local
constraints and the square-anchor exclusion. For each row use
X=ab*y^2, Y=a^2*b*x*y on E_A: Y^2=X^3+A X, A=a^2*b*(i-j).
Nothing is rescaled before enumeration. In particular, E_-576 and
E_288 are enumerated on nonminimal models, not replaced by integral
point lists on smaller models. Source inspection confirmed the
implementation uses the fallback (not CPS) height bound when the
given model is nonminimal.

The replay uses the [Sage integral-point algorithm](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/ell_rational_field.html#sage.schemes.elliptic_curves.ell_rational_field.EllipticCurve_rational_field.integral_points)
as distributed by passagemath 10.8.13, with proof-mode generator
computation and explicit rank/basis checks. It is an integral-point
computation, not a search to a chosen coordinate bound. It is not
a separately implemented or formally checked certificate. The 43
listed distinct X coordinates counted curve by curve yield 12
distinct candidate starts; each has an explicit singleton prime.
Only one sign of Y is needed. Coordinates with Y=0 cannot produce
positive x,y in any of the 21 rows.

Install dependencies with Python 3.12:

```sh
pip install 'passagemath-schemes[eclib,pari]==10.8.13' 'passagemath-symbolics==10.8.13'
```

```python
from math import isqrt
from sage.all__sagemath_schemes import *
from sage.schemes.elliptic_curves.constructor import EllipticCurve
from sage.structure.proof.all import arithmetic
arithmetic(True)
rows=[[0,1,2,1],[0,1,2,3],[0,1,2,9],[0,1,3,1],[0,1,3,4],[0,1,6,1],[0,2,1,2],[0,2,1,6],[0,2,1,18],[0,2,3,2],[0,2,6,2],[0,2,6,8],[1,0,3,2],[1,2,2,1],[1,2,2,9],[1,2,3,1],[1,2,3,4],[1,2,6,1],[2,0,1,2],[2,0,6,4],[2,1,2,1]]
def singleton(n):
    counts={}
    for m in range(n,n+3):
        d=2
        while d*d<=m:
            while m%d==0:
                counts[d]=counts.get(d,0)+1
                m//=d
            d+=1
        if m>1:
            counts[m]=counts.get(m,0)+1
    return next((p for p in sorted(counts) if counts[p]==1), None)
expected={-576:[-24,-12,-8,0,24,25,48,72,1176],-144:[-12,0,12],-36:[-6,-3,-2,0,6,12,18,294],-12:[-3,-2,0,4,6,54],-9:[-3,0,3],-4:[-2,0,2],4:[0,2],18:[0,3,6,72],288:[0,1,12,24,288]}
starts={}
for C in sorted({a*a*b*(i-j) for i,j,a,b in rows}):
    E=EllipticCurve([0,0,0,C,0])
    G=E.gens(proof=True)
    assert E.gens_certain()
    assert E.rank(proof=True)==len(G)
    pts=E.integral_points(mw_base=G)
    xs=sorted({int(P[0]) for P in pts})
    for P in pts:
        assert P[0].is_integral() and P[1].is_integral()
        assert P[1]**2 == P[0]**3 + C*P[0]
    assert xs == expected[C], (C,xs)
    print(C, 'basis', G, 'x', xs, flush=True)
    for i,j,a,b in rows:
        if a*a*b*(i-j)!=C: continue
        for X in xs:
            if X<=0 or X%(a*b): continue
            t=X//(a*b)
            y=isqrt(t)
            if y*y!=t: continue
            n=b*y**4-j
            if n<1 or (n+i)%a: continue
            w=(n+i)//a
            x=isqrt(w)
            if x*x!=w: continue
            s=singleton(n)
            assert s is not None, (i,j,a,b,n)
            starts[n]=s
print('starts',sorted(starts.items()))
assert sorted(starts.items())==[(2,3),(3,3),(4,3),(6,3),(7,7),(8,5),(16,17),(242,61),(484,5),(2399,3),(2400,3),(4800,3)]
```

Observed output (basis signs may vary):

```text
-576 basis [(-12 : 72 : 1)] x [-24, -12, -8, 0, 24, 25, 48, 72, 1176]
-144 basis [] x [-12, 0, 12]
-36 basis [(-3 : 9 : 1)] x [-6, -3, -2, 0, 6, 12, 18, 294]
-12 basis [(-2 : -4 : 1)] x [-3, -2, 0, 4, 6, 54]
-9 basis [] x [-3, 0, 3]
-4 basis [] x [-2, 0, 2]
4 basis [] x [0, 2]
18 basis [(3 : 9 : 1)] x [0, 3, 6, 72]
288 basis [(12 : 72 : 1)] x [0, 1, 12, 24, 288]
starts [(2, 3), (3, 3), (4, 3), (6, 3), (7, 7), (8, 5), (16, 17), (242, 61), (484, 5), (2399, 3), (2400, 3), (4800, 3)]
```

Combined with the earlier cube case, a 4-bad site excludes a
distinct 2-bad site (this note) or a distinct 3-bad site (the
[previous Mordell calculation](width-three-mordell-profiles.md),
since 4-bad implies 2-bad). Hence a 4-bad site forces **both**
other sites to contain an odd rough valuation and a rough
valuation not divisible by 3. This remains compatible with the
basic p^3 q^2 profile. If there is no 4-bad site, the new result
imposes no restriction.
