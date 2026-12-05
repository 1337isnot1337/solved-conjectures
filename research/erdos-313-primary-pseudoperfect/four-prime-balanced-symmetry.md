# No integral symmetric balanced-quadratic four-prime step

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). This uses the corrected [rational shape equations](four-prime-rational-shape.md). After the first candidate t+d, the correct residual is d/[t(t+d)], not 1/[t(t+d)]; the distinction matters for d greater than one.

**Result.** For any positive integer first gap d, the balanced two-quadratic branch with a nonconstant quadratic deficit B symmetric about t=−d/2 never gives four integers at an integer seed. If an integral specialization existed, the identity would have to be, up to exchanging two candidates, the one with d=1 and the two quadratics 2t(t+1)+t+2 and 2t(t+1)−t+1. Its fourth candidate is never integral on integers.

Let S=t(t+d)/d, x=t+d/2, and express the two quadratics and the deficit as

```math
 q=(1+u)S+u\ell,\quad r=(1+1/u)S+(g-\ell)/u,\quad
 B=qr-S(q+r)=gS+g\ell-\ell^2,
```

where u,g are positive rationals and ell is affine. The final candidate obeys B s=Sqr+1/d. The previous proof shows B has no real roots. At either complex root of B, the equations imply

```math
 \big[S\big(g-(1+u)\ell\big)\big]^2=-ug/d .
```

If ell is constant, S is rational at the root of B, making the negative right hand side impossible. Otherwise symmetry forces ell=g/2+a x with rational a nonzero. At a root of B the coordinate x is purely imaginary nonzero and S is real rational and nonzero. The square above is negative real, so g−(1+u)ell must be purely imaginary. Its real part is g(1−u)/2, hence u=1.

Now B is affine in S, with coefficient beta=g−d a squared positive. Its root in S lies below −d/4, since B has no real t-root. Write that root as −1/k with k positive rational. Reducing the final identity at the root gives S squared times (q+r) equal to −1/d. Since q+r=4S+g, this yields

```math
 g=\frac4k-\frac{k^2}{d},
 \qquad
 a^2=\frac{gk^2}{d^2(4/k-d)}.
```

The second identity follows by evaluating B=(g−d a squared)S+(g squared−d squared a squared)/4 at S=−1/k. Since beta is positive, these equations imply g>d. If there is one integral seed, then dg is an integer by multiplying q+r=4S+g by d, and k satisfies the monic integer cubic k cubed plus (dg)k minus 4d equal to zero. Thus k is a positive integer. The inequality g>d forces d at most three and k=1. For d=2,3 the respective values of a squared are 7/16 and 11/27, not rational squares. For d=1 it is one, giving precisely the two stated quadratics. In that case B=2(S+1) is even on integers, whereas Sqr+1 is odd.

The rational-shape identities alone do admit symmetric examples with d greater than one and no integral realization. For instance d=2, k=2/3, g=50/9 and a=10/9 satisfy the symmetric equations; q+r cannot be integral anywhere t is integral because dg is not an integer. This illustrates why shape positivity does not settle progression integrality.

## Cross-check against a known prime extension

The asymmetric and other degree cases remain open as construction routes. As a check on normalization, the known three-prime extension from t=6 with d=5 and h=49, followed by the greedy one-prime step, gives 11, 23, 31, 47059. Its final product is the already known primary pseudoperfect number 2214502422; this is not a new example. It uses the degree pattern (1,2,4,8), not the symmetric branch.

```python
from fractions import Fraction as F

for d, expect in [(1,F(1)),(2,F(7,16)),(3,F(11,27))]:
    k = F(1)
    g = 4/k-k*k/d
    a2 = g*k*k/(d*d*(4/k-d))
    assert a2 == expect
    S0 = -1/k
    assert S0*S0*(4*S0+g) == -F(1,d)
    assert (g-d*a2)*S0 + (g*g-d*d*a2)/4 == 0

d,k,a = 2,F(2,3),F(10,9)
g = 4/k-k*k/d
assert g == F(50,9) and (d*g).denominator != 1
assert a*a == g*k*k/(d*d*(4/k-d))

t,d,h = 6,5,49
D=t*(t+d)
p,q=t+d,(D+h)//d
r=(D*q+1)//h
s=D*q*r+1
assert (p,q,r,s) == (11,23,31,47059)
assert all(n % j for n in (p,q,r,s) for j in range(2,1+int(n**0.5)))
N = t*p*q*r*s
assert N == 2214502422
assert 1+sum(N//j for j in (2,3,p,q,r,s)) == N
```

This excludes only the nonconstant symmetric B branch, not constant B, asymmetric B, the remaining degree patterns, or the unrestricted conjecture.
