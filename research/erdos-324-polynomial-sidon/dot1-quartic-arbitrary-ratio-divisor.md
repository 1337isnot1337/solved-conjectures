# An exact quartic divisor search at arbitrary gap ratios

Partial work on [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). Extends the [cube-ratio reduction](dot1-quartic-cube-ratio-divisor.md) for f(x)=x⁴+2x to *every* rational width ratio, with an arbitrary rational slope used to measure displacement. The slope and displacement do not give a bounded set of ratios or exclude all quartic collisions.

Write the adjacent gaps as g=Bm and h=Bn, where m>n≥1 are coprime and B≥1, and use doubled midpoints X,Y. Let C=4(m−n) and T=m³X−n³Y. Then

```math
B^2T=nY^3-mX^3-C.
```

Every positive collision has T>0. In fact, at Y₀=(m/n)^3 X the linear term B²T vanishes and nY₀³−mX³=m((m/n)^8−1)X³>C, since X≥g≥m and (m/n)^8−1≥8(m/n−1). The function nY³+B²n³Y is strictly increasing for Y≥0, so the actual Y is below Y₀. The lower comparison in [the midpoint bound](dot1-effective-perfect-power-gap-ratios.md) gives Y>(m/n)^(1/3)X.

Fix integers p,q with q>0, set z=qY−pX and choose Δ=m³q−n³p≠0. Solving the two linear equations gives

```math
X=(qT+n^3z)/\Delta,\qquad Y=(pT+m^3z)/\Delta.
```

Multiply the quartic identity by Δ³ and reduce modulo T. The exact necessary divisibility is

```math
T\mid R_{m,n,p,q}(z),\qquad R_{m,n,p,q}(z)=mn(m^8-n^8)z^3-C\Delta^3.
```

The integer R is never zero. If it were, X₀=n³z/Δ and Y₀=m³z/Δ would satisfy T=0 and nY₀³−mX₀³=C. Keeping X₀,Y₀ fixed and varying B would give a rational affine line on the fixed-ratio cubic surface. The [earlier no-rational-lines theorem](perturbed-quartic-fixed-ratio.md#no-rational-lines-or-conics-on-the-cubic-surface) excludes exactly this; equivalently, its rank-zero argument excludes the rational cube required for Y₀³. This is the only input from the earlier elliptic-curve proof.

For each fixed m,n,p,q,z enumerate the positive divisors of |R|. Recover X,Y by the displayed linear system, check that (nY³−mX³−C)/T is a positive integer square B², and reconstruct the four ordered inputs by parity and nonnegativity. The computation is reversible. For a slope strictly below (m/n)^(1/3), every collision has z>0. Choosing p/q close to the cube root makes this a search near the asymptotic direction even when that direction is irrational.

The [exact scan](dot1-quartic-arbitrary-ratio-scan.js) used the largest rational below the cube root with denominator at most 12 at each of 20 noncube ratios 1≤n<m≤8, and z=1,…,48. It examined 58,322 divisors across 960 parameter choices, yielding 249 integral midpoint pairs and one positive squared-scale candidate. Its (m,n,X,Y,B)=(8,5,1,4,5) fails parity and nonnegative inputs. Hence there is no collision in exactly this range, without a common width cutoff. The unbounded z and ratio regime remains open.
