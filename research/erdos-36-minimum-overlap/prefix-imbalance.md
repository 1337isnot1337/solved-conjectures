# Prefix imbalance and a long maximizing shift

This note bounds the asymmetry of the signed overlap in Erdős #36. The [two-band exchange theorem](two-short-bands.md) uses both bounds. The proof is computer-assisted, with rational certificates and no numerical feasibility assumption. Independent mathematical review is pending.

## Two bounds on the interval of length two

Let $`f:[0,2]\to[0,1]`$ have integral one and put $`g=1-f`$ there. Extend both by zero. Write
```math
C(x)=\int f(y)g(y+x)\,dy,\qquad P=\max C,\qquad H(s)=C(s)-C(-s).
```
For every $`0\le s\le1`$ we have
```math
|H(1)|\le \frac{13}2P-\frac{229}{100},\qquad
|H(1)-H(s)|\le8P-\frac{71}{25}.
\tag{1}
```
This uses the continuous reduction and $`P\ge0.379005>25/66`$ from [White, Theorem 1 and equations (1.1), (2.1)](https://arxiv.org/pdf/2201.05704). The first and second moment formulas and the use of Fourier inequalities in this problem precede this work. See [White, pp. 7–9](https://arxiv.org/pdf/2201.05704#page=7) and the [campaign's color moment argument](color-moment-obstruction.md). Here the objective is a bound on signed imbalance. The test functions below have exact piecewise linear autocorrelations.

On $`[0,2]`$, cancellation of the two autocorrelations gives
```math
H(s)=\int_0^s(f(x)-f(2-x))\,dx=H(2-s).
```
In particular $`H`$ is 1-Lipschitz. Also
```math
|H(u)-H(v)|\le P\qquad(0\le u\le v\le1).
\tag{2}
```
Indeed the difference is, up to sign, the difference of red masses on $`[u,v]`$ and $`[2-v,2-u]`$. Translate the first strip onto the second. At two matched points the positive part of the difference of their heights is bounded by the first height times the complement of the second. Use the reverse translation for the other sign. Thus (1) holds already for $`P\ge5/12`$. In the rest of the proof take $`25/66\le P\le5/12`$.

### A finite set of averages

For $`0\le x\le1`$ put
```math
U(x)=C(x)+C(-x),\qquad V(x)=C(2-x)+C(x-2).
```
Both are between $`|H(x)|`$ and $`2P-|H(x)|`$. Also $`V(x)\le x`$ because at each pair of sites the sum of the two opposite-color products is at most one, and the common strip has length $`x`$.

Take $`N=48`$ and the piecewise linear hats $`\phi_i(x)=\max(1-|Nx-i|,0)`$, $`0\le i\le N`$, on this unit interval. Write $`w_i=2`$ at interior indices and $`w_0=w_N=1`$. The integral of a hat is $`p_i=w_i/(2N)`$. Subscripts $`i`$ indicate means with respect to $`\phi_i/p_i`$, and $`r_i`$ is the mean of $`x`$. Thus $`r_i=i/N`$ in the interior, $`r_0=1/(3N)`$ and $`r_N=1-1/(3N)`$. We have
```math
|H_i|\le U_i,V_i\le2P-|H_i|,\quad V_i\le r_i,\quad
|H_0|\le r_0,\quad |H_{i+1}-H_i|\le r_{i+1}-r_i.
\tag{3}
```
For the last inequality, consecutive hat distributions are stochastically ordered. Their densities cross just once on their common support. Coupling their quantiles puts the second point to the right of the first and gives mean distance equal to the difference of means.

Let $`X,Y`$ be independent with densities $`f,g`$, respectively. Then $`Y-X`$ has density $`C`$. Its mean $`\mu`$ and second moment satisfy
```math
1=\sum_i p_i(U_i+V_i),\quad
\mu=2\int_0^1 H(x)\,dx=2\sum_i p_i H_i,\quad
\mathbb E (Y-X)^2=2/3+\mu^2/2.
```
The mean formula uses the symmetry of $`H`$ about 1. For the second moment center both variables at 1. Their centered means are $`\mp\mu/2`$ and their centered second moments sum to $`2/3`$. A density bounded by $`P`$ has variance at least $`1/(12P^2)`$. Integrate the tail of squared distance to its mean using the mass bound $`2Pr`$ inside radius $`r`$. Hence $`\mu^2\le4/3-1/(6P^2)\lt25/64`$. Reflect the board if necessary to make the mean nonnegative. This negates $`H`$ and preserves both targets.

Split $`[0,5/8]`$ at the following numerators over 200.
```math
0,\ 13,\ 27,\ 44,\ 64,\ 90,\ 125.
```
On an interval $`[a/200,b/200]`$ interpolate the square of the mean by its secant. Linear interpolation of the squared displacement over a mesh of size $`1/N`$ exceeds the actual square by at most $`1/(4N^2)`$. This gives
```math
\sum_i p_i\left((i/N)^2 U_i+(2-i/N)^2 V_i\right)
-\frac{a+b}{400}\mu
\le\frac23+\frac1{4N^2}-\frac{ab}{80000}.
\tag{4}
```

### Positive semidefinite kernels

Use a period of four. The [certificate](prefix-imbalance.json) starts with an integer vector $`b`$ of length $`4N`$. For each $`j=1,\ldots,20`$ set $`y_i=b_{ij\bmod 4N}`$. Interpolate the circular correlations $`c_l=\sum_i y_i y_{i+l}`$ linearly at the knots $`l/N`$ to get $`K`$, with indices read modulo $`4N`$. The kernel is even and positive semidefinite on the line. In fact it is $`N`$ times the periodic autocorrelation integral of the step function of heights $`y_i`$. Its quadratic form on a compactly supported real function is an integral of squares.

For $`J(t)=\int_{[0,t]^2}K(x-y)\,dx\,dy`$ integration of the interpolant gives
```math
6N^2J(l/N)=2\sum_{i=0}^{l-1}\big((3(l-i)-1)c_i+(3(l-i)-2)c_{i+1}\big).
```
Take $`h=\lfloor2N/j+1/2\rfloor`$, $`r=h/N`$, and let $`v`$ be the indicator of $`[0,r]`$ minus the indicator of $`[-r,0]`$. Center the board at zero and write $`z(x)=f(1+x)-g(1+x)`$. Use the bilinear form $`\langle u,v\rangle_K=\iint u(x)v(y)K(x-y)\,dx\,dy`$. Evenness and expansion give
```math
4\int C(x)K(x)\,dx=J(2)-\langle z,z\rangle_K,\qquad
\langle v,v\rangle_K=4J(r)-J(2r).
```
The odd function $`F=K*v`$ has derivative $`D(u)=2K(u)-K(u-r)-K(u+r)`$. Pairing reflected sites and integrating by parts yields
```math
\langle z,v\rangle_K=-2\int_0^1 H'(x)F(1-x)\,dx
=-2\int_0^1 H(x)D(1-x)\,dx .
```
The boundary term vanishes since $`H(0)=F(0)=0`$. Apply positivity to $`z-tv`$ for $`t=kj/24`$ and $`-5\le k\le5`$ integral. Because all three kernel translates are linear on the mesh, the resulting inequality is exact in the hat means.
```math
\sum_i p_i\big(c_iU_i+c_{2N-i}V_i-t D(1-i/N)H_i\big)
\le\frac{J(2)+t^2(4J(r)-J(2r))}{4}.
\tag{5}
```
The verifier divides this inequality by $`c_0>0`$ for the given seed. The seed was chosen by rounding $`10^4\cos(2\pi i/(4N))`$. The proof only uses the stored integers.

## Recovering the pointwise inequalities

The endpoint error of $`H_N`$ at 1 is at most $`1/(3N)`$. At any point $`s`$, choose a nearest mesh node $`i/N`$. The error of $`H_i`$ is at most $`13/(24N)`$. In mesh units the mean absolute distance is convex in the location. For an interior hat its largest value in the nearest-node interval is at distance one half from the node, where integration against $`1-|x|`$ gives $`13/24`$. For the one-sided endpoint hat the values at distances zero and one half are $`1/3`$ and $`1/4`$. The sum of the two errors for the difference is at most $`7/(8N)`$.

For each of the first three mean intervals the verifier proves, on both signs,
```math
\pm H_N-\frac{13}2 P\lt-\frac{229}{100}-\frac1{3N},\qquad
\pm(H_N-H_i)-8P\lt-\frac{71}{25}-\frac7{8N}\quad(0\le i\lt N).
```
When the nearest node is $`N`$, use the Lipschitz bound $`1/(2N)`$ directly for the difference. For the other three mean intervals the verifier proves infeasibility. This gives (1).

The [integer verifier](check_prefix_imbalance.py) orders constraints by the upper bounds on $`V_i`$, the signed endpoint and successive differences in (3), then (5), the two bounds on the mean, (4) and the total mass equality. The file supplies multipliers in units of $`10^{-7}`$, nonnegative except at the equality. Subtract the weighted rows from the target. For each remaining coefficient triple $`(h,u,v)`$ on $`(H_i,U_i,V_i)`$ the contribution is at most
```math
P\big(2u_++2v_++(|h|-|u|-|v|)_+\big).
```
Indeed for fixed $`|H_i|`$ choose the more favorable endpoint of each interval in (3), then maximize over $`0\le |H_i|\le P`$. The resulting upper bound is affine in $`P`$, so checking both endpoints suffices. The infeasibility checks use the zero objective and a strictly negative upper bound. There are $`3\cdot 98+3=297`$ certificates. They can be found by linear optimization of the indicated targets and rounding the dual multipliers. In an infeasible interval one can instead minimize a common nonnegative slack in the inequalities.

```sh
python3 -I -O -B check_prefix_imbalance.py
```
