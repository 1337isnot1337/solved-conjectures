# The union of the neighborhoods of maximum-degree vertices

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** The [exceptional-edge argument](charges.md) required information at the individual endpoints of an exceptional edge. Here a degree-class size can suffice. The key is that **one** neighbor of maximum degree bounds the number of exceptional edges at a vertex, however large its total internal degree is.

Give each vertex mass $`1/n`$ and divide degrees by $`n`$. Suppose every triangle has degree sum at most the [optimized butterfly constant](optimization.md) $`y`$. Let the maximum degree be $`D\ge1/2`$. Choose any nonempty independent subset $`A`$ of the maximum-degree class. Use the union of its neighborhoods and its complement
```math
 B=\bigcup_{v\in A}N(v),\qquad H=V\setminus B,\qquad I=H\setminus A.
```
Write
```math
\begin{aligned}
 b&=|A|,\quad a=|H|,\quad k=|B|=1-a,\quad \kappa=k-D,
 \\ t&=(y-D)/2,\quad c=t-a,\quad s=\max(0,\max_B d-t).
\end{aligned}
```
In particular $`\kappa\ge0`$. For a vertex in $`A`$ the mass it misses in $`B`$ is exactly $`\kappa`$.

**Theorem.** If $`I`$ is independent and
```math
 b\ge\kappa+6s , \tag{1}
```
then the graph has at most $`n^2/4`$ edges. This allows exceptional edges in $`B`$, including edges with no common neighbor in $`A`$. It does not require a dominating pair. For the [limiting example](extremizers.md), $`b`$ is about $`0.4273`$ and $`\kappa+6s`$ about $`0.2357`$.

The estimate also includes a correction for edges in $`I`$. Put
```math
 E=\int_I d_I,\qquad \Delta=\int_I(D-d).
```
Under (1), without independence of $`I`$, we have
```math
\int d\le
\begin{cases}
 2ak+E & c\le0,
 \\ 1/2+\rho E-(1-\rho)\Delta & c\gt0,\quad \rho=s/(c+s).
\end{cases} \tag{2}
```
In the second line, if $`s\gt0`$ a further sufficient condition for the sharp bound is
```math
 |I|\le\min\left(\frac{R}{s},\frac{c}{2s}\left(D-t+\frac Rk\right)\right),
 \qquad R=1/2-aD-kt . \tag{3}
```
Here $`I`$ may span arbitrary edges. We prove (3) at the end.

## Exceptional edges have small maximum degree

For $`i\in B`$ write $`m_i=a-d_H(i)`$, $`m_i^0=b-d_A(i)`$, $`q_i=d_B(i)`$, $`z_i=d_i-t`$. Thus $`q_i=c+z_i+m_i`$. Call an edge in $`B`$ exceptional when $`z_i+z_j\gt0`$. Its endpoints have no common neighbor in $`A`$, so $`m_i^0+m_j^0\ge b`$.

**Every vertex in $`B`$ has exceptional neighbors of mass at most $`\kappa`$.** Indeed, fix one of its neighbors in $`A`$. All exceptional neighbors must be among the vertices in $`B`$ missed by that one neighbor.

Let $`-\rho\le\phi_i\le\rho`$ be any weights on $`B`$ whose sum can be positive on an edge only when it is exceptional. Charging the positive sum on each such edge in proportions $`m_i^0/b,m_j^0/b`$ gives
```math
 \int_B q\phi\le\frac{\kappa}{b}\int_B(\rho+\phi)m^0 . \tag{4}
```
Indeed the proportions sum to at least one and each factor $`\rho+\phi_i`$ dominates a positive edge sum incident to $`i`$.

Because vertices of $`A`$ have no neighbors in $`H`$, all internal edges of $`H`$ lie in $`I`$. Hence
```math
 \int_H d=aD-\Delta,\qquad
 M=\int_B m=a(k-D)+\Delta+E .
```
If $`c\le0`$, take $`\rho=1`$ and $`\phi_i=\mathop{\mathrm{sgn}}(d_i-a)`$. Since $`\kappa\le b`$, (4) yields $`\int_B(d-a)\le M`$ as in [the signed count](charges.md#a-signed-count), proving the first line of (2).

## The estimate when the complement is smaller than the threshold

Assume $`c\gt0`$. When $`s=0`$, we have $`\int_B z\le0`$ and the result follows from the [scalar bound](optimization.md) with ratio 1. For $`s\gt0`$ put
```math
 \rho=\frac{s}{c+s},\qquad f(u)=\frac{u}{c+u},\qquad
 \phi_i=\mathop{\mathrm{sgn}}(z_i) f(\min(|z_i|,s)).
```
By (4),
```math
 \rho M-\int_B z
 \ge \int_B J_i + \int_B(\rho+\phi_i)(m_i-m_i^0),
 \tag{5}
```
where
```math
 J_i=(c+z_i)\phi_i-z_i+(1-\kappa/b)m_i^0(\rho+\phi_i).
```
All terms outside the first difference are nonnegative. The difference vanishes for $`z_i\ge0`$, equals $`2u f(u)`$ for $`z_i=-u`$, $`0\le u\le s`$, and is at least $`2s\rho`$ for $`z_i\le-s`$.

If $`c\le5s`$ we claim
```math
 \int_B J_i\ge 2s^2\mu,\qquad \mu=\min(1,4c/(3c+s)). \tag{6}
```
Choose $`j\in B`$ with $`z_j=s`$. Its internal degree is $`c+s+m_j`$. If $`m_j\ge\kappa`$, its nonexceptional neighbors alone have mass at least $`c+s`$ and each contributes at least $`2s\rho`$. Otherwise $`q_j\le6s+\kappa\le b`$. Put $`r=(c+s)/q_j`$. Every exceptional neighbor $`i`$ of $`j`$ then has
```math
 m_i^0/b\ge 1-m_j^0/b\ge1-m_j/q_j=r .
```
Thus $`J_i\ge6s r(\rho+\phi_i)`$ on those neighbors. To obtain (6) it suffices to have $`J_i\ge 2s\rho r\mu`$ on every internal neighbor. This already holds on the nonexceptional neighbors and for $`z_i\ge0`$.

For $`z_i=-u`$, $`0\le u\le s`$, we may use $`2u f(u)\ge2ru f(u)`$. After clearing denominators the desired bound follows from
```math
 2(C+1)x^2+6C(1-x)-2\mu(C+x)\ge0,
 \qquad C=c/s,\quad x=u/s .
```
For $`C\ge1`$ the left side is $`2(x-1)((C+1)x-2C)`$. For $`C\le1`$ its discriminant in $`x`$ times $`(3C+1)^2`$ is $`4C(C-1)(21C^2+31C+12)\le0`$. This proves (6).

## Scalar calculation

Define $`L=1+s/c`$ and $`P=2s^2\mu`$ for $`c\le5s`$, taking $`P=0`$ otherwise. Equations (5) and (6) give
```math
 \int d\le Q+\rho E-(1-\rho)\Delta
              -\int_B(\rho+\phi_i)(m_i-m_i^0),
 \qquad Q=2ak+kc-\frac{a(k-D)}L-P . \tag{7}
```
We show $`Q\le1/2`$. For $`6/5\le L\le2`$ this is exactly the [sharp scalar estimate](optimization.md), since $`k-D=1+a+2c-y\ge0`$, $`a+c=t\le(y-1/2)/2`$ and $`\mu=1`$.

For $`1\le L\le6/5`$ we may omit the deduction $`P`$. For fixed $`a,L`$ the coefficient of $`c`$ is $`k-2a/L`$. If nonpositive, decrease $`c`$ to the least allowed value, either zero or the point $`k=D`$. The scalar estimate on these two sides in [the nonpositive determinant case](optimization.md#nonpositive-determinant) gives the bound directly even with no deduction. If the coefficient is positive, then $`a\lt L/(L+2)\le3/8`$. Increase $`c`$ up to $`D=1/2`$. Writing $`\delta=3/2-y`$, the undeducted value there is
```math
 \frac12-\frac{k\delta}{2}+\rho a(1/2-a)
 \lt \frac12-\frac{5\cdot0.036}{16}+\frac1{96}\lt\frac12 ,
```
since $`\rho\le1/6`$.

For $`L\ge2`$ use the same quadratic as in the scalar estimate, with
```math
 U=2+1/L,\quad V=1+2/L,\quad F=2+(y-1)/L,\quad W=8(L-1)^2/(L+2).
```
Indeed $`P=Wc^2`$. We have $`4UW\gt V^2`$ as $`W\ge2`$. Bounding the unconstrained maximum by $`1/2`$ reduces to
```math
 2W\big((6-4y)L-(y-1)^2\big)-L^2+2yL+4(y-2)\ge0 .
```
The expression decreases in $`y`$. At $`y=1.464`$, multiplying by $`15625(L+2)`$ and writing $`h=L-2`$ gives
```math
 20375h^3+10926h^2+852h+176\gt0 .
```
This proves (7) with $`Q\le1/2`$ and hence (2).

## Paying for edges among vertices that miss the whole class

Assume $`c,s\gt0`$ and $`\int d\gt1/2`$. Then $`\int_B z\gt R`$, and
```math
 R\ge 1/2-D(1-D)-Dt\ge 1/2-(2+y)^2/24\gt0 ,
```
using $`a\le1-D`$. Also $`R\lt ks`$. For $`v\in I`$ set
```math
 C_v=\int_{B\setminus N(v)}(\rho+\phi).
```
The last integral in (7) equals $`\int_I C_v`$. We show that every edge $`vw`$ in $`I`$ satisfies
```math
 C_v+C_w+(1-\rho)h\ge2\rho\eta,
 \quad h=2D-d_v-d_w,\quad
 \eta=\min\left(R/s,\frac{c}{2s}(D-t+R/k)\right).
```
In fact such a pair collectively misses every point of $`B`$ with $`z\gt h-(D-t)`$, by the triangle bound. If $`h\le D-t`$, counting just the positive $`z`$ and using $`\rho+\phi\ge2\rho z/s`$ there gives $`C_v+C_w\ge2\rho R/s`$. If $`h\ge D-t+R/k`$, the term $`(1-\rho)h`$ alone suffices.

In between set $`l=h-(D-t)`$. For $`z\gt l`$, use $`\rho+\phi\ge2\rho(z-l)/(s-l)`$. This gives the lower bound
```math
 2\rho\frac{R-kl}{s-l}+(1-\rho)(D-t+l).
```
It is concave in $`l`$ since $`R\lt ks`$, and both endpoints were just checked.

Integrating the edge inequality and using $`d_I(v)\le |I|`$ gives
```math
 |I|\left(\int_I C_v+(1-\rho)\Delta\right)\ge\rho\eta E .
```
If $`I`$ is empty, (2) suffices. Otherwise (3) now contradicts (7).

**Scope and checks.** This is a partial theorem. It does not guarantee the required maximum-degree set in an arbitrary graph. The [calculation checks](check_maximum.py) cover the scalar reductions. No independent review or Lean verification is claimed.
