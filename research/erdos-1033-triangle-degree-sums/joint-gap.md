# Combining the two deficit bounds at the exceptional edge

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033).** We can count common neighbors with the nonnegative measure $`\mu=T\pi-\nu`$. This leaves the full position count available to pay for the other deficit. The same edge also enters the [quadratic price inequality](price-balance.md).

## Notation and a lower bound for the neighborhood mass

Use $`S,B,K,U,H,Z,i,j`$ from the [witness bounds](witnesses.md). Write
```math
 \alpha=\nu(K),\quad \beta=\nu(B),\quad \sigma=\nu(S),
 \quad J=M-P,\quad G=P-L,\quad m_0=\delta-Te .
```
Use $`k,v,f,\rho,\alpha_0,D_\rho,c`$ from the [price count](price-balance.md). Here $`c=\rho(N(i))`$ uses the **single** maximum vertex $`i`$ of the chosen pair. We have
```math
 c\ge (1-M)/v^2+f\alpha_0+ke-L . \tag{1}
```
Indeed $`\rho\le \mu/v^2`$, and on vertices of price at most $`k`$ we have $`\rho=\mu/v^2-f\nu`$. The row of $`i`$ misses every maximum, so
```math
 kr-L-c\le\int(1-W_{i\cdot})\,d\rho
 \le [T(1-r)+M-1]/v^2-f\alpha_0 .
```

For later use,
```math
 \pi(B)+2(\sigma-C)_+/\lambda\le1-r . \tag{2}
```
In fact $`\pi(U\setminus\{Z\})\le1-r`$ since this entire set misses $`j`$. A sampled triangle with a maximum in $`S`$ and no $`Z`$ has its other two positions in $`U\setminus(B\cup\{Z\})`$. Their two prices have product at most $`\lambda^2`$, so their reciprocal prices sum to at least $`2/\lambda`$. Integrating over these pairs proves (2), because weighting sampled positions by reciprocal price gives at most $`\pi`$. Repeated positions are counted with multiplicity.

## A second way to count the common neighbors

Take the [exceptional vertex](exceptional-vertex.md) $`u`$, with $`g=q_u-L`$, and use its sets $`V,E`$. Define
```math
\begin{aligned}
 R_*&=r\delta-eM-G\alpha/T,
 \\ A_*&=\max\left(0,\ \pi(S)+e-(2\alpha-C)/T,
                           \ (\mu(S)-m_0)/T\right).
\end{aligned}
```
When $`u`$ has a neighbor with value above $`P`$, let the highest value of any neighbor be $`M-a`$. Put $`d=g-a`$. As in the [first gap estimate](exceptional-vertex.md#proof-of-the-gap-bounds), $`0\le a\lt J`$ and $`0\lt d\le G`$. For $`I=\int(P-q)_+\,d\pi`$ we have
```math
 I-G\alpha/T\ge d A_* . \tag{3}
```
For the middle term of the maximum use (7) of the first gap estimate. For the last term, choose a neighbor $`v_0`$ attaining $`M-a`$. Both endpoints miss all of $`S`$, and their two row sums under $`\mu`$ are $`Tr-q_u`$ and $`Tr-q_{v_0}`$. Hence their common neighborhood has $`\mu`$-mass at least
```math
 2Tr-q_u-q_{v_0}-(T-1)+\mu(S)
 =\mu(S)-m_0+G-d .
```
Every common neighbor has $`q\le P-d`$. Independently, $`\int(P-q)_+\,d\nu\ge G\alpha`$ by the pairs on sampled triangles containing a maximum. Adding the two integrals and dividing by $`T`$ proves (3).

The two alternatives are now as follows.

* If $`g\ge J`$, then
```math
 R_*\ge J\min(A_*,\pi(B)),\qquad R_*\ge (J-G)\pi(B). \tag{4}
```
Indeed the bound from the two rows in the first gap estimate gives $`R_*\ge dA_*+a\pi(B)`$. Here $`d+a=g\ge J`$ and $`a\ge J-G`$. If there is no neighbor above $`P`$, that estimate gives $`R_*\ge J\pi(B)`$ directly.

* If $`g\le J`$, then $`V`$ lies above $`P`$. In particular a neighbor above $`P`$ exists. We have
```math
\begin{aligned}
 R_* &\ge (g-a) A_*+a\max(\pi(B),\pi(V)),
 \\ D_\rho-Jc &\ge a(1+1/v)(\beta+\sigma-1/3)_+ .
\end{aligned}\tag{5}
```
For the first line combine (3) with the same two-row bound and the bound using the full support $`V`$. For the second, $`V`$ is disjoint from $`N(i)`$ and every point of $`V`$ has $`M-q\ge a`$. Since $`x(V)\gt x(B)`$ and $`S\cup V`$ is independent,
```math
 \rho(V)\ge k\pi(V)-\nu(V)
 \gt (1+1/v)(\beta-\nu(V))
 \ge (1+1/v)(\beta+\sigma-1/3).
```
Thus the cost of $`a`$ cannot be avoided in the price count even when the common neighbors only give a small $`d`$.

## When the exceptional vertex has low label

If $`g\le\min(J,G/2)`$, then also
```math
 2\lambda(\pi(S)+\pi(B))+\alpha+2(\sigma+\beta)
       +(\sigma-C)_+/v
 \lt 2\lambda(1-r)+1 . \tag{6}
```
In this range $`x(E)\gt x(S)`$ and $`x(V)\gt x(B)`$. Every member of $`E`$ is in $`U\setminus(B\cup\{Z\})`$ and has $`q\gt (P+L)/2`$. We have
```math
 \pi(V)\le1-r-\pi(S),\qquad
 \pi(E)\le1-r-\pi(B)-(\sigma-C)_+/T .
```
The first uses the independent set $`S\cup V`$ and the second counts one lower position of each pair from (2). Moreover
```math
 \nu(V\cup E)\le1-\alpha-\sigma-\beta .
```
Indeed both sets miss $`S\cup B`$ in the sense of disjointness. On **every** sampled triangle through a maximum, at least one of the other positions has $`q\le(P+L)/2`$. Those positions supply mass at least $`\alpha`$ disjoint from all four sets. Combining the bounds in $`(1+\lambda)x=\lambda\pi+\nu`$ proves (6).

These inequalities are necessary conditions in the unequal-endpoint case. No independent review or Lean verification.
