# Charging edges that miss the independent set

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** This strengthens the [independent cut theorem](cut.md). The two endpoints of an edge outside the independent set need not have a common neighbor in it. The argument allows their degree sum to exceed the bound used in that theorem.

Give each vertex mass $`1/n`$ and divide all degrees by $`n`$. Fix a nonempty independent set $`A`$ of mass $`a`$ and mean degree $`D\ge1/2`$. Write $`B`$ for its complement and $`k=1-a`$. Use the [optimized coefficient](optimization.md) $`y`$ and put
```math
 t=(y-D)/2,\qquad s=\max(0,\max_B d-t),\qquad
 b=|\{v\in A:d(v)\ge D\}|.
```
For $`i\in B`$ let $`q_i=d_B(i)`$ and $`m_i=a-d_A(i)`$. Call an edge $`ij`$ inside $`B`$ exceptional if $`d_i+d_j\gt2t`$.

**Theorem.** Suppose all triangles have degree sum at most $`y`$. If every endpoint $`i`$ of an exceptional edge satisfies
```math
 q_i+3s\le b,
```
then the graph has at most $`n^2/4`$ edges. In particular it suffices to bound the maximum internal degree of $`B`$ by $`b-3s`$.

In fact the following condition alone suffices for the edge-count conclusion, without any triangle hypothesis. On every exceptional edge require
```math
 m_i+m_j\ge \max(q_i,q_j)+3s . \tag{1}
```
Indeed under the triangle hypothesis the two endpoints together miss every vertex of $`A`$ with degree at least $`D`$, so $`m_i+m_j\ge b`$. The theorem follows from the stronger assertion. At the [limiting construction](extremizers.md), taking $`A`$ to be the maximum class, the maximum internal degree in $`B`$ is about $`0.2471`$, $`3s`$ is about $`0.0978`$ and $`b`$ is about $`0.4273`$.

## A signed count

We have $`q_i=d_i-a+m_i`$ and $`M=\int_B m=a(k-D)`$. Let $`-\rho\le\phi_i\le\rho`$ be any weights on $`B`$ such that a positive sum $`\phi_i+\phi_j`$ on an internal edge implies that edge is exceptional. For $`s\gt0`$, (1) gives
```math
 \int_B q\phi\le
 \int_B \frac{q_i m_i}{q_i+3s}(\rho+\phi_i). \tag{2}
```
In fact on an exceptional edge
```math
 (\phi_i+\phi_j)_+
 \le \frac{m_i}{q_i+3s}(\rho+\phi_i)
   +\frac{m_j}{q_j+3s}(\rho+\phi_j),
```
since the two fractions sum to at least one, and each parenthesis dominates the left side. Sum over unordered edges with mass $`1/n^2`$. The same formula holds for $`s=0`$ with an isolated vertex contributing zero.

If $`t\le a`$, take $`\phi_i=\mathop{\mathrm{sgn}}(d_i-a)`$ and $`\rho=1`$. Then $`(d_i-a)\phi_i\ge d_i-a`$, and (2) gives $`\int_B(d-a)\le M`$. The total mean degree is at most $`aD+ak+M=2ak\le1/2`$.

Henceforth $`c=t-a\gt0`$. Write $`z_i=d_i-t`$. We shall prove
```math
 \int_B z\le\frac{s}{c+s}M-\min(2s^2,7sc). \tag{3}
```
For $`s=0`$ this is immediate. For $`s\gt0`$, put $`\rho=s/(c+s)`$, $`f(u)=u/(c+u)`$ for $`u\ge0`$ and
```math
 \phi_i=\mathop{\mathrm{sgn}}(z_i) f(\min(|z_i|,s)).
```
Oddness and monotonicity ensure the sign condition. Since $`q_i=c+z_i+m_i`$, (2) gives
```math
 \rho M-\int_B z\ge \int_B J_i,\qquad
 J_i=(c+z_i)\phi_i-z_i+
   \frac{3s m_i}{q_i+3s}(\rho+\phi_i). \tag{4}
```
The first two terms together vanish for $`z_i\ge0`$. For $`z_i=-u`$ with $`0\le u\le s`$ they give $`2u f(u)`$, and for $`u\ge s`$ they give $`2s\rho+(1+\rho)(u-s)`$. Thus $`J_i\ge0`$ throughout.

## Using one largest vertex of the complement

Choose $`j\in B`$ with $`z_j=s`$, and put
```math
 R=\frac{c+s}{q_j}=\frac{c+s}{c+s+m_j}\le1,\qquad
 C=c/s,\qquad \mu=\min(1,7C/2).
```
We claim that every internal neighbor $`i`$ of $`j`$ has $`J_i\ge2s\rho R\mu`$. Integration over these neighbors then gives (3), since $`q_j R=c+s`$.

The claim already holds if $`z_i\le-s`$. Otherwise the edge is exceptional. Write $`b'=\max(q_i,q_j)+3s`$. We have
```math
 \frac{m_i}{q_i+3s}\ge\frac{m_i}{b'}\ge1-\frac{m_j}{b'}
 \ge1-\frac{m_j}{q_j}=R .
```
Also $`q_i+q_j=m_i+m_j+2c+z_i+s\gt b'+2c`$, so $`q_j\gt 2c+3s`$ and
```math
 R\le R_0=(C+1)/(2C+3).
```
If $`z_i\ge0`$, the last term of (4) alone gives at least $`3s\rho R`$. For $`z_i=-u`$ with $`0\le u\le s`$, it suffices to check
```math
 2u f(u)+3sR(\rho-f(u))\ge 2s\rho R\mu .
```
With $`x=u/s`$, after clearing positive factors the difference is
```math
 2(C+1)x^2+R\big(3C(1-x)-2\mu(C+x)\big).
```
It is affine in $`R`$ and nonnegative at zero. At $`R_0`$ its discriminant in $`x`$, multiplied by $`(2C+3)^2/(C+1)^2`$, is
```math
 \begin{cases}
 -(C+2)(7C-2) & C\ge 2/7,
 \\ 4C(4C+9)(7C-2)& C\le 2/7 .
 \end{cases}
```
Both are nonpositive on their intervals. This proves the claim.

## The scalar conclusion

Equation (3) bounds the mean degree by
```math
 2a(1-a)+(1-a)c-M/L-\min(2s^2,7sc),
 \qquad L=1+s/c .
```
Here $`M=a(1+a+2c-y)`$ and the domain conditions of the [sharp scalar estimate](optimization.md) follow from $`M\ge0`$ and $`D\ge1/2`$. For $`L\le9/2`$ the estimate applies directly.

For $`L\ge9/2`$ use the same quadratic $`Fa+c-Ua^2-Vac-Wc^2`$, with
```math
 F=2+(y-1)/L,\qquad U=2+1/L,\qquad V=1+2/L,\qquad W=7(L-1).
```
It is strictly concave since $`4UW\gt V^2`$. To bound its unconstrained maximum by $`1/2`$, put $`\delta=3/2-y`$, $`h=L-9/2`$ and expand
```math
\begin{aligned}
 &L^2\big(4UW-V^2-2(WF^2+U-VF)\big)
 \\ &\qquad=(56\delta-1)h^2+
 (460\delta-14\delta^2-19/2)h+
 918\delta-49\delta^2-21 .
\end{aligned}
```
All coefficients are positive for $`0.036\lt\delta\lt0.037`$, as needed.

**Scope.** This is a written partial theorem with [symbolic checks](check_charges.py). No independent review or Lean verification is claimed. In particular the argument does not yet rule out exceptional edges that violate (1) for every independent set of mean degree at least $`1/2`$.
