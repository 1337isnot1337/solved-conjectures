# Optimal bounds for a single coordinate

This is a reduction for [Kusner's conjecture](README.md). The nested cuts go back to Koolen, Laurent and Schrijver. The weighted identity and the use of a Dirichlet integral follow Gallinger, Sections 2–4, linked on the [source page](README.md). Here we optimize on the actual knots, including ties. The same formula accepts arbitrary linear objectives on the gaps. This gives an exact test involving all coordinates at the end of the note.

## Normalization

Suppose $`m\ge2`$ labelled points $`y_i`$ satisfy
```math
\|y_i-y_k\|_1=r_i+r_k\qquad (i\ne k),\qquad r_i>0.
```
The original unit-distance problem takes every $`r_i=1/2`$. The formulation also allows unequal radii after removing unique terminal gaps.

Write $`\mu_i=1/r_i`$, $`T=\sum_i\mu_i`$ and $`p_i=\mu_i/T`$. For a coordinate, sort the labels by value, taking tied values in one group. Let
```math
0=t_0\lt t_1\lt\cdots\lt t_s\lt t_{s+1}=1
```
be the cumulative probabilities after each group, including the two boundary knots. Each interior knot has a prefix $`S_k`$ and a weight $`w_k`$ equal to $`T`$ times the next gap. Write $`q(t)=t(1-t)`$. A coordinate with no gaps contributes zero throughout.

For any real $`z_i`$ of sum zero,
```math
\sum_{j,k}w_{jk}\left(\sum_{i\in S_{jk}}z_i\right)^2
=\sum_i \frac{z_i^2}{p_i}.
\tag{1}
```
Indeed, evaluate $`-T\sum_{i<h}z_i z_h\|y_i-y_h\|_1`$ first by the cuts and then by the radii. With $`z_i=\sqrt{p_i}\,v_i`$, this is a decomposition of the identity on $`H=(\sqrt p)^\perp`$ into positive operators $`w_{jk}a_{jk}a_{jk}^{\mathsf T}`$, where
```math
(a_{jk})_i=\sqrt{p_i}\,(\mathbf{1}_{i\in S_{jk}}-t_{jk}).
```
Taking traces gives $`\sum_{j,k}w_{jk}q(t_{jk})=m-1`$.

For a single coordinate, put $`g_0=g_{s+1}=0`$ and
```math
D(g)=\sum_{k=1}^{s+1}\frac{(g_k-g_{k-1})^2}{t_k-t_{k-1}}.
```
The entire restriction that the operator from that coordinate be at most the identity is
```math
\sum_{k=1}^s w_k g_k^2\le D(g)\qquad\text{for every }g.
\tag{2}
```
In fact, with fixed prefix sums $`g_k`$, the minimum of the right side of (1) is $`D(g)`$. Cauchy–Schwarz gives the minimum separately within each group, attained by distributing each increment in proportion to the probabilities.

## Exact optimization

Let $`b_1,\ldots,b_s`$ be arbitrary real numbers and $`L\ge0`$ a bound on the scaled span. For $`\lambda\ge0`$, let $`h^\lambda`$ be the least concave majorant on the knots of
```math
h_0=h_{s+1}=0,\qquad h_k=\sqrt{\max(b_k-\lambda,0)}.
```
Use linear interpolation between consecutive knots. The following equality is for the single-coordinate relaxation.
```math
\boxed{\displaystyle
\max_{\substack{w\ge0,\ \sum w_k\le L\\ \text{(2) holds}}}
\sum_k b_k w_k
=\min_{\lambda\ge0}\{\lambda L+D(h^\lambda)\}.}
\tag{3}
```
In particular, $`b_k=q(t_k)`$ gives the exact maximum trace for this relaxation.

**Proof.** Write $`A`$ for the matrix of $`D`$ on the interior knots, so $`(Ah)_k`$ is the decrease of slope at knot $`k`$. Fix $`\lambda`$ and temporarily omit the span constraint. Substitution of $`h=h^\lambda`$ into (2) bounds $`\sum_k (b_k-\lambda)w_k`$ by $`D(h)`$.

If the obstacle vanishes everywhere, zero weights attain the bound. Otherwise $`h`$ is positive at every interior knot. Take
```math
w_k=\frac{(Ah)_k}{h_k}.
```
Concavity gives nonnegativity. Positive weights occur only at contacts with the obstacle because a strict downward change of slope away from contact could be reduced by lowering that knot. For every test vector,
```math
D(g)-\sum_k w_k g_k^2=
\sum_{k=1}^{s-1}\frac{h_k h_{k+1}}{t_{k+1}-t_k}
\left(\frac{g_k}{h_k}-\frac{g_{k+1}}{h_{k+1}}\right)^2 .
```
Expansion proves the identity, with the two boundary contributions absorbed into $`Ah`$. Hence (2) holds, and summing only over contacts gives equality for the shifted objective.

To restore the span constraint, let $`V(L)`$ denote the left side of (3). The feasible weights without that constraint form a compact convex set by (2) applied to the coordinate vectors. Thus $`V`$ is finite, nondecreasing and concave by mixing feasible weights. At $`L>0`$ choose a supporting slope $`\lambda\ge0`$. Every feasible $`w`$ for (2) with sum $`u`$ then satisfies
```math
\sum_k b_k w_k\le V(u)\le V(L)+\lambda(u-L).
```
Taking the maximum of the shifted objective proves $`D(h^\lambda)\le V(L)-\lambda L`$. The reverse bound follows from the test vector. At $`L=0`$ choose $`\lambda`$ larger than every $`b_k`$. This proves (3).

## A joint span and endpoint bound

Suppose the two extreme groups have probabilities at least $`a,b>0`$, with $`a+b\le1`$. For $`0\le\lambda\lt1/4`$, put
```math
d=\sqrt{1-4\lambda},\qquad
c(x)=\max(x,2\lambda),\qquad
J_\lambda(x)=\frac12-\frac{\lambda}{c(x)}
+\frac d2\,\mathop{\mathrm{arctanh}}\left(\frac{1-2c(x)}d\right).
```
For $`a,b\le1/2`$ one has
```math
\sum_k w_k q(t_k)\le
\lambda L+J_\lambda(a)+J_\lambda(b).
\tag{4}
```
To see this, take $`F(t)=\sqrt{q(t)-\lambda}`$ from $`c(a)`$ to $`1-c(b)`$, extending by lines to the endpoints of the unit interval. If $`c(a)>a`$ the left line is tangent at $`2\lambda`$, hence dominates the positive obstacle to its left. If $`c(a)=a`$ there is no knot below $`a`$ to check. Reflection handles the right. Use $`F`$ in (2) and bound each squared chord slope times interval length by the integral of the squared derivative. On the left half the integral is
```math
\frac{q(c)-\lambda}{c}+\int_c^{1/2}
\frac{(1-2t)^2}{4(q(t)-\lambda)}\,dt=J_\lambda(a),\qquad c=c(a).
```
The substitution $`u=1-2t`$ gives the displayed expression. The right half gives $`J_\lambda(b)`$. If the knots are known one can keep the chord energies, gaining exactly the integrated squared deviation of the derivative from its interval averages. Gallinger's endpoint bound occurs at $`\lambda=0`$ and his span bound when both junctions are tangencies.

## What still needs to be shown

Take prescribed weak orders and scaled span caps $`L_j`$ for all coordinates. For a symmetric operator $`B`$ on $`H`$ use the coefficients
```math
b_{jk}=a_{jk}^{\mathsf T}B a_{jk}
```
in (3), calling the resulting maxima $`V_j(B)`$. The star distances can be realized with those orders, allowing additional ties, and within the caps if and only if
```math
\mathop{\mathrm{tr}} B\le\sum_j V_j(B)\qquad
\text{for every symmetric }B.
\tag{5}
```
Indeed the possible sums of coordinate operators satisfying the separate restrictions form a compact convex set. Its support function at $`B`$ is the right side of (5) by (3). Separation gives precisely the condition for the identity on $`H`$ to belong to the set. Conversely an identity decomposition gives the distances by taking $`z=e_i-e_h`$ in (1) and reading the gaps as $`w_{jk}/T`$.

Testing $`B=I`$ only controls the sum of the traces. For a proof by this method in all dimensions one would need to exclude every order family for $`m=2d+1`$. Formula (3) alone need not give a trace obstruction, and (5) has no uniform separating operator supplied here.
