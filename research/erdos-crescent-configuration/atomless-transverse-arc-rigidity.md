# Atomless smooth arcs with transverse chords need no density assumption

**Erdős #217, issue #1188. Partial obstruction.** Let a normalized sequence of planar general-position crescents converge weakly to an atomless law supported on a compact simple unit-speed $`C^4`$ arc. Assume that for $`u<v`$ the chord function $`D(u,v)=|\gamma(u)-\gamma(v)|`$ satisfies $`\partial_u D(u,v)<0<\partial_v D(u,v)`$, including one-sided derivatives at arc endpoints. Then the law is uniform on a straight or circular subarc. This removes the $`L^2`$ assumption of [smooth arc rigidity](smooth-arc-limit-rigidity.md) under a strengthened chord hypothesis. Tangents lying in a cone of aperture strictly below $`\pi/2`$ still suffice.

## Minority-side transport at the median

Use the increasing-parameter directed matching reduction from [smooth arc rigidity](smooth-arc-limit-rigidity.md). Retain all colors at this stage. Each retained color has at most one edge on each side of any vertex. As in [atomless line rigidity](atomless-line-limit-rigidity.md), the lower bound $`\sum_j(2j-n)_+-o(n^2)=n^2/4-o(n^2)`$ for pins and the upper bound $`\sum_i\min(i-1,N-i)=n^2/4+o(n^2)`$ imply that all but $`o(n^2)`$ minority-side edges participate in retained pins at their apex. Here $`N=n-o(n)`$ counts the retained points. Both bounds count incidences, not distinct bases.

Let $`[a,b]`$ be the convex hull of the support in arclength coordinates. Let $`m`$ be the upper support endpoint of the lower half of the law $`\mu`$. By atomlessness there is mass $`1/2`$ strictly below $`m`$, and also mass $`1/2`$ strictly above $`m`$. For $`\mu`$-almost every $`x<m`$ we obtain the submeasure domination
```math
 (R_x)_*(\mu|_{[a,x)})\ \le\ \mu|_{(x,b]},
 \qquad D(y,x)=D(x,R_x(y)),\quad R_x(y)>x .
```
The reflection is defined wherever the indicated equal chord exists. To prove the domination, record the parameter triple (apex, earlier endpoint, later endpoint) of each retained pin below the median, with weight $`1/n^2`$. Its first two coordinates converge to the product law restricted to earlier endpoints at lower-half apices. Its first and third coordinates are dominated by the empirical product law before passage to the limit, since a pair of vertices in these positions determines its color and hence at most one retained pin. In the limit the closed equal-chord condition holds; zero chord and parameter ties carry no mass because the first two coordinates have atomless product law. Strict chord monotonicity makes the third coordinate unique. Disintegration, or testing rectangles against a countable determining family of later-coordinate intervals, proves the claim.

Take good $`x\uparrow m`$, using the definition of $`m`$. The dominated submeasures converge along a subsequence by compactness. The equal-chord relation and the weak convergence of $`\mu|_{[a,x)}`$ give the same domination at $`m`$, with equality because the two halves have equal mass. This argument does not assume a density. In particular there is no gap adjacent to the median on either side, and equal-chord reflection maps $`[a,m]`$ onto $`[m,b]`$: the weakest and strongest chords in the two half-laws are the same, by equality of their distributions and strict monotonicity. Write $`R_m`$ also for the decreasing inverse mapping from the upper to the lower half.

## A positive weighted derivative rules out singular mass

For good $`x=m-h`$ close to $`m`$, compose $`R_x`$ with $`R_m`$ on compact subintervals of $`(a,m)`$. On each such compact subinterval the composition $`T_h=R_m\circ R_{m-h}`$ is well defined for small $`h`$, and
```math
 T_h(y)=y+h\,v(y)+o(h),\qquad
 v(y)=-R_m'(R_m(y))\left.\partial_x R_x(y)\right|_{x=m}>0.
```
The error is uniform on the compact subinterval by the implicit function theorem. In fact $`\partial_xR_x(y)`$ is the sum of the two positive rates at which moving the apex changes the left and right chords in opposite directions, divided by the positive right endpoint chord derivative. All these are bounded above and below away from zero, uniformly for ordered distinct endpoints on $`[a,b]`$: off the diagonal this follows from compactness and the strict derivative hypotheses, and on approach to the diagonal their magnitudes approach 1. Consequently $`v`$ is continuous and bounded between positive constants.

For any nonnegative smooth $`\phi`$ compactly supported in $`(a,m)`$, choose a compact interval $`K\subset(a,m)`$ containing its support in the interior. For small $`h`$ the image $`R_{m-h}(K)`$ lies in $`(m,b)`$. Reflection domination for $`x`$ followed by median reflection equality gives $`(T_h)_*(\mu|_K)\le\mu|_{[a,m)}`$. Subtract $`\int_K\phi\,d\mu=\int\phi\,d\mu`$, divide by $`h`$, and let good $`h\downarrow0`$. This yields $`\int\phi'v\,d\mu\le0`$. Thus the distributional derivative of $`v\mu`$ is nonnegative on $`(a,m)`$. Equivalently $`v\mu=g(y)\,dy`$ there, with $`g`$ a nonnegative nondecreasing function: convolution with nonnegative smooth approximate identities produces nondecreasing functions, locally bounded by the total mass divided by the length of an available interval on their right, and a subsequence converges locally in $`L^1`$. Division by $`v`$ gives a density bounded away from the median on the lower half, including near $`a`$. The median reflection is bi-Lipschitz by the same derivative bounds, so the density is bounded away from $`m`$ on the upper half as well. Atomlessness disposes of the endpoints and median.

## The rank prefix rules out an unbounded median peak

Let $`M(s)=\sup_z\mu((z-s,z])`$. Any chord coupling of length $`d>0`$ moves each unit of mass to the right by at least $`d`$ in arclength. The available mass for second endpoints at most $`z`$ exceeds the available mass of their possible first endpoints by $`\mu((z-d,z])`$. So $`1-C(d)\ge M(d)`$, where $`C`$ is the chord-transport cap. Write $`c(s)=\max_{d\ge s}C(d)`$. Since $`M`$ is increasing, the prefix bound from [smooth arc rigidity](smooth-arc-limit-rigidity.md) gives
```math
 \Pr(D(X,Y)\le s)\ \ge\ 1-c(s)^2\ \ge\ M(s).
```
Here the chord law has no atom at $`s`$ by strict chord monotonicity and atomlessness.

If the density were essentially unbounded, Lebesgue differentiation at points of arbitrarily large density would give $`M(s)/s\to\infty`$. For small $`s`$, a chord at most $`s`$ has arclength offset at most $`s+O(s^3)`$ by compactness, injectivity and the local chord expansion. Conditional on the first endpoint, the possible second parameters lie in an interval coverable with three intervals of length $`s`$. Fix $`\delta>0`$. If the first parameter is within $`\delta`$ of $`m`$, the conditional chord probability is at most $`3M(s)`$. Otherwise all possible second parameters lie at least $`\delta/2`$ from $`m`$ for small enough $`s`$, so their probability is $`O_\delta(s)`$. Hence
```math
 \limsup_{s\downarrow0}\Pr(D(X,Y)\le s)/M(s)
 \ \le\ 3\mu([m-\delta,m+\delta]).
```
Sending $`\delta\downarrow0`$ contradicts the prefix lower bound. Thus the density is bounded and in $`L^2`$. The previous smooth-arc transport and cubic curvature argument now applies, giving the claimed straight or circular uniform limit.

The argument needs a single ordered arc and does not apply directly at chord tangencies, to limits with atoms, or to an unrestricted planar limit. It does not exclude finite general-position configurations approaching the surviving arcs.
