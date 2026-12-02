# Weighted three-term progressions forced on angular grid sites

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Unlike [sparse-phase stability](sparse-phase-stability.md), this obstruction does not require equal cluster sizes, even approximately, or positive density of occupied slots. It is a necessary condition on a hypothetical near-floor sequence, not a complete inverse theorem.

## Weighted reflection bound

Let $`\mu`$ be a finitely supported probability on an abelian group, with support $`S`$. For each $`x\in S`$ let $`\nu_x`$ be the law of a fair sign times $`Y-x`$, $`Y\sim\mu`$. Suppose their pairwise total variation distances are at most $`\varepsilon`$. Define
```math
 a(h)=\sum_{v}\mu(v)\,1_S(v+h)1_S(v-h).
```
This is the $`\mu`$-mass of support points that are middle terms of a three-term progression of step $`h`$, counting coincident terms if the step has order at most two. The endpoint conditions are membership tests, not weights.

For $`x,y\in S`$, write $`h=y-x`$, and $`R_{x+y}(v)=x+y-v`$. Then
```math
 \|\mu-(R_{x+y})_*\mu\|_{\rm TV}\le a(h)+4\varepsilon . \tag{1}
```
Indeed write $`D(v)=\mu(x+v)-\mu(y-v)`$. Reflection interchanges its positive and negative parts, so the left hand side is the sum of $`D(v)`$ over the places where it is positive. Moreover the exact identity
```math
 D(v+h)-D(v)=2(\nu_y(v)-\nu_x(v))
```
gives $`\sum_v|D(v+h)-D(v)|\le4\varepsilon`$. A positive position with **both** its neighbors positive has $`x+v\pm h\in S`$, and its positive value is at most $`\mu(x+v)`$. The sum of such interior positive positions is at most $`a(h)`$. At every other positive position choose one adjacent nonpositive position; the absolute change across that edge is at least the original positive value. These chosen changes are distinct in the sum over edges $`v\mapsto v+h`$: such an edge has only one positive endpoint. If $`h`$ has order two one may choose either oriented edge when the two neighbors coincide; the same argument works. If $`h=0`$ there are no boundary positions. This proves (1).

For any $`x,y,z\in S`$, compose the reflections about $`x+y`$ and $`x+z`$; their composition is the translation by $`y-z`$, in the proper order. By invariance of TV under bijections and the triangle inequality,
```math
 \|\mu-(\tau_{y-z})_*\mu\|_{\rm TV}
 \le a(x-y)+a(x-z)+8\varepsilon .
```
If $`\|\mu-(\tau_h)_*\mu\|_{\rm TV}\le u`$, then $`\mu(S+h)`$ and $`\mu(S-h)`$ are both at least $`1-u`$, since the translated probabilities are supported on the corresponding translates and inverse translation preserves TV. Hence $`a(h)\ge1-2u`$. Combining gives the pointwise inequality
```math
 a(y-z)+2a(x-y)+2a(x-z)\ge 1-16\varepsilon . \tag{2}
```
In particular, for independent $`X,Y,Z\sim\mu`$,
```math
 \Pr(Z+(X-Y)\in S,\ Z-(X-Y)\in S)
 =\mathbb E\,a(X-Y)\ \ge\ (1-16\varepsilon)/5 . \tag{3}
```
No minimum atom size, density bound or ambient group size occurs. The expression is not the ordinary count of progressions in $`S`$: only the middle term and the two pins used to choose the step are sampled by point mass. For example (2) also implies that on an exactly progression-free support in a cyclic group, for $`\varepsilon<1/16`$ there cannot be three pins with all three pair differences of order greater than two.

## Planar transfer, even for arbitrary sparse weights

Consider a sequence of finite isosceles-free sets assigned to the vertices of unit regular $`K`$-gons, $`K\to\infty`$, within $`o(1/K)`$ of the assigned vertices. Assume $`n\to\infty`$ and at least two occupied sites and write $`S\subset\mathbb Z/K\mathbb Z`$ for the occupied sites and $`\mu(i)=|A_i|/n`$. Then
```math
 \Delta/n\to1\quad\Longrightarrow\quad
 \liminf\ \Pr(Z\pm(X-Y)\in S)\ge 1/5. \tag{4}
```
There is no occupancy bound in (4); in particular the average site size can tend to infinity while the fraction of occupied sites tends to zero.

Suppose $`\Delta/n\to1`$. The grid-normalized empirical point measures converge weakly to uniform circle measure, by the [near-floor circle theorem](finite-near-floor-limits.md) and the [diameter check for sparse grid fits](sparse-phase-stability.md#geometric-transfer-even-if-most-grid-slots-are-empty). Here the diameter cannot go to zero: two occupied slots give diameter $`\gg 1/K`$; if the diameter went to zero, after diameter normalization the $`o(1/K)`$ errors vanish and the occupied arc flattens to a line, contradicting the circle theorem. Subsequence limits in the grid coordinates then have full circular support on the grid circle. Replacing point positions by assigned vertices preserves this weak convergence. Consequently the supremum of $`\mu`$-mass of an arc of width $`o(1)`$ tends to zero (use a finite covering by fixed short arcs first).

All unsigned offsets except in two shrinking neighborhoods of the endpoints of $`[0,K/2]`$ have disjoint exclusive squared-chord bands: omit a fraction $`\delta_K\to0`$ slowly enough that the squared-chord spacing $`\gg\delta_K/K`$ on these offsets exceeds the error in both neighboring bands. At any fixed pin the mass of points assigned to the discarded unsigned offsets is $`o(1)`$, uniformly in the pin, by the short-arc observation, regardless of slot populations. Each pin has $`n-1`$ distinct distances; with the common self-label zero adjoined its exact pinned law is uniform on its $`n`$ labels. Its TV distance from any other pinned law is at most $`(\Delta-n+1)/n=o(1)`$. Push forward the exclusive labels to unsigned offsets and then split each unsigned offset into its two fair signed labels. Restore the discarded parts at a uniform TV cost $`o(1)`$. These are precisely the laws $`\nu_x`$, to within that error, for every occupied slot $`x`$. Apply (3) to prove (4).

For example, any sequence with weighted probability on the left of (4) at most $`1/5-\gamma`$, for fixed $`\gamma>0`$, is excluded from the near-floor regime. This gives a fixed positive distance gap for that class by subsequence selection; by diagonal contradiction it also tolerates a sufficiently small fixed multiple of the site spacing in the fit, with thresholds depending on $`\gamma`$. It does not show that hypothetical counterexamples must have sparse progressions. Uniform measures on one or two cosets already have many such progressions and are consistent with (2). Nor does (4) approach the desired superlinear bound for unrestricted configurations.

**Check.** An exact integer-weight checker verified (1) and (3) on 8,371 nonempty cyclic inventories of orders 2 through 8; the proof above does not depend on the test.
