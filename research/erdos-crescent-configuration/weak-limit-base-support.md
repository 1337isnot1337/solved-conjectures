# Weak-limit base support and rigidity of log-concave line limits

**Erdős #217, issue #1188. Partial obstruction without finitely many clusters.** Tight realizations have a necessary support condition for their isosceles bases. In the special case of a compact atomless line limit there is also a rank-prefix overlap bound. If the line limit has a log-concave density, that bound forces the density to be uniform. This is a restriction on limits of planar crescents, not an assertion that the finite points are collinear.

## General support inequality

For a sequence of crescents, translate and scale by similarities so that the empirical probability laws converge weakly to $`\mu`$ with compact support $`K`$. Then
```math
 (\mu\otimes\mu)\bigl\{(x,y)\in K^2:\ \exists z\in K,\ |x-z|=|y-z|\bigr\}
 \ \ge\ 1/4.
```
Delete the $`o(n)`$ vertices outside a slowly shrinking neighborhood of $`K`$. This is possible since for any fixed positive width the neighborhood has limiting measure one. As in [coarse isosceles concentration](coarse-isosceles-concentration.md), the retained exact isosceles count is at least $`n^2/4-o(n^2)`$ by summing $`(2j-n)_+`$ over the original ranks. The per-color edge loss is $`o(n)`$ uniformly by the degree-three cap.

Put mass $`1/(2n^2)`$ on each of the two orders of the base of each retained isosceles incidence. The resulting measure has mass at least $`1/4-o(1)`$, and is dominated by the empirical product law because a fixed unordered base has at most two apices. Any subsequential weak limit is dominated by $`\mu\otimes\mu`$. Its support lies in the set in braces, which is compact: limits of base endpoints and their witnesses lie in $`K`$, and the equidistance identity is closed. This proves the inequality. In particular an atomless line limit supported on a compact set with no nontrivial three-term arithmetic progression is impossible, because the only equidistant witness on a line is the midpoint and the diagonal of the product law has measure zero.

## An atomless line limit has an overlap cap on original rank

Suppose now that $`K`$ lies on a line and $`\mu`$ is atomless. Work in units along that line, identifying $`\mu`$ with its axial probability law. After deleting $`o(n)`$ vertices all the points are within distance $`\epsilon_n\to0`$ of the line. Orient edges at each exact length by increasing axial projection, breaking ties by vertex order. If an apex has two neighbors forward at the same length, the neighbors' projections differ by at most $`4\epsilon_n`$: each forward axial difference differs from the common length by at most $`2\epsilon_n`$. The same holds for two backward neighbors. By product convergence and atomlessness there are $`o(n^2)`$ unordered pairs in such projection strips, and each base has at most two apices in total. Remove at most $`o(n^2)`$ edges to give each vertex both indegree and outdegree at most one at each length, enforcing the two constraints in succession. A directed color is now a matching between two copies of the point set.

Also discard all colors losing more than $`\eta_n n`$ edges for sufficiently slowly vanishing $`\eta_n`$, at a cost $`o(n^2)`$. For a sequence of remaining lengths tending to $`d`$, any projected directed color-edge limit divided by $`n`$ has marginals dominated by $`\mu`$, is supported on $`y=x+d`$, and has mass equal to any subsequential limit of $`j/n`$ for those original ranks. Here the support uses the strip width tending to zero, and the division-by-$`n`$ measures are tight by their marginal bounds. Thus the normalized rank has limsup at most $`C(d)`$, the common-submeasure mass of $`\mu`$ and its translate by $`d`$. The overlap $`C`$ is upper semicontinuous by tightness of the maximizing common submeasures and weak passage of the two marginal dominations.

For any compact set $`T\subset[0,\infty)`$, therefore,
```math
 \Pr(|X-Y|\in T)\ \le\ \left(\sup_{d\in T}C(d)\right)^2
 \qquad (X,Y\ \text{independent of law }\mu).
```
Indeed the retained original rank associated to any length in a small neighborhood of $`T`$ is uniformly capped asymptotically by the maximum overlap on a slightly larger compact neighborhood, by the subsequence argument. The prefix through normalized rank $`c`$ contains at most $`(c^2/2+o(1))n^2`$ edges. The unordered product difference law is $`\tfrac12\mathop{\mathrm{law}}(|X-Y|)`$ in these units, so its factor $`1/2`$ cancels the prefix factor. Apply weak convergence to open neighborhoods then shrink to $`T`$, using upper semicontinuity and compactness. All edge deletions cost $`o(n^2)`$, so they do not change the limiting product law.

## Application to compact log-concave densities

Suppose $`\mu`$ has a log-concave density on a compact interval of positive span $`W`$. The single-law calculation in [square log-concave rigidity](square-logconcave-rigidity.md#edge-tails-for-one-law) gives, at all sufficiently short outer tails,
```math
 \Pr(|X-Y|\ge W-s)\ \ge\ \left(\sup_{W-s\le d\le W} C(d)\right)^2,
```
strictly if the density is not uniform. The comparison above with $`T=[W-s,W]`$ forces equality and hence uniformity. The calculation is the same one-dimensional endpoint-triangle inequality; it does not use the square geometry or convergence of two independent diagonal profiles. Uniform intervals do attain equality, so the first-order rank bound alone does not eliminate them. The argument does not force a planar crescent sequence to have any line limit, or resolve the unrestricted conjecture.
