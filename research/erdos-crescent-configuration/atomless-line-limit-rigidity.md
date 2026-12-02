# Every compact atomless line limit is uniform

**Erdős #217, issue #1188. Partial obstruction.** If a sequence of planar general-position crescents, after similarities, has an atomless weak limit supported on a compact subset of a line, the limit must be uniform on an interval. This removes both the absolute-continuity and square-integrability assumptions of [line-limit L² rigidity](line-limit-l2-rigidity.md). It is still only a condition on a class of limits.

## Almost every minority-side edge has an isosceles partner

Use the [line-limit matching reduction](weak-limit-base-support.md#an-atomless-line-limit-has-an-overlap-cap-on-original-rank). After deleting $`o(n)`$ vertices and $`o(n^2)`$ edges, orient by increasing projection (breaking ties in an arbitrary fixed order). At each exact color each retained vertex has at most one incoming and one outgoing edge. Every surviving pin uses one neighbor on each side of its apex. Do not discard any additional colors here.

The total number of surviving pins is at least $`n^2/4-o(n^2)`$. At the color of original rank $`j`$, summing $`\binom{d}{2}\ge d-1`$ gives at least $`(2j-n)_+`$ minus twice the number of deleted edges of that color; summing produces the bound. For the upper bound, if an apex is at index $`i`$ among the surviving vertices in increasing projection order, its pins use distinct edges on each side, so it has at most $`\min(i-1,N-i)`$ pins where $`N=n-o(n)`$. The sum of these minima is $`n^2/4+o(n^2)`$. The upper and lower bounds coincide to leading order. Thus across the lower half of vertices all but $`o(n^2)`$ of the edges to earlier indices are legs of surviving pins at those vertices. Across the upper half all but $`o(n^2)`$ of their edges to later indices are such legs. These statements include the initially deleted edges in the exceptional mass; deleting a vertex changes the ambient edge set by $`o(n^2)`$.

## Reflection dominance around almost every lower-half apex

Identify the line with the real axis and write $`\mu`$ for the atomless limit. Choose any median $`m`$, so the two open half-lines have mass $`1/2`$ each. For a lower-half vertex of projected location $`x`$, record its preceding neighbor $`y`$ and the reflected-side neighbor $`z`$ in every surviving pin with apex $`x`$. Normalize counting measure by $`n^2`$. By minority saturation the projected $`(x,y)`$-marginal tends to
```math
 \mu(dx)\mu(dy)\mathbf 1_{\{y\lt x,\ x\lt m\}}.
```
To justify the median restriction, the set of vertices with projection $`<m`$ differs from the empirical lower half by $`o(n)`$, by atomlessness at $`m`$. Also finite ties in projection, and a shrinking diagonal strip, have $`o(n^2)`$ pairs in the atomless product limit. Each $`(x,z)`$ vertex pair is used at most once, because its edge fixes the color and there is at most one incoming edge of that color. Thus the limiting $`(x,z)`$-marginal is dominated by $`\mu\otimes\mu`$.

All limit triples have $`z=2x-y`$: on the thin line strip each length differs from the axial separation by $`o(1)`$, and the left and right legs have the same length. The triple measures are tight, after removing the $`o(n)`$ vertices outside a shrinking neighborhood of the compact support. Hence, for $`\mu`$-almost every $`x<m`$,
```math
 (y\mapsto 2x-y)_*\big(\mu|_{(-\infty,x)}\big)\le\mu .
```
For a formal passage from the joint domination to this conditional statement, test it on every rectangle with arbitrary measurable first coordinate set and a second coordinate interval having rational endpoints. Remove the joint null exceptional set for that countable interval family, and extend by the monotone class theorem.

Let $`l`$ be the upper support endpoint of the lower-half submeasure. Good $`x`$ can approach $`l`$ from below. Since $`\mu`$ has no atom at $`l`$, the inequality passes to the limit and gives reflection of the entire lower half into $`\mu|_{(l,\infty)}`$. Both measures have mass $`1/2`$, so this is equality. It implies that $`\mu`$ is symmetric about $`l`$ and that its upper half has support arbitrarily close to $`l`$. In particular no gap of medians remains; write $`m=l`$.

## The limit is absolutely continuous and unimodal

Compose the preceding reflection dominance with the symmetry about $`m`$. For good $`x<m`$, it gives
```math
 (y\mapsto y+t)_*\big(\mu|_{(-\infty,x)}\big)\le\mu,\qquad t=2(m-x)>0.
```
Choose good $`x\uparrow m`$. For any nonnegative smooth test function $`\phi`$ of compact support strictly to the left of $`m`$, for all sufficiently small such $`t`$, the support of $`y\mapsto\phi(y+t)`$ lies to the left of $`x`$. Thus
```math
 \int \phi(y+t)\,d\mu(y)\le\int\phi(y)\,d\mu(y).
```
Divide the difference by $`t`$ and take the limit: $`\int\phi'\,d\mu\le0`$. In other words the distributional derivative of $`\mu`$ is nonnegative on $`(-\infty,m)`$.

This implies that $`\mu`$ on this half-line has a nondecreasing density. One elementary justification is to convolve with smooth nonnegative approximate identities supported in $`[-\epsilon,\epsilon]`$. The nonnegative convolution densities are nondecreasing on $`(-\infty,m-\epsilon)`$. On every compact interval strictly below $`m`$ their sup norms are bounded uniformly for small $`\epsilon`$, since a fixed length interval to their right still lies below $`m-\epsilon`$ and the total mass is one. The subsequence selection principle for bounded monotone functions, followed by dominated convergence on compact intervals, produces a nondecreasing density for the weak limit. Symmetry gives the reflected density on the right. Atomlessness rules out any remaining mass at $`m`$. Thus $`f`$ is a symmetric unimodal density, increasing toward $`m`$, potentially unbounded only there.

## A central blow-up would violate the prefix bound

Translate $`m`$ to zero and define $`L(d)=\mu([-d/2,d/2])`$. For a symmetric unimodal density the overlap is $`C(d)=1-L(d)`$ at $`d\ge0`$: the two shifted densities reverse their order at the midpoint of their centers. In particular $`C`$ is nonincreasing. Apply the rank-prefix bound to the distance tail $`[d,W]`$, where $`W`$ is the diameter of the support. There are no point masses in the difference law, so it gives
```math
 \Pr(|X-Y|\le d)\ge 1-(1-L(d))^2 .
```

If $`f`$ is unbounded, then monotonicity gives $`L(d)/d\to\infty`$. Fix $`a>0`$ and take $`d<a/2`$. For $`|X|\le a`$ the conditional probability of $`|X-Y|\le d`$ is at most $`L(2d)\le 2L(d)`$, since the centered interval maximizes mass and average density decreases away from zero. For $`|X|>a`$ it is $`O_a(d)`$ by boundedness of $`f`$ away from zero. Thus
```math
 \limsup_{d\downarrow0}\frac{\Pr(|X-Y|\le d)}{L(d)}
 \le 2\mu([-a,a]).
```
Letting $`a\downarrow0`$ gives zero, contradicting the preceding lower bound whose ratio tends to two. Therefore $`f`$ is bounded. In particular $`f\in L^2`$, and [the translation variation argument](line-limit-l2-rigidity.md) now forces $`f`$ to be uniform on an interval.

Uniform line limits themselves are not excluded: exactly collinear equally spaced sets demonstrate compatibility of the leading-order spectra, though they fail general position. This proof does not reduce a general crescent sequence to an atomless line limit, rule out laws with atoms, or resolve the full conjecture.
