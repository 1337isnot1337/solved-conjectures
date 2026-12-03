# The side band rules out capped squares with diffuse diagonals

**Erdős #217, issue #1188. Partial obstruction, not a solution.** Suppose four balanced separated clouds tend at the center scale to distinct square corners, there is a common tight smaller position scale, and one-sided degree-one caps on the two diagonals fill the low-rank prefix as in [square diagonal transport](square-diagonal-transport.md). Then every limiting side-axis projection is purely atomic. In particular this square model cannot have diffuse diagonal projections. The conclusion applies even when all four side pairs share one first-order length group, completing the diffuse-diagonal square branch left by the [two-pair argument](square-two-side-atomicity.md).

## Positive-rank-floor lemma

Use a first-order side-length group $`H`$, reference $`D_H`$, tight scale $`s`$, and limiting reference offsets $`b_e`$ as in [side-band extreme atoms](square-side-extreme-atoms.md). The proof there gives compact projected endpoint laws $`\sigma_e,\tau_e`$ for all pairs $`e`$ in $`H`$. The following upgrade only needs these laws to be compact, the first-order expansion, a uniform per-color degree cap, and a positive rank floor after deleting $`o(m^2)`$ edges. In the square the degree cap is three and the floor is $`(2-o(1))m`$.

Write each law as atomic plus diffuse, for example $`\sigma_e=\sigma_e^a+\sigma_e^c`$. Let $`\lambda`$ be the sum, over $`e\in H`$, of the images under $`T_e(x,y)=b_e+y-x`$ of the three product measures
```math
 \sigma_e^a\otimes\tau_e^c,\qquad
 \sigma_e^c\otimes\tau_e^a,\qquad
 \sigma_e^c\otimes\tau_e^c .
```
Each image is atomless by independence: condition on the other variable, then the diffuse variable gives zero mass to any designated point. Thus $`\lambda`$ is atomless.

Let $`S`$ be the countable set of offsets $`b_e+y-x`$ furnished by atom pairs $`x,y`$ of the corresponding endpoint laws. For any $`d\notin S`$ approached by a sequence of good colors, extract limiting projected edge measures for those colors in the pairs of $`H`$, divided by $`m`$. Other groups contribute $`o(m)`$ edges, since at a bounded offset from $`D_H`$ their edges must involve points of unbounded normalized displacement and each such point has bounded degree. The measures within $`H`$ are tight, have total mass at least the positive rank floor after division by $`m`$, and the measure for each $`e`$ is supported on $`T_e(x,y)=d`$. The first and second marginals are dominated by $`3\sigma_e,3\tau_e`$.

In fact the marginals are dominated by $`3\sigma_e^c,3\tau_e^c`$. For instance, if the first marginal charged a source atom $`x`$, the line constraint would force positive mass at the target coordinate $`d-b_e+x`$, which would have to be a target atom by domination. That would imply $`d\in S`$. This proves that no atom of the source law is charged; symmetrically no target atom is charged. No construction of diffuse vertex subsets or removal of same-cloud side pins is needed.

## The outer edge of the diffuse spectrum

Suppose $`\lambda\ne0`$ and put $`M=\max\mathop{\mathrm{supp}}\lambda`$, finite by compactness. Take $`d_k\to M`$ with $`d_k\in\mathop{\mathrm{supp}}\lambda\setminus S`$. Such points exist in every neighborhood of $`M`$, because $`\lambda`$ gives positive mass to the neighborhood and zero mass to $`S`$.

For each fixed $`k`$, $`d_k`$ is approached by good colors as the square size tends to infinity. Indeed the original full product offset laws converge, their sum dominates $`\lambda`$, and the good edges are obtained by removing only $`o(m^2)`$ edges. Every fixed neighborhood of $`d_k`$ therefore contains retained edges of good colors for all sufficiently large configurations; use neighborhoods shrinking sufficiently slowly. The good colors here are the high ranks losing at most $`\eta_m m`$ edges for a sufficiently slowly vanishing $`\eta_m`$, as in the extreme-atoms note.

For each $`d_k`$ use the preceding argument to produce a tuple of projected edge measures with total mass at least two in the limit (or the assumed positive floor in the lemma). Take a further weak limit as $`k\to\infty`$, using compactness of the fixed diffuse marginal laws. This second limit retains the same total lower bound and the same diffuse marginal domination, but the component for $`e`$ lies on $`T_e(x,y)=M`$.

For any pair where either diffuse part is zero, its component is already zero. Otherwise the support of the $`T_e`$-image of $`\sigma_e^c\otimes\tau_e^c`$ contains
```math
 M_e=b_e+\max\mathop{\mathrm{supp}}\tau_e^c-\min\mathop{\mathrm{supp}}\sigma_e^c
```
by the product support property, so $`M_e\le M`$. The line $`T_e=M`$ misses the product of the two diffuse supports if $`M_e<M`$, and meets it at just the extreme endpoint pair if $`M_e=M`$. The latter point cannot carry mass under the diffuse marginal domination. Every component of the second limit is therefore zero, contradicting the positive floor.

Hence $`\lambda=0`$. A diffuse component of either endpoint probability law would contribute its positive mass times the other law's total mass to $`\lambda`$. Thus both endpoints of every side pair in every group have purely atomic projected laws.

## What is and is not excluded

At each cloud the incident side directions are perpendicular. Two purely atomic side projections imply that its two-dimensional limiting law is supported on a countable Cartesian product, so its own diagonal projection is purely atomic. This contradicts a diffuse diagonal projection. Uniform diagonal laws are excluded in particular.

The argument uses a rank floor bounded away from zero across the whole side band, furnished here by one-sided diagonal caps. It does not show that diagonal atomic profiles satisfy those caps, exclude square configurations without a common tight scale, or show that general crescents must degenerate to a square. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
