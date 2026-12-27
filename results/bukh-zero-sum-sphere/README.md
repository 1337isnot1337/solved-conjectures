# Zero-sum triples on the sphere

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3448](https://github.com/1337isnot1337/solved-conjectures/issues/3448)

Three unit vectors sum to zero exactly when they form an equilateral triangle with center at the origin. [Boris Bukh, Problem 9](https://www.borisbukh.org/problems.html) asks whether avoiding these triangles forces a measurable subset of the sphere to occupy at most half its area in every dimension $`d\ge3`$. An open hemisphere shows that this would be sharp.

**Partial result.** On the ordinary two-sphere the supremum of the admissible area fractions is strictly below $`5/8`$. The previous bound was $`2/3`$. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-zero-sum-sphere/PROOF.md) gives eight more bounds. Taken together they improve the estimates cited there for the sphere in $`\mathbb R^3`$ and in $`\mathbb R^d`$ for $`5\le d\le29`$. The exact half-measure question remains open.

The proof counts an antipodal pair as $`+1`$ if both points are present, as $`-1`$ if neither is present and as zero otherwise. At a point with score $`+1`$, the mean score on the circle at angular distance $`\pi/3`$ is nonpositive. This converts the three-point condition into an inequality between two even functions, so only even spherical harmonics enter the estimate.

[Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-zero-sum-sphere/PROOF.md) · [Checks and independent review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-zero-sum-sphere/REVIEW.md) · [Sources and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-zero-sum-sphere/PRIOR-ART.md)

**Lean status.** Not formalized. An independent internal reader checked the written argument and the rational bounds.
