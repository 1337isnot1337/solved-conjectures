# Growing rectangles in Bulinski's density question

[Question 1.6](https://arxiv.org/pdf/1604.01462#page=4) of Kamil Bulinski, [*Multidimensional Lower Density Versions of Plünnecke’s Inequality*](https://doi.org/10.37236/6221), asks whether

```math
 d(A+rB)\ \ge\ d(A)^{1-r/k}\,d(kB)^{r/k}
```

for subsets of the nonnegative integer plane with $`0\in B`$ and integers $`0\lt r\lt k`$. Here $`d`$ takes the lower limit over rectangles at the origin with both side lengths tending independently to infinity. A proof would give the rectangular version of the lower-density Plünnecke inequality, including for every additive basis of the quadrant. Theorem 1.10 of the paper uses the smaller starting density on unions of rectangles. The [existing comparison and growth theorems](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/bulinski-rectangular-density) quantify the gap. The [five-eighths result](https://github.com/1337isnot1337/solved-conjectures/blob/52e8a17595c1afc35c834da4381d1a0b20d197d9/research/bulinski-rectangular-density/AREA.md) covers high starting densities.

## Progress on 27 December 2026

[Growth in two directions](diagonal.md) proves the requested inequality for every diagonal pattern, including [Example 1.13](https://arxiv.org/pdf/1604.01462#page=5), and more generally for patterns admitting a fractional tiling by the regions in Section 2 of that note. With $`b`$ diagonal cells and $`d(kB)=\beta`$, it gives $`d(A+rB)\ge (1+(b-1)\beta)^{r/k}/b`$ for **all** admissible $`B`$. Each filled rectangular block can be used twice because the new points counted in the two directions lie in disjoint strips.

[Comparing two cuts](paired.md) gives a positive correction to the [December 14 estimate](https://github.com/1337isnot1337/solved-conjectures/issues/1411#issuecomment-7717174117) for every $`q=r/k`$. Intersections of pairs of rectangles relate the missing areas of the two lower sets. This improves the estimate obtained by allowing a different worst arrangement of the starting points at each price.

The same note shows that even the exact integral of the minimum cut costs, divided by the proposed geometric mean, can approach $`2^q/(1+q)`$. In these examples the actual sumset fills the quadrant. Further progress calls for using more of the intermediate sums, for example their locations along paths to the endpoints. Question 1.6 remains open here.

## Search and verification

The starting references are [the original paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i3p34), [its preprint](https://arxiv.org/abs/1604.01462), the [earlier source audit](https://github.com/1337isnot1337/solved-conjectures/blob/52e8a17595c1afc35c834da4381d1a0b20d197d9/research/bulinski-rectangular-density/REVIEW.md), and [issue 1411](https://github.com/1337isnot1337/solved-conjectures/issues/1411). The search on 27 December used the author's name, identifier and title, together with lower rectangular density, tableau density, Schnirelmann density, multidimensional sumsets, additive bases and Plünnecke inequalities. I checked the [author's research page](https://kb-math.github.io/?tab=research), indexed papers, repository branches, issues and pull requests, and consulted the parallel search for Question 7.3 covering DataCite titles and targeted GitHub searches. [Sussman's fractional-cover work](https://hexagonmath.org/pdf/2612.05979v1) concerns finite abelian-group sums. Its statement does not supply the density bound on boxes.

Offline checks included the 3,226 [Omega problem records](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems), the Principia snapshot at `a1b33719539381f690f2658716ce496d796bd7c9`, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/4d6159699a7cdd40c1a007c7d612ed5ddd164847/Mathlib) and project name indices. The broader Omega checkout lacked some blobs. The search of its problem records completed. Some external file lists were truncated. I found no resolution of the exact question in these bounded searches.

The argument is written and uses no numerical certification. The author checked the coordinate changes, the scaling of both prices and the exact finite and growing examples. An independent internal reviewer checked the corner and intersection argument, all three Jacobians, the clipped cases, the derivative and integration estimates, the common error bounds and both diagonal examples. The review took the cited integrated cut estimate as input and found no blocker. The result is a research checkpoint.

I also searched for the example number, diagonal squares, fractal patterns and sums with an additive basis. The results I identified gave the tableau version for the example, or treated other patterns with matching rectangular and tableau density. A second independent internal reviewer checked the source example and truncation theorem, the projection to a thin strip, the lift to individual columns, arbitrary aspect ratios, clipping and summing the fractional tiling. The reviewer found no gap in the diagonal argument.
