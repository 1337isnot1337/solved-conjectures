# Strict distance orderings and a minimum strip width

Partial work for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The preceding [distance-band result](spatial-tails.md) does not rule out concentration of the points in a thin strip. This note excludes a scale-sensitive version of that degeneration, by using the number of distinct distances to convert local strict inequalities into exact equalities.

**Proposition.** In every ordering of a planar crescent of size $`n\ge5`$, there is a triple $`i<j<k`$ in which the distance from $`i`$ to $`k`$ is no greater than at least one of the other two distances. In particular, if $`\delta`$ is the minimum positive interpoint distance, every strip containing the crescent has width at least $`\sqrt3\,\delta/2`$.

## Strict interval monotonicity forces the line-like pattern

Let $p_1,\ldots,p_n$ be an arbitrary ordered list with exactly $n-1$ positive distances. Say it has strict interval monotonicity if in each triple $i<j<k$ the edge $ik$ is strictly longer than both $ij$ and $jk$. Label each edge by the numerical rank of its length, from one up to $n-1$ (not its multiplicity rank).

For an interval of index gap $g=k-i$, successively deleting endpoints gives a chain of $g$ strictly ordered positive distances, so its rank is at least $g$. Successively extending endpoints until they are $1,n$ increases the rank strictly $n-1-g$ times, so its rank is at most $g$. Therefore two edges have equal lengths if and only if their index gaps agree. This is the line-like equality pattern in the terminology of [Fish et al.](https://arxiv.org/abs/1909.08769). The argument that forces it here is purely ordinal; no metric error bound or assumptions on multiplicities beyond the palette size enter this step.

## The planar obstruction

If the line-like pattern holds, corresponding distances among $p_1,\ldots,p_{n-1}$ and $p_2,\ldots,p_n$ agree. The labeled subsets are congruent, so one planar isometry takes each $p_i$ to $p_{i+1}$ for $i<n$. Indeed align three noncollinear anchors and use the distances to those anchors for every remaining point. An orientation-preserving isometry is a translation or a rotation: a nontrivial orbit lies on a line or a circle respectively. Both violate general position for $n\ge5$. If the isometry reverses orientation, its square is a translation, possibly trivial. The points $p_1,p_3,p_5$ would then be collinear or not distinct. Thus no planar crescent of size at least five has such an ordering.

## A strip cannot be too thin relative to its shortest edge

Suppose the points occupy a strip of width $`w<\sqrt3\,\delta/2`$. In coordinates along and across the strip, absolute differences in the across coordinate are at most $`w`$, so distinct points have absolute along-coordinate gap at least $`g=\sqrt{\delta^2-w^2}>0`$. In particular the along coordinate orders the points injectively. For any triple in this order let $`a,b\ge g`$ denote the two consecutive along-coordinate gaps. The outside edge has squared length at least $`(a+b)^2`$, and the first inside edge has squared length at most $`a^2+w^2`$. The difference between these bounds is
~~~math
 (a+b)^2-a^2-w^2\ge 3g^2-w^2=3\delta^2-4w^2>0.
~~~
The same bound applies to the other inside edge. Thus this ordering would have strict interval monotonicity, a contradiction. More generally the same proof gives the sharper axis-specific condition $`w\ge\sqrt3\,g_0`$ whenever $`g_0>0`$ is the actual minimum along-coordinate gap in that frame.

At fixed $n\ge5$, this rules out a limit of crescents onto $n$ distinct collinear points (after any chosen normalizing similarities): the limiting shortest distance would be positive, while the enclosing strip widths would converge to zero. It does not rule out a near-line limit with colliding points, nor a family with shortest edge much smaller than the strip width. The minimum-width bound does not contradict the prior popular-band bound, which controls a different scale.
