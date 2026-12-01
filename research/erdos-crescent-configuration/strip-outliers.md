# A logarithmic distance surplus for strictly ordered point sets

Partial work for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The [previous ordering result](robinson-order.md) handled a strictly ordered crescent. Here the same obstruction survives a surplus of distance values, which allows a small number of outliers to be removed.

**Proposition.** Suppose $`m\ge2`$ points in planar general position have an ordering in which the outside edge of every triple is strictly longer than both inside edges. If $`D`$ is the number of distances they determine, then
~~~math
 D\ge m-1+\lfloor\log_4(m-1)\rfloor .
~~~
Consequently, a planar crescent of size $`n`$ cannot have such an ordering on a subset of size $`n-t\ge2`$ unless $`t\ge\lfloor\log_4(n-t-1)\rfloor`$.

## Proof by descent on rank slack

Write $`r(i,j)`$ for the numerical rank (from $`1`$ through $`D`$) of the length of edge $`ij`$ in the subset's own palette. Shrinking an interval to an adjacent pair and extending it to the full interval give
~~~math
 j-i\le r(i,j)\le j-i+D-(m-1).
~~~
Define its slack to be $`r(i,j)-(j-i)`$, an integer between zero and $`u=D-(m-1)`$. The slack is nondecreasing under interval containment. In fact each one-endpoint extension increases the numerical rank by at least one, while increasing the gap by exactly one.

Consider any index interval with gap $`g\ge4`$. Inside it choose five equally spaced indices of stride $`h=\lfloor g/4\rfloor`$, starting at the left endpoint. If all ten edges between these five indices have the same slack as the parent interval, then their ranks depend only on their gap, so the five points have a line-like distance pattern in the sense of [Fish et al.](https://arxiv.org/abs/1909.08769). This is impossible in planar general position: the first and last four-tuples have identical corresponding lengths, so one planar isometry shifts each point to the next. A translation gives collinearity, a rotation gives concyclicity, and an orientation-reversing map has a translational square, making the first, third and fifth points collinear or not distinct.

Thus at least one of the ten edges has slack strictly smaller than the parent interval's slack, and its gap is at least $`\lfloor g/4\rfloor`$. If the starting gap $`m-1`$ is at least $`4^{u+1}`$, this descent can run $`u+1`$ times, since integer division by four can lower the gap by at most one power of four at each step. The final slack would be negative. Hence $`m-1<4^{u+1}`$, or $`u\ge\lfloor\log_4(m-1)\rfloor`$.

## Application to strips

Let $`P`$ be a planar crescent and let $`S`$ consist of the $`m\ge2`$ points of $`P`$ in a strip of width $`w`$. Let $`\delta_S`$ be the shortest distance within $`S`$. If $`w<\sqrt3\,\delta_S/2`$, the projection ordering of $`S`$ is strictly monotone by the [squared-gap comparison](robinson-order.md). Since $`S`$ uses at most $`n-1`$ distances, the proposition gives
~~~math
 n-m\ge\lfloor\log_4(m-1)\rfloor .
~~~
This restriction uses the strip subset's own shortest edge, not the shortest edge anywhere in $`P`$. It applies even when small discarded clusters put the global shortest edge on an unrelated scale. It does not constrain a strip after more than this many deletions, or when its internal spacing is already small relative to its width. It leaves the eventual nonexistence assertion open.
