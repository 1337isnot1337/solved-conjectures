# A long hull-side roof gives a localized quantitative near-flex

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This turns the [shallow roof](long-hull-side-contact-strip.md) and its [small slopes](long-roof-stress-contrast.md) into an actual nearby configuration, and isolates the obstruction to making that particular motion exact.

Let $`X`$ be a large finite-multiplicity optimizer with a nonunit hull side of length $`\ell`$ sufficiently large. Use the roof graph $`f`$ in the previous notes. For any
```math
                  0\lt a\le \min(1/40,f(\ell/2)/2),
```
move only the roof sites in $`[5\ell/12,7\ell/12]`$ downward by
```math
       b(x)=a\max\{0,\ 1-12|x-\ell/2|/\ell\}.
```
Then the modified configuration $`X_a`$ stays in $`K=\mathop{\mathrm{conv}}X`$, so its diameter is at most $`D`$. Its minimum distance is at least $`1-C a/\ell^2`$. Moreover the only pairs that can become shorter than one are consecutive roof vertices. Some site moves by at least $`a(1-12/\ell)`$, because covering the midpoint of the base gives a roof vertex within one unit in abscissa. Constants here are absolute.

## Why every other pair stays separated

Concavity and nonnegative height at the base ends give $`f(x)\ge (5/6) f(\ell/2)`$ on the moved interval. Thus the vertical paths stay inside the convex contact face. For a consecutive pair of roof sites incident to a moved site, its original distance is one, its vertical difference is $`O(1/\ell)`$, and the change in that difference has magnitude at most $`12a/\ell`$, because the horizontal difference is at most one. Squaring gives a lower bound $`1-Ca/\ell^2`$, also after taking the square root with an enlarged constant.

Now fix a moved roof site $`p`$. Its two adjacent roof neighbors have difference vectors within $`O(1/\ell)`$ of the two horizontal unit vectors. If $`q`$ is neither of these neighbors and $`1\le|q-p|\le1.1`$, separation from both neighbors gives $`|(q-p)_x|\le0.62`$, for all sufficiently large $`\ell`$: for each neighbor vector $`u`$ one has $`2(q-p)\cdot u\le |q-p|^2\le1.21`$. Thus $`|(q-p)_y|>0.78`$. Such a $`q`$ cannot lie below $`p`$. Its abscissa would still lie in the interior of the base, the roof height there differs from $`f(p_x)`$ by $`O(1/\ell)`$, and $`q`$ would therefore lie inside the contact face or on the relative interior of the base. Neither contains packing sites. It follows that $`q`$ lies above $`p`$ and is not a moved roof site (upper-graph points at nearby abscissae differ in height by $`O(1/\ell)`$). Moving $`p`$ downward increases this distance. Pairs initially longer than 1.1 lose at most $`a`$, so stay above one. These cases prove the finite-displacement assertion.

## Curvature obstructs the pinned downward motion

For a subchain with its two ends fixed, let $`u_i,v_i`$ be the proposed horizontal and vertical velocity coordinates of its vertices, and let $`s_i`$ be the slope of edge $`i`$ oriented from vertex $`i`$ to $`i+1`$. The active unit derivative on that edge can be nonnegative only if
```math
               u_{i+1}-u_i+s_i(v_{i+1}-v_i)\ge0 .
```
With both endpoints pinned, summing the horizontal terms cancels them, and the vertical sum is exactly $`\sum_{i\ {\rm interior}}(s_{i-1}-s_i)v_i`$. The earlier stress calculation shows strict slope decrease at each central interior roof vertex. Thus if $`v_i\le0`$ everywhere and one of these velocities is negative, no horizontal corrections can make all the edges nonshortening to first order. More quantitatively, the most negative of the displayed normalized derivatives is at most this curvature-weighted sum divided by the number of edges, regardless of the horizontal corrections.

So the $`O(a/\ell^2)`$ bound is a genuine geometric near-flex, not an exact motion. Rescaling by the reciprocal of the minimum distance costs $`O(Da/\ell^2)`$ in diameter, which an exact optimizer need not allow. A compensating motion involving sites outside the subchain, or a different sign pattern, would be needed to advance the multiplicity argument.
