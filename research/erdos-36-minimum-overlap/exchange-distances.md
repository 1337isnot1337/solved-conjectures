# Distance exchanges at tied maxima in Erdős’s minimum-overlap problem

For a balanced binary word on $`I=\{0,\ldots,L-1\}`$, where $`L=2n`$, let $`a_i`$ be its red indicator and $`b_i=1-a_i`$ its blue indicator on the board. Extend both by zero. Put $`c_k=\sum_i a_i b_{i+k}`$, $`m=\max c_k`$, and $`K=\{k:c_k=m\}`$. A plateau is a maximal run of consecutive integers in $`K`$, including a singleton. The overlap of the unit-cell profile interpolates the counts linearly. A balanced complementary profile with peak below $`m`$ proves the word cannot realize the limiting ratio $`\mu`$. [Original question, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland’s continuous formulation](https://arxiv.org/pdf/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Candidate partial results, independent review pending.** A condition on the end colors and the mass visible at the plateau shifts excludes finite attainment at every board size. A separate 40-cell word passes the endpoint test and has eight consecutive positive maximizing shifts. Its minimum number of exchange distances for strict first-order descent is six among its maximizing integer magnitudes, four among all integers, and three among all real distances. At finite amplitude the minimum is two, even allowing all real distances. The universal finite-attainment question remains open.

## A boundary condition that excludes finite attainment

Let $`h=\lceil\ell/2\rceil`$, where $`\ell`$ is the length of the longest plateau. Suppose the first and last $`h`$ cells all have the same color. Call that color blue and define the visible red mass
```math
d(k)=\sum_i a_i\mathbf 1_I(i+k).
```
Recompute $`K`$ in this orientation. Suppose $`d`$ is discretely convex on each plateau, meaning its successive differences there are nondecreasing. Then a nonnegative combination of exchanges at integer distances $`1,\ldots,h`$ strictly lowers the peak. The number of plateaus, their lengths and the intervening color changes are unrestricted under these hypotheses.

Write $`V_s(i)=\sum_{j=i\pm s,\,j\in I}(a_j-a_i)`$ for the exchange direction, with $`V_0=0`$. Write $`\Delta_s^2 z(k)=z(k-s)+z(k+s)-2z(k)`$. For $`1\le s\le h`$ the red support stays inside the board after either translation by $`s`$. Thus $`V_s=\Delta_s^2a`$ on the entire zero-extended line. The overlap is $`c=d-A`$, where $`A(k)=\sum_i a_i a_{i+k}`$. In direction $`V_s`$ the derivative of $`d`$ is $`\Delta_s^2d`$ and that of $`A`$ is $`2\Delta_s^2 A`$, one term from each red factor. The exact slope at a knot is consequently
```math
B_{k,s}=2\Delta_s^2 c(k)-\Delta_s^2d(k).
```

Fix $`k`$ in a plateau and let $`r`$ be the first positive distance at which either $`k-r`$ or $`k+r`$ leaves it. Then $`r\le h`$. At smaller distances both counts are $`m`$ and convexity gives $`B_{k,s}\le0`$. At distance $`r`$, let $`q`$ be the number of exiting endpoints. Each is the first inactive integer next to that end of the plateau, so $`\Delta_r^2c(k)\le-q`$.

On the nonnegative half-line each successive difference of $`d`$ belongs to $`\{-1,0\}`$. On the nonpositive half-line it belongs to $`\{0,1\}`$. The interval $`[k-r,k+r]`$ stays on one closed half-line because zero is inactive. Extend the convex sequence on the plateau one step beyond each end using the last slope at that end. On a singleton use slope zero. Each actual exit value is at least its extrapolated value minus one. The extended sequence is convex, hence $`\Delta_r^2 d(k)\ge-q`$. This proves $`B_{k,r}\le-q\lt0`$.

Take weights $`\eta^s`$ for $`1\le s\le h`$, with $`\eta=1/(4L+2)`$. Every slope has magnitude at most $`2L`$, since $`\lvert V_s(i)\rvert\le2`$ and the first-variation kernel $`b_{i+k}-a_{i-k}`$ has magnitude at most one. At each contact the weight of its first negative integer slope dominates every later contribution. The resulting direction preserves balance and is feasible for a small positive amplitude. All active knots strictly fall, and the finitely many inactive knots have positive slack. Linear interpolation of the perturbed cell profile controls the whole peak. For example `001001111011101000` has positive contacts $`1,2,3,5,7`$ and negative contacts $`-1,-2,-5,-7`$. Its end strips have width two, and $`2V_1+V_2`$ has negative slope at every contact.

## All real distances in the first-order test

For a real distance $`s`$, use the on-board exchanges $`V_s(x)=\sum_{e=\pm s}\mathbf1_I(x+e)(a(x+e)-a(x))`$, interpreting the board as $`[0,L]`$ in cell coordinates. The first variation in a direction $`v`$ is
```math
L_v(t)=\int v(x)\big(b(x+t)-a(x-t)\big)\,dx.
```
When $`s=j+u`$ with $`0\le u\le1`$, the cell mean of each summand in $`V_s`$ is the corresponding weighted sum at $`j,j+1`$, with weights $`1-u,u`$. This also holds when a neighbor lies off the board, as its exchange contribution is zero. At an integer lag the kernel in $`L_v`$ is constant on each cell. Thus projecting a real distance onto its two neighboring integers preserves its response at **every integer lag**.

Include the null distance and normalize the nonnegative weights to sum to one. Allow the opponent to choose any maximizing real shift. For an integer-distance mixture, its slope is affine between integer lags, so its worst active slope occurs at an active integer. For an arbitrary distribution on real distances, its worst active slope is at least its worst slope at those integers, which the projection preserves. Integer mixtures are themselves admissible. Consequently the best worst slope, even with the two real choice sets, equals the finite game value
```math
\min_{\alpha\in\Delta_{\{0,\ldots,L\}}}\max_{k\in K}\sum_s\alpha_s B_{k,s}
=\max_{\lambda\in\Delta_K}\min_{0\le s\le L}\sum_k\lambda_k B_{k,s}.
```
The equality on the display is finite linear-programming duality. A negative value gives strict first-order descent on the whole continuum. A zero value supplies weights on the active signed knots with nonnegative response at every real exchange distance. This equivalence concerns optimized first variations. Finite moves also depend on the autocorrelation of the exchange direction.

There is a second way to obtain a positive finite combination. Summing the unlike neighbors of each cell gives $`\sum_{s=1}^{L-1}V_s(i)=n(1-2a_i)`$. Suppose a signed combination $`v=\sum_s\beta_s V_s`$ is box-feasible at $`a`$ for small positive amplitude and strictly improves the peak there. Then the coefficients $`1/n-\epsilon\beta_s`$ are nonnegative for small enough $`\epsilon>0`$. Applied at $`a`$ they give $`1-(a+\epsilon v)`$. Every transfer goes from an original red cell to an original blue cell, and the final box constraint bounds the total transferred at every cell. Exchanging the color names reflects the signed overlap, so this positive combination achieves the same improved peak.

## A sharp distinction between small and finite moves

Use the 40-cell word
```text
0000100100111010111111110101100111000000
```
Its largest count is eight, attained at 28 signed knots, including $`1,\ldots,8`$. All 20 cells of each color occur as endpoints of maximizing pairs, giving $`8/20+8/20=4/5`$ in the [endpoint test](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts). The starting normalized peak is $`2/5`$.

| Distances allowed | Minimum for strict first-order descent | An improving direction | Amplitude | Final normalized peak |
|---|---:|---|---:|---:|
| Maximizing integer magnitudes | 6 | $`V_1+V_2+V_3+V_4+2V_5+V_6`$ | $`1/16`$ | $`1011/2560`$ |
| All integers | 4 | $`6V_1+V_3+3V_{30}+2V_{34}`$ | $`1/30`$ | $`799/2000`$ |
| All reals | 3 | $`2V_1+V_{11/3}+3V_{94/3}`$ | $`1/36`$ | $`1555/3888`$ |

For the lower bounds form the 28 rows $`B_{k,\cdot}`$ and the one extra nonnegative combination $`2B_{-17,\cdot}+2B_{-16,\cdot}+3B_{6,\cdot}`$. For each of the 4,368 five-element subsets of maximizing magnitudes there is a row in this list nonnegative on the whole subset. The same holds for all 9,139 integer triples. For any two real distances, project each onto a neighboring integer pair. Each resulting union is contained in one of the 703 unions $`\{i,i+1,j,j+1\}`$, $`1\le i\lt j\le38`$, after ignoring null distances. One of the same 29 rows is nonnegative on each union. A nonnegative combination of the selected columns cannot be strictly negative at every active knot. The upper bounds use direct signed sums on the unit grid or, in the third row, on the third-cell grid. The checker also computes every overlap after each stated finite move. [Exact replay](check_exchange_distances.py)

At finite amplitude **two distances suffice and are necessary**. Put $`v=2V_2+V_3`$. The overlap at shift six is exactly $`8+5\epsilon-56\epsilon^2`$, so this direction initially raises the peak. At $`\epsilon=1/8`$ the largest count over all signed knots is $`509/64`$, attained at $`-14,8,14`$. The normalized peak is $`509/1280\lt2/5`$.

To exclude a single exchange at every amplitude, fix an original active integer $`k`$. In direction $`V_s`$ the count is
```math
m+\epsilon\big(B_{k,s}-\epsilon Q_{k,s}\big),\qquad
Q_{k,s}=\int V_s(x)V_s(x+k)\,dx.
```
Both $`B_{k,s}`$ and $`Q_{k,s}`$ are affine in $`s`$ between successive half-integers. For the quadratic coefficient, the points $`x`$ and $`x+k`$ have the same within-cell coordinate. When $`s=j+u`$, both directions are constant on the pieces cut by $`u`$ and $`1-u`$ in that coordinate. Their values stay fixed and the piece lengths are affine until the two cuts exchange order. This gives the stated formula including the endpoints by continuity. A nonzero direction takes an integer value of magnitude at least one on a set of positive length, so every feasible amplitude is at most one. Distances at least 40 give the null move.

Split $`0\le s\le40`$ into quarter-cell intervals and $`0\le\epsilon\le1`$ at $`1/2`$. For each of the 320 rectangles the checker finds an original active knot at which $`B_{k,s}-\epsilon Q_{k,s}\ge0`$ at all four corners, using integer sums on the half-cell grid and exact interpolation. This expression is affine in each variable separately on the rectangle, so the same knot protects the entire rectangle. This proves the lower bound for every real distance and amplitude. Duplicating each cell $`D`$ times scales all real distances by $`D`$ and preserves normalized peaks. The positive plateau then contains $`7D+1`$ consecutive integer contacts, and the minimum for finite-amplitude improvement remains two.

A tempting response to weights $`\lambda_k`$ on the active signed lags is to use the very same probabilities for exchange at $`\lvert k\rvert`$. Give weights $`2/9`$ to each of $`-10,-9`$ and $`1/9`$ to each of $`2,5,6,7,8`$. They satisfy the signed-mass constraint from the endpoint argument. Their self-weighted slope is $`\sum_{k,l}\lambda_k\lambda_l B_{k,\lvert l\rvert}=2/27>0`$. Their weighted slope at distance two is $`-17/9`$. Thus response distances may need different weights from the maximizing shifts. [Integer certificates](check_exchange_distances.py)

The [second-order exchange criterion](exchange-range.md) treats directions with zero initial slope at some maximizing shifts. It also gives the sharp range for strict first-order descent on this word and excludes every feasible mixture of distances at most two.

## Status and reproduction

Haugland and White supply the continuous formulation. Haugland’s explicit upper bound already excludes the 40-cell word’s ratio as a value of $`\mu`$. The new claims under review concern which exchanges work, the boundary condition for arbitrary plateaus, and the reduction of the real first-order test to the integer grid. The earlier [430,062 individual descent certificates](plateau-exchanges.md#exact-replay-and-the-remaining-case) cover tied plateaus through 26 cells. The present tests establish neither a universal exchange nor the value of the limit. In particular the absence of strict first-order descent would still leave finite-amplitude improvement to check. [Haugland](https://arxiv.org/abs/1609.08000) · [White](https://arxiv.org/abs/2201.05704) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)

```sh
python3 -I -O -B check_exchange_distances.py
```

The standard-library replay checks all sparse exclusions, finite witnesses and the continuous single-distance certificate. It also verifies the boundary identity and the sign of the first nonzero slope on all 77 blue-ended words through 18 cells meeting the theorem’s assumptions with both signs tied and a plateau of length at least three.
