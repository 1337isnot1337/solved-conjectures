# Mirror disagreements on tied intervals in Erdős #36

**Partial theorem. Internally reviewed.** Consider a balanced word with peak below half the size of a color class. Suppose all cells can move inward together without increasing any maximizing overlap to first order. We give a directed graph on just the cells that disagree with their reflections. If two specified sets are disconnected in the indicated direction, the full real peak can be lowered. This excludes finite attainment. For a move by distance exchanges we specify which vectors must come from the original distance columns.

The criterion allows any number of consecutive maximizing shifts, on both signs, with no bound on their spread. It includes a simple case where the middle of the board is symmetric. Conversely, in the absence of a strict separation of some red and blue cells by a stationary probability, a finite minimizer would have to carry a specific flow through the graph. Neither alternative has been excluded in general.

## The graph

Index the $`L=2n`$ unit cells from zero. Write $`i^*=L-1-i`$, let $`a`$ be the red indicator of mass $`n`$, and let $`b`$ be its blue complement on the board. Extend both by zero. Write
```math
[x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,\quad K=\{k:C(k)=m\},\quad
\sigma=b-a,\quad v_i=a_i-a_{i^*}.
```
The real overlap of the step functions interpolates the integer counts. A balanced competitor with heights in the unit box and smaller real peak rules out attainment by this word of the limiting ratio. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Assume $`2m\lt n`$ and put $`\delta=1-2m/n`$. Use the first variation $`B_d(k)=[d,b]_k-[a,d]_k`$. Take a balanced vector $`d`$ with
```math
\sigma_i d_i>0\quad(0\le i\lt L),\qquad B_d(k)\le0\quad(k\in K).
\tag{1}
```
Keep the closed intervals $`[k,k+1]`$ whose two endpoints lie in $`K`$ and have zero slopes in (1). One may keep extra intervals with both endpoints in $`K`$. Let $`E`$ be the set of their left endpoints. Write $`e=(\epsilon,j)`$ for the interval between signed shifts $`\epsilon j`$ and $`\epsilon(j+1)`$, with $`j>0`$ and $`\epsilon=\pm1`$. Thus $`k=j`$ on the positive side and $`k=-j-1`$ on the negative side.

The vertex set is $`V=\{i:v_i\ne0\}`$. Use the marked set
```math
A=\{j:(\epsilon,j)\in E,\ \epsilon v_j=1\}.
```
Here and below we also index $`E`$ by its pairs $`e`$. In fact
$`C(j)-C(-j)=\sum_{i\lt j}v_i`$ by cancellation of the red autocorrelation. So a mark means the count on the opposite sign drops by one as the magnitude increases across a maximizing interval.

For each $`e`$, take all pairs $`i,l\in V`$ with $`l-i=j`$ or $`j+1`$ and orient each pair as follows.

| Distance | Equal signs of the two entries of $`v`$ | Opposite signs |
|---|---|---|
| $`j`$ | $`i\to l`$ | $`l\to i`$ |
| $`j+1`$ | $`l\to i`$ | $`i\to l`$ |

Retain multiplicities and the interval labels. Reflection takes an arc $`p\to q`$ to $`q^*\to p^*`$ in the same list. Paths of length zero are allowed.

**Path test.** If there is no path from $`A`$ to $`A^*=\{j^*:j\in A\}`$, (1) suffices to exclude finite attainment.

**Exchanges.** For signed $`s`$ let $`F_s(i)=a_{i+s}-a_i`$ if both sites are on the board, zero otherwise. Define
```math
V_s=F_s+F_{-s},\quad D_s=F_s-F_{-s},\quad
S=\mathop{\mathrm{span}}\{V_s\},\quad O=\mathop{\mathrm{span}}\{D_s\},\quad
D=\sum_{s=1}^{L-1}D_s
```
using $`1\le s\lt L`$. For real distances use the same definitions on step functions. An ordinary exchange uses nonnegative weights on the $`V_s`$ of the original coloring, with final heights in the box.

Let $`X`$ be the vertices reachable from $`A`$. Define $`\theta=1_X-1_{X^*}`$ and $`g_i=v_i\theta_i`$. The improvement can be made by ordinary exchanges if
```math
d\in S,\qquad g\in O,\qquad
\mathbf1\in O\quad\text{or}\quad \sum_i a_i\exp(2\pi\mathrm i i/L)\ne0 .
\tag{2}
```
The last disjunction is automatic for $`m/n\le2/5`$ by the [first harmonic estimate](harmonic-correction.md#why-the-first-harmonic-is-present-at-low-peaks). Rank $`L-1`$ for $`O`$ ensures both odd memberships. Indeed $`O\subseteq\sigma^\perp`$, since unlike endpoints of an odd column carry equal entries. The constant vector is perpendicular to $`\sigma`$ by balance. So is $`g`$, which is symmetric and supported on pairs of opposite colors.

## Cancellation of the interior terms

For each kept interval define
```math
H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
```
Giving the two halves of every cell values $`d-o,d+o`$ for a perturbation has first variation at $`k+t`$, for $`0\le t\le1`$,
```math
(1-t)B_d(k)+t B_d(k+1)+\min(t,1-t)H_k\cdot o .
```
The [half-cell and incidence identities](adjacent-contacts.md#an-explicit-direction-for-one-sign-and-a-necessary-condition-on-both-signs) give this formula and
```math
H_k\cdot D/n=-\delta+\epsilon v_j .
\tag{3}
```
In particular the single vector $`D`$ has the wrong sign on every marked interval.

For any symmetric $`g`$, reflecting the blue term gives
```math
H_k\cdot g=[v,g]_{j+1}-[v,g]_j-\epsilon g_j .
\tag{4}
```
Indeed for $`k=j`$ the difference of the two board indicators gives $`-g_{j^*}`$, and the remaining two translated red differences combine into the indicated difference for $`a-a^*`$, where $`a_i^*=a_{i^*}`$. For $`k=-1-j`$ the indicator term is $`g_j`$ and the red terms are unchanged.

For arbitrary antisymmetric $`\theta`$ on $`V`$, extended by zero elsewhere, use $`g=v\theta`$. Reflecting a pair and averaging its two expressions gives
```math
[v,g]_r=\tfrac12\sum_{l-i=r,\ i,l\in V}v_i v_l(\theta_l-\theta_i).
```
Consequently for the arc list $`\mathcal A_e`$ in the table,
```math
H_k\cdot(D/n+g)
=-\delta+\epsilon v_j(1-\theta_j)
-\tfrac12\sum_{p\to q\in\mathcal A_e}(\theta_q-\theta_p).
\tag{5}
```
If the path test holds, $`X`$ and $`X^*`$ are disjoint. A path to a vertex in their intersection could be continued by reflecting and reversing another path to reach $`A^*`$. The set $`X`$ is closed under forward arcs, and $`X^*`$ under backward arcs. Our $`\theta`$ is therefore nondecreasing along every arc and is one on $`A`$. Both corrections to $`-\delta`$ in (5) are nonpositive. In particular the **same** vector works throughout $`E`$ with margin at least $`\delta`$. The proof works with any forward-closed $`X`$ containing $`A`$ and disjoint from $`X^*`$.

### A symmetric middle

Suppose all disagreements are in the first and last $`q`$ cells, with $`0\le q\le n`$. Suppose also that
```math
j+1\le L-2q\qquad ((\epsilon,j)\in E).
\tag{6}
```
This holds automatically for $`2q\le m`$, since $`C(k)\le L-|k|`$ on the board. There are no arcs between the two end blocks. If $`j`$ is in the last block, $`j+1>L-2q`$, so every mark lies in the first. Take all disagreements in the first block for $`X`$. The arc term in (5) vanishes. When $`v_j\ne0`$ at a retained magnitude it is in the first block, so the other correction vanishes too.

One can also use the contact bound in [Ercan, proof of Theorem 14.6, p. 50](https://hexagonmath.org/pdf/2612.07534v1#page=50). Conditional on that preprint's estimates, $`m/n\le0.380857`$ puts every maximizing magnitude strictly below $`1.22n`$. Thus $`q\le0.39n`$ suffices for (6) throughout this range. In particular, using also its Theorem 1.1, any finite minimizer with a symmetric middle of this size must have the strict color comparison below. The elementary cutoff $`2q\le m`$ does not use this preprint.

Here is one way to get $`g\in O`$ in this case even at deficient rank. If the first and last blocks are each palindromes within themselves, then $`g=-D_{L-q}`$ for $`q>0`$. The distance connects corresponding positions in the two blocks, and within-block reflection does not change their colors. When $`q=0`$ use $`g=0`$.

### Getting strict descent at the integers as well

The interior sign alone would leave the original maximizing integers to check. Use the [pulse construction with a uniform correction](harmonic-correction.md#realizing-the-correction-without-losing-the-interiors). Its inputs are (1), an odd direction with the strict sign on retained intervals, and inward pairs $`s\pm o`$ whose mean autocorrelation at a zero-slope contact exceeds a common multiple of $`B_\sigma(k)`$. For exchanges one needs the even vectors in $`S`$ and the odd vectors in $`O`$. The proof there rescales the odd direction and inserts narrow pulses while preserving the means. A second-order multiple of $`\sigma`$ then gives strict descent at the integer contacts. It realizes the complementary profile with nonnegative distance coefficients, preserving the maximum by reversal of the shifts.

For unrestricted competitors use all balanced even vectors and arbitrary odd vectors. The construction through the box and peak estimates is unchanged and the implementation step is unnecessary. In this case, or whenever $`\mathbf1\in O`$, a single pair suffices. Use $`s=\sigma,o=\mathbf1`$. Both signs point weakly inward, $`\sigma=n^{-1}\sum_s V_s`$, and
```math
[\sigma,\sigma]_k+[\mathbf1,\mathbf1]_k-B_\sigma(k)
=m-C(-k)+L-|k|>0\qquad (k\in K).
```
This uses the coefficient one for the uniform correction. For the nonzero harmonic alternative of (2), use the pairs in [inequality (5) of that proof](harmonic-correction.md#the-correction-on-integer-contacts). This proves both assertions.

## Necessary flow for a finite minimizer

Here is a more precise obstruction. Make the test (1) in the **whole balanced space**. A finite minimizer must satisfy at least one of the following conditions.

* There is a probability $`\lambda`$ on $`K`$ such that the numbers $`G_i=\sum_k\lambda_k(b_{i+k}-a_{i-k})`$ at blue sites are all at least as large as those at red sites, with at least one strict comparison.
* For every $`d`$ in (1) there is a probability $`\pi`$ on the intervals with both slopes zero such that $`\sum_e\pi_e H_k=0`$. It obeys (7) below. Spreading the mass of each interval uniformly along it gives a stationary probability for the real problem.

Indeed infeasibility of (1) amounts by Farkas' lemma to the first alternative. Require $`\sigma_i d_i\ge1`$ by scaling. The separating identity on balanced vectors is $`\sum_k\lambda_k B_d(k)=\sum_i p_i\sigma_i d_i`$ with $`p_i\ge0`$, some positive. The contact part must be nonzero by testing on $`\sigma`$, so normalize it to a probability. This identity says precisely $`G_i=c+p_i\sigma_i`$ for a constant $`c`$. Conversely any threshold between the two color classes gives such an identity under the stated comparisons.

If (1) holds, a simultaneous strict interior sign from any vector would suffice by the preceding construction. Thus separation of the row image from the open negative orthant gives $`\pi`$. To see stationarity, let $`\nu`$ be the spread probability. The function
```math
G(x)=\int \big(b(x+y)-a(x-y)\big)\,d\nu(y)
```
is continuous. On every open cell $`i`$ its derivative equals $`\sum_e\pi_e H_k(i)=0`$ by integrating each translated step function on a unit interval. It is constant on the whole board. Hence the integrated first variation vanishes on every bounded, balanced perturbation. The law is supported on real maximizers. At a minimizer of the unrestricted problem the interval masses must also meet the first four rows of [Ercan, Theorem 14.6](https://hexagonmath.org/pdf/2612.07534v1#page=49) after rescaling distances by $`n`$ and centering the board. The last row assumes an even source. This last observation uses that preprint and is not needed for the graph argument.

Give **each arc** of $`\mathcal A_e`$ weight $`\pi_e`$. Write $`f`$ for this flow, with divergence outgoing minus incoming and $`\mathbf e_i`$ a coordinate vector. Then
```math
\sum_e\pi_e\epsilon v_j=\delta,\qquad
\mathop{\mathrm{div}} f
=\sum_{e:\ v_j\ne0}\pi_e\epsilon v_j(\mathbf e_j-\mathbf e_{j^*}).
\tag{7}
```
The first equality tests against $`D/n`$. For the second, test against $`g=v\theta`$ in (4) for every antisymmetric $`\theta`$ on $`V`$. The arc term is half the pairing of the divergence with $`\theta`$. Both sides of the vector equality are antisymmetric by reversal of the arcs, so these tests suffice.

In particular at least $`\delta`$ units can be routed from $`A`$ to $`A^*`$ within these arc weights. To check this, let $`p`$ be the probability of $`\epsilon v_j=1`$ and $`r`$ that of $`\epsilon v_j=-1`$. Attach a source supplying mass $`\pi_e`$ at $`j`$ for each positive term in (7), and at $`j^*`$ for each negative one. Attach a sink taking the same mass at the other endpoint. This balances every vertex. Of the $`p`$ units from the positive terms, at most $`r`$ can end at the sinks for negative terms, by path decomposition after removing cycles. The difference is $`\delta`$. Thus if the shortest path has length $`b`$,
```math
\sum_e\pi_e |\mathcal A_e|\ge b\delta .
```
For ordinary exchanges the flow identities still follow from an interval obstruction on $`O`$ if that space contains every $`v\theta`$ above. Constancy of the real potential here used the unrestricted row relation.

These are necessary conditions only. A directed path, a feasible flow or the strict color comparison does not establish local or global minimality.

## Two words passing the endpoint test

The examples concern prescribed strictly inward means. Neither word is proposed as a minimizer. Both peak ratios exceed Haugland's upper bound and simpler improvements with other means may exist. The [checker](check_mirror_paths.py) verifies every stated membership and slope exactly. It contains the two vectors $`d`$.

### A fixed direction on a subdivision

Take `10100000101111110110011000`. All 26 cells are maximizing endpoints. Here $`m=6`$ and
```math
K=(-9,-8,-7,-6,-5,1,2,3,5,6,7).
```
The given $`d`$ has zero slopes on **all eleven contacts**. At shift 2 its autocorrelation is $`-3368`$, so the native change $`t d`$ raises the peak for every positive amplitude. There are eight retained intervals. The marked magnitudes are 2 on the positive side and 7 on the negative side. The direction $`D`$ gives a midpoint row value of 12 on each. Both distance ranks are 25. Condition (6) holds with $`q=8`$. Taking the first block for $`X`$ gives $`u=D+13g`$ with row value $`-1`$ on every interval.

Here is a direct check preserving the means, without a quadratic correction. Use $`d-u/10`$ on the first quarter of each cell. In the second quarter alternate $`d-|d|`$ and $`d+|d|`$ for 512 equal periods. Reflect into the right half by negating the deviations from $`d`$. Write $`w`$ for this direction. Its common grid has 4,096 pieces per native cell.

At every integer contact the linear part vanishes and
```math
200[w,w]_k=200[d,d]_k+100[|d|,|d|]_k+[u,u]_k\ge24427 .
```
For $`0\le r\le1/2`$ the first variation at $`k+r`$ is the integral up to $`r`$ of $`H_k`$ applied to $`(w_{1-x}-w_x)/2`$, where $`w_x`$ is the vector of values across the cells at phase $`x`$. This follows by cutting the two shifted colors as in the half-cell formula. The same value occurs at $`k+1-r`$ because both endpoint slopes vanish. It is $`-r/10`$ through the first quarter. In the second quarter it is at most
$`-1/40+102/4096`$, since $`\lvert H_k\cdot \lvert d\rvert\rvert\le102`$ and completed periods cancel. Thus every interior fine knot of a maximizing interval has slope at most $`-1/40960`$.

Take $`t=2^{-60}`$. All heights of $`a+t w`$ are in the box. The absolute quadratic term before scaling is at most $`26\cdot176^2`$, and the absolute linear term is at most $`26\cdot176`$. Inactive fine knots have at least $`1/4096`$ of original slack. These bounds and interpolation prove strict descent everywhere.

For implementation, use a native expansion of $`d`$. Both $`u`$ and $`|d|`$ belong to $`O`$. The [odd mask identity](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) applies $`D_s`$ to one piece and its reflection with opposite signs at a cost in absolute coefficients of at most $`8s`$, by differencing two telescoping sums. The checker bounds the resulting cost after scaling by less than $`1/(13\cdot4096)`$. Subtracting the signed coefficients from this uniform weight at each positive fine distance produces the complement by ordinary exchanges.

### Choosing a smaller set at deficient rank

Take `010010001111111010101100001100`. All 30 cells are maximizing endpoints. Here $`m=7`$, the two ranks are both 27 and the slopes of the given $`d`$ vanish on $`K=(-4,-3,-1,1,2,3,11)`$. The interval rows start at $`-4,1,2`$. Marked magnitudes are 3 and 1. Using all disagreements in the first half for the positive labels gives row values $`(-31,-16,29)`$ for $`D+15g`$. The reachable set is $`\{1,2,3,4\}`$. This choice gives $`g\in O`$ and row values $`(-1,-1,-1)`$. In this example one can use the inward pair $`\sigma\pm D_{17}`$ directly in the pulse construction. In contact order,
```math
[\sigma,\sigma]_k+[D_{17},D_{17}]_k-B_\sigma(k)
=(3,2,2,2,1,2,1).
```

Run `python3 -I -O -B check_mirror_paths.py` here. The script also checks the mirror identity on an antisymmetric basis and the reachability rule for every balanced word through fourteen cells. A [separate internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2934#issuecomment-8081706323) checked the written argument and both examples, including a direct reconstruction at every fine knot on 26 cells. No Lean verification is claimed.

**Scope and comparison.** [Fang](https://hexagonmath.org/pdf/2612.00872v1) treats fixed-mean subdivisions. The cited earlier repository results supply the incidence and pulse constructions. [Ercan, sections 6–7 and 14](https://hexagonmath.org/pdf/2612.07534v1) discusses stationary probabilities and endpoint restrictions. The directed graph, mirror correction and flow above address tied intervals for binary words. The published moment reconstruction concerns approximation of the limiting constant. The unrestricted exchange and finite attainment questions remain open. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
