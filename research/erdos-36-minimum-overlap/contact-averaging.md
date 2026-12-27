# Averaging exchanges over the maximizing shifts

**Research result for Erdős #36. Independent mathematical review is pending.** A single vector of cell weights can certify simultaneous strict descent at arbitrarily many maximizing shifts. The test below uses the number of unlike neighbors at each cell and which neighbors lie on the board. It has no assumption on the number, signs or spacing of the maximizing shifts.

There is a limit to this argument. Weighting exchange distances by the very distribution of contacts being tested can fail, even when the distribution has full support. On an explicit partition no nonnegative combination of this average, its complementary-distance average and the uniform exchange improves the peak at **any feasible amplitude**. Changing the relative weights on eight of the same distances gives an improvement. The general distance-exchange question, finite attainment and the exact limiting constant remain open.

## A test on the cells

Use the [usual notation](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s) on $`L=2n`$ unit cells. The balanced red and blue indicators $`a,b`$ are both zero off the board. Write $`C(k)=\sum_i a_i b_{i+k}`$, $`m=\max C`$ and $`K=\{k:C(k)=m\}`$ at integer knots. Let $`V_s`$ add the difference $`a_j-a_i`$ at $`i`$ for each on-board neighbor $`j=i\pm s`$. The slope of the overlap at $`k`$ in direction $`v`$ is $`B_v(k)=\sum_i v_i(b_{i+k}-a_{i-k})`$. Real shifts and distances use the corresponding translations of unit step functions and integrals.

For $`k\in K`$ let $`d_k(i)`$ count unlike neighbors at distance $`|k|`$. Write $`\ell_k(i)`$ for the indicator that the following site is on the board. Use $`i+k`$ at a blue cell and $`i-k`$ at a red cell. Put
```math
N_k=\sum_i\ell_k(i),\qquad T_k=2d_k-\ell_k.
```
For any real vector $`w`$ on the cells set
```math
\delta=\min_{k\in K}\left(2\langle w,T_k\rangle-\|w\|_2^2-N_k\right).
\tag{1}
```

**Theorem.** If $`\delta>0`$, a convex mixture of the ordinary exchanges $`V_{|k|}`$, $`k\in K`$, has slope at most $`-\delta/4`$ at every contact. In particular the full real peak can be lowered. The vector $`w`$ is a test vector and need not satisfy any mass or box condition.

To prove this, write $`\sigma=1-2a`$ on the board. At either color one has
```math
V_{|k|}=\sigma d_k,\qquad
\sigma_i(b_{i+k}-a_{i-k})=\ell_k(i)-d_k(i).
```
For instance, at red the right side is the presence of the backward neighbor minus both blue-neighbor indicators. This is $`a_{i-k}-b_{i+k}`$. At blue it is the presence of the forward neighbor minus both red-neighbor indicators.

Let $`\lambda`$ be any probability on the integer contacts. Overbars denote averaging with this probability. The response to the mixture with exactly the same weights satisfies
```math
4\sum_k\lambda_k B_{\overline V}(k)
=4\langle\bar d,\bar\ell-\bar d\rangle
=\|\bar\ell\|_2^2-\|\bar T\|_2^2,\qquad
\overline V=\sum_j\lambda_j V_{|j|}.
\tag{2}
```
Here is a quantitative constraint on **every** first-order obstruction, meaning a probability whose average slope on every ordinary distance is nonnegative. For every $`w`$ such a probability satisfies
```math
\sum_k\lambda_k\left(N_k+\|w\|_2^2-2\langle w,T_k\rangle\right)
\ge
\|\bar T-w\|_2^2+
\sum_i \bar\ell(i)(1-\bar\ell(i)).
\tag{3}
```
Indeed the left side minus the right side is exactly (2). The last sum accounts for variation in which neighbors are present, including changes between opposite signs.

Under (1) with positive margin, the average slope in (2) is at most $`-\delta/4`$ for every probability. Finite minimax on rows $`k`$ and columns $`V_{|j|}`$ then gives a **single** mixture with the stated bound. It preserves mass and points inward at each cell. At small positive amplitude the quadratic remainder is dominated by the strict slope at each contact, and inactive integer knots have slack. The overlap interpolates affinely between knots. This excludes attainment of the limiting ratio at the original word by the continuous characterization. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For a geometric interpretation, completing the square makes the test the intersection of open balls
```math
\|w-T_k\|_2^2\lt\|T_k\|_2^2-N_k=-4B_{V_{|k|}}(k).
```
Each squared radius is at least $`4m`$ by the [diagonal estimate](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s). To search for $`w`$ one can maximize the minimum in (1), a concave function. The test only needs a feasible point.

### An example with long ties

For the word and the vector $`3w`$ below the peak count is six. Every cell belongs to a maximizing pair.
```text
11000100100001111101010011
2 2 3 4 2 5 2 2 5 1 2 2 4 3 2 3 3 3 4 2 3 3 3 2 2 2
```
The maximizing shifts are $`-13,-12,-10,-7,-6,-5,-4,-3,-2,-1,1,2,3,4,6`$. The minimum in (1) is $`15/9`$, giving simultaneous descent by at least $`5/12`$ per unit amplitude. No single real distance has strictly negative slopes at all these knots. On each consecutive pair of integer distances the checker finds one row nonnegative at both. At a fixed native shift the slope is affine between consecutive integer distances by [projection onto the native cell means](exchange-distances.md#all-real-distances-in-the-first-order-test).

Repeat every bit and every entry of $`w`$ exactly $`r`$ times. For a shift $`rj+u`$, $`0\le u\lt r`$, a sum of a fixed cell weight times a forward-neighbor indicator uses the weights $`r-u,u`$ on the two original sums at $`j,j+1`$. The same holds for the backward neighbor. Thus every term inside (1) interpolates with these weights, just as the overlap does. The new margin is $`5r/3`$, including all intervening maximizing knots. The negative run alone contains $`6r+1`$ consecutive maxima. Endpoint coverage and the obstruction to using one distance persist by scaling.

## When the same averaging rule fails

Use the second word of [Decreasing distance weights](monotone-exchanges.md), with $`L=40`$, $`m=8`$, 26 maximizing knots and every cell a maximizing endpoint.
```text
0000010110011110101111111010110011000000
```
Let $`S=(-7,-5,-4,-3,-2,-1,6,9,10,13)`$, all maximizing, and let $`\lambda_0`$ be uniform on $`S`$. For any probability $`\rho`$ on real maximizing shifts put
```math
U_\rho=10\int V_{|t|}\,d\rho(t),\qquad
W_\rho=10\int V_{L-|t|}\,d\rho(t),\qquad
G=1-2a=\frac1{20}\sum_{j=1}^{39}V_j.
```

**Finite-amplitude obstruction.** For any probability $`\nu`$ on these real maxima and $`0\le\eta\le 10^{-5}`$ take $`\rho=(1-\eta)\lambda_0+\eta\nu`$. No feasible profile
```math
a+\alpha U_\rho+\beta W_\rho+zG,\qquad \alpha,\beta,z\ge0
```
has peak below eight. One may give $`\nu`$ full support on all maximizing intervals and isolated maxima. One can instead obtain native-grid distributions positive at every maximizing knot by taking $`\nu`$ uniform on the native contacts and $`\eta>0`$.

For the proof write $`F_\rho(\alpha,\beta,z)`$ for the sum over the **fixed ten shifts** $`S`$ of the changes in the overlaps. Expanding the linear and quadratic terms at $`\lambda_0`$ gives
```math
\begin{aligned}
F_{\lambda_0}={}&7\alpha+3\beta+24z+
675\alpha^2+72\alpha\beta+24\beta^2
\\ &-69\alpha z-21\beta z-28z^2 .
\end{aligned}
```
The [checker](check_contact_averaging.py) derives the coefficients from signed products and gives $`\|U_{\lambda_0}\|_\infty=15`$, $`\|W_{\lambda_0}\|_\infty=4`$. In particular the average of the slopes in (2) is $`7/100>0`$ at $`\lambda_0`$. No vector $`w`$ can pass (1) here.

Both sampled directions have absolute value at most 20 and always point inward. Each changes by at most $`20\eta`$ pointwise under the indicated mixing. Each of the first two linear coefficients changes by less than one, since $`10\cdot40\cdot20\eta\lt1`$. Each pure square coefficient changes by less than four by the bound $`10\cdot40\cdot2\cdot20^2\eta`$. The mixed coefficient of $`\alpha\beta`$ changes by less than eight. Each mixed coefficient involving $`z`$ changes by less than one by $`10\cdot40\cdot2\cdot20\eta`$. The pure $`z`$ terms are unchanged.

For $`0\le z\le1/2`$ we therefore have
```math
\begin{aligned}
F_\rho &\ge 6\alpha+2\beta+24z-28z^2
+670\alpha^2+19\beta^2-70\alpha z-22\beta z
\\ &\ge 6\alpha+2\beta+24z-37z^2\ge0.
\end{aligned}
```
Indeed $`70^2/(4\cdot670)+22^2/(4\cdot19)\lt9`$.

For $`z\ge1/2`$, set $`y=1-z`$. Box feasibility and the common inward sign imply $`0\le y\le1/2`$, $`14\alpha\le y`$ and $`3\beta\le y`$, using the lower bounds on the two perturbed suprema. Complement the profile. This preserves the peak and changes the parameters to $`(-\alpha,-\beta,y)`$. The quadratic cross terms with $`y`$ now have positive coefficients. Thus
```math
F_\rho(-\alpha,-\beta,y)\ge 24y-28y^2-8\alpha-4\beta\ge0.
```
In either orientation at least one tested overlap is at least eight. The argument also applies under every dilation, scaling all distances and using the corresponding uniform direction. This obstruction concerns the specified averaging rule. It gives no obstruction to choosing other relative weights on the same distances.

## How many distances are needed on this word?

For **strict first-order descent** over the entire real maximizing set the following minima are sharp. The listed positive combinations work at sufficiently small amplitude.

| Allowed distances | Minimum | Distances in order | Integer weights in order |
|---|---:|---|---|
| Maximizing integer magnitudes | 8 | 1, 2, 3, 4, 5, 6, 10, 13 | 133, 21, 16, 19, 27, 40, 32, 11 |
| All integers | 4 | 1, 2, 3, 34 | 6, 4, 1, 15 |
| All real distances | 3 | $`4/3,3,34`$ | 17, 5, 28 |

All eight distances of the first row come from $`S`$. For each row, the largest active slope in grid counts is minus one, using three subdivisions for the last row. The slope between consecutive grid knots is affine. The verifier checks the active knots on the indicated grid and the full peak with denominator $`4L'(1+\|v\|_\infty)^2`$ for grid size $`L'`$ and the listed direction $`v`$.

For the lower bounds, take the 26 native slope rows and the 13 nonnegative sums in `SUMS` in the verifier. For each seven-element subset of the 17 maximizing magnitudes, a row or sum is nonnegative at every selected distance. This covers 19,448 subsets. The same test covers all 9,139 integer triples. For two real distances use the union of the two adjacent integer pairs bracketing them, allowing null distances 0 and 40 at the boundary. A common row or sum is nonnegative at all their endpoints for all 780 choices of two distinct unit intervals. If both distances lie in one interval, include any second interval. Projection at the native knots proves the bound. The extra sums can be found by linear feasibility on subsets left uncovered by the original rows. Only integer arithmetic is used for verification. These minimality results make no claim about the least support at finite amplitude.

## Reproduction and scope

```sh
python3 -I -O -B check_contact_averaging.py
```

The first variation, the uniform and complementary distances, and the support test using row sums come from [plateau exchanges](plateau-exchanges.md), [distance exchanges](exchange-distances.md) and [shift distribution](shift-distribution.md). The 40-cell word and its earlier result for monotone weights belong to [the earlier note](monotone-exchanges.md). The cell criterion, finite obstruction to the sampling rule and sharp support counts on this word are the claims submitted here. Both examples have ratios above [Haugland's upper bound](https://arxiv.org/abs/1609.08000). They illustrate the scope of the method. Neither determines the limiting constant.
