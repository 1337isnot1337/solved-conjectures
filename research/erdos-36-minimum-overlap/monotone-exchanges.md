# Decreasing distance weights at long tied maxima

Let $`a`$ be a balanced binary word on $`L=2n`$ unit cells. Extend it and its on-board complement $`b`$ separately by zero. The peak $`P(f)`$ is the largest signed overlap of a profile with its complement, in cell units. Write $`m=P(a)`$, and $`K`$ for the integer shifts where this maximum occurs. Let $`V_s(x)`$ sum $`a(x\pm s)-a(x)`$ over the on-board neighbors. These ordinary exchanges preserve total mass. A feasible fractional profile with smaller peak excludes finite attainment by this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2)

**Research result awaiting independent review.** The word `11111100010110000110000000001100010011111111` has seventeen consecutive maximizing shifts, from −18 through −2. Every cell participates in a maximizing pair. On **every uniform subdivision**, every ordinary exchange with weights $`tq^{j-1}`$ at distance $`j/d`$, for $`0\le q\le1`$ and any feasible $`t\ge0`$, leaves the peak at least nine. A constant density of exchanges through distance nine lowers its normalized peak from $`9/22`$ below $`287/704`$, on every subdivision and in the continuum. Repeating each cell $`d`$ times gives $`16d+1`$ consecutive maximizing integer shifts.

A second word, `0000010110011110101111111010110011000000`, has ten consecutive positive maxima from 9 through 18, peak eight, and every cell participates. On every subdivision, **all nonincreasing distance weights** meet positive first-order barriers near both the word and its color complement. A finite combination of two uniform distance ranges lowers the normalized peak from $`2/5`$ below $`383/960`$ on all those grids. The proof and [standard-library checker](check_monotone_exchanges.py) give the exact bounds. Both initial ratios already exceed [Haugland's upper bound](https://arxiv.org/abs/1609.08000). General finite attainment remains open.

## An exact test across all subdivisions for a geometric weighting

Define the native left and right vectors $`l,r`$ by summing the one-sided differences at distances $`h=1,\ldots,L-1`$ with weights $`Q^{h-1}`$. Put $`Q=q^d`$, $`S=\sum_{y=0}^{d-1}q^y`$, $`p=q^{d-1}`$ and $`T=tS`$. On fine cell $`di+y`$ the increment equals
```math
T(q^y l_i+q^{d-1-y}r_i).
```
Indeed the $`d`$ fine distances to a native neighbor $`h`$ cells to the left start at $`(h-1)d+y+1`$. The right distances start at $`hd-y`$. Write $`[u,v]_k=\sum_i u_i v_{i+k}`$ with zero extension. Set
```math
B_k=[l+r,b]_k-[a,l+r]_k,\quad X_k=[l,l]_k+[r,r]_k,\quad Y_k=[l,r]_k+[r,l]_k.
```
Averaging the exact quadratic change over the phases gives the change at a native contact as $`(TS/d)(B_k-T(A X_k+H Y_k))`$, where
```math
A=(1+Q)/(1+q),\qquad H=dp/S .
```
For $`d=1`$, both factors are one. For $`d\ge2`$, write $`x=\sqrt Q`$. Then
```math
(1+Q)/2\le A\le(1+Q)/(1+x),\qquad 2Q/(1+Q)\le H\le2x/(1+x).
```
For the lower bound use $`S/d\le(1+p)/2`$ by convexity of the exponential and $`p\ge Q`$. For the upper bound $`H=Qd(\exp(-\log Q/d)-1)/(1-Q)`$ decreases with $`d`$ by convexity, and at $`d=2`$ it equals $`2x/(1+x)`$. Endpoints follow by continuity.

For the native grid choose $`D=\lvert l_i+r_i\rvert`$. On finer grids choose $`D=\lvert l_i+Qr_i\rvert`$ or the reversed expression. All summands point inward, so feasibility at phase zero or $`d-1`$ implies $`0\le z=TD\le1`$. On the listed scale intervals $`D>0`$. The checker's tables cover the whole unit square in scale and $`z`$, using $`Q`$ as native scale and $`x`$ as refined scale. Each rectangle names one original contact $`k`$ satisfying
```math
D B_k-z(A X_k+H Y_k)\ge0 .
```
The proof checks both amplitude endpoints and all corners of the displayed bounds on $`A,H`$. In the refined case multiply by $`2(1+x)(1+x^2)>0`$. Every resulting univariate polynomial has nonnegative Bernstein coefficients on its scale interval. The native and refined covers have 11 and 15 rectangles, respectively. The code constructs the polynomials from the word, verifies each sign in integers, and checks exact coverage with the same normalization through each amplitude slice. Hence some original maximizing shift always retains its height. A continuum exponential density also cannot improve the peak. Rounding it onto a fine grid by the [cell-average identity](exchange-grid.md#rounding-distances-preserves-feasibility) integrates it against translates of one triangular function, producing geometric weights. These feasible cell averages converge in integral norm, hence in peak.

## Two barriers for arbitrary decreasing weights

Write $`G=1-2a`$ on the board, $`H_s=\sum_{j=1}^s V_j`$, $`D_s=\|H_s\|_1`$, and $`M_{ks}=[H_s,b]_k-[a,H_s]_k`$. The average within each native cell of a decreasing fine-grid mixture $`v`$ has nonincreasing native distance coefficients. Indeed each interior coefficient is the weighted sum against a translate of the same triangular function. The claim also holds for a decreasing density on real distances. Projection preserves inward signs, integral norm and slopes at native shifts. [Projection identity](exchange-distances.md#all-real-distances-in-the-first-order-test)

For the ten-shift word let $`\gamma=23/1868`$ and $`\eta=9353/75414`$. A probability on shifts $`6,7,10`$ proportional to $`(631,132,1105)`$ satisfies $`\sum_k\lambda_k M_{ks}\ge\gamma D_s`$ for every cutoff. Every nonincreasing nonnegative vector of coefficients is a positive combination of cutoffs, allowing zero coefficients. Thus some native contact has slope at least $`\gamma\|v\|_1`$.

For the other end put $`u=G-v`$. The color complement of $`a+v`$ is $`a+u`$ on the board and has the same peak by reversal of shift. Since $`\sum_j V_j=nG`$, the projected coefficients of $`u`$ are nondecreasing and may be signed. The probabilities on $`-11,-7,-3,-2,-1,9`$ proportional to $`(1645,1131,3756,14186,12424,4565)`$ satisfy $`\sum_k\lambda_k M_{ks}\le\eta D_s`$, with equality at $`s=L-1`$. Write the increasing coefficient vector as a signed constant minus nonnegative cutoffs. The constant uses the equality. Since $`u`$ is inward, pairing it with $`G`$ gives its integral norm. This gives a contact slope of at least $`\eta\|u\|_1`$. The verifier supplies feasible primal directions on the native board attaining both normalized slope bounds. At the complement, subtracting a sufficiently small multiple of the increasing coefficients from the constant $`1/n`$ implements the primal direction by decreasing nonnegative weights.

At every shift the quadratic correction has magnitude at most $`\|v\|_\infty\|v\|_1`$, and likewise for $`u`$. Consequently **any successful decreasing exchange** must satisfy both
```math
\|v\|_\infty>\gamma,\qquad \|G-v\|_\infty>\eta .
```
The constants are sharp for the linear slopes. The minimum amplitudes of successful finite moves have not been determined.

## Finite moves on every grid

Write $`J_r=\int_0^r V_s\,ds`$. On the seventeen-shift word use $`f=a+J_9/16`$. On the ten-shift word use $`f=a+(4J_3+J_8)/42`$. For integer $`r`$, $`J_r`$ is affine inside cell $`i`$. The contributions of cells strictly between $`i-r`$ and $`i+r`$ are constant. The contributions of the two outer cells have weights $`1-y,y`$ at phase $`y`$, omitting off-board cells. These formulas verify the box and total mass. On every subdivision, averaging $`J_r`$ in each fine cell gives exchange weights $`1/d`$ through distance $`(rd-1)/d`$ and $`1/(2d)`$ at $`r`$ by triangular projection. Thus each projected move has decreasing weights.

Write $`s_i`$ for the on-cell slope of $`f`$. For $`t=k+y`$ with $`0\le y\le1`$, $`C_f(t)`$ is cubic on each unit lag interval, by integrating products of affine functions over the two pieces cut at phase $`1-y`$. At a fine-grid knot the overlap of the projected profile is exactly
```math
C_f(t)+\frac{(1-y)[s,s]_k+y[s,s]_{k+1}}{12d^2}.
```
This is the within-fine-cell covariance, using variance $`1/(12d^2)`$ for the coordinate on one fine cell. For every signed interval the verifier bounds the two cubics obtained by taking $`1/d^2=0,1`$. It computes four rational values of the original cubic by exact integration, converts to Bernstein form and bisects four times. Both upper bounds are strictly below $`9-1/32`$ and $`8-1/48`$ for their respective words. All intermediate coefficients of the correction follow by convexity, and the grid profile is affine between fine lag knots. This proves the normalized bounds in the introduction.

The [earlier geometric result](geometric-exchanges.md) concerns geometric weights on *paired circular distances*. Here the weight decreases with the ordinary on-board distance. The [three-shift exclusion](four-consecutive-shifts.md) handles arbitrary words whose longest run has at most three members. The bounded prior check covered both permanent branches, the two open reviews, Haugland, White, the [fixed-mean refinement paper](https://hexagonmath.org/pdf/2612.00872v1) and the [bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html). The present obstruction applies to one geometric progression at a time. The existence of some successful exchange for every word with longer tied runs remains open.

```sh
python3 -I -O -B check_monotone_exchanges.py
```
