# From weak descent to a strict exchange in Erdős #36

**Partial theorem. Independent review is pending.** For every balanced binary word with peak ratio at most $`2/5`$, a feasible system of **linear** inequalities below suffices to lower the full peak by ordinary exchanges at nonnegative weights. The inequalities allow arbitrarily many consecutive ties on both signs. No rank condition on the distance columns and no quadratic sign condition on the initial move are needed.

In particular a finite partition attaining the limiting ratio would have to **fail the linear test**. The proof uses a uniform correction to the cell means and the first Fourier harmonic of the word. We also give an exact finite alternative under the linear hypotheses even when the harmonic vanishes. Feasibility of the linear test in general, universal exchange descent, finite attainment and the exact constant remain open.

## The linear test

Use $`L=2n`$ unit cells indexed from 0, red indicators $`a_i`$ with sum $`n`$ and blue indicators $`b_i=1-a_i`$ on the board. Extend both by zero. Use $`[v,w]_k=\sum_i v_iw_{i+k}`$. Write

```math
C(k)=[a,b]_k,\quad m=\max C,\quad K=\{k\in\mathbb Z:C(k)=m\},
\quad \sigma=b-a .
```

The real overlap of step profiles interpolates the integer counts affinely. A balanced density in the unit box with a smaller peak excludes attainment of the limiting ratio by the original partition. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Define $`F_j(i)=a_{i+j}-a_i`$ when both indices are on the board, and zero otherwise, using signed $`j`$. Put

```math
V_j=F_j+F_{-j},\quad D_j=F_j-F_{-j},\qquad
S=\mathop{\mathrm{span}}\{V_j\},\quad O=\mathop{\mathrm{span}}\{D_j\}
\qquad (1\le j\lt L).
```

Use these spaces of the **original** coloring. The uniform direction $`\sigma=n^{-1}\sum_j V_j`$ belongs to $`S`$. A real exchange uses the same on-board differences on the step functions. Ordinary exchanges mean a nonnegative combination of these real distances with final heights in the box. They preserve mass. Define

```math
\begin{aligned}
B_v(k)&=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k,
\\ H_k(i)&=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
\end{aligned}
```

For within-cell changes use integrals in the brackets. The overlap change for a perturbation $`v`$ is exactly $`B_v-A_v`$.

**Test.** Find $`d\in S`$ and $`u\in O`$ with

```math
\begin{aligned}
\sigma_i d_i&\ge1 &&\text{at every cell},
\\ B_d(k)&\le0 &&(k\in K),
\\ B_d(k)+B_d(k+1)+H_k\cdot u&\le-1 &&(k,k+1\in K).
\end{aligned}
\tag{1}
```

Equivalently require strictly inward signs, weak slopes on $`K`$ and $`H_k\cdot u\lt0`$ just when both endpoint slopes vanish on an active edge. To see sufficiency of the latter formulation, first enlarge $`u`$ to get margin one on those edges. Then enlarge $`d`$ to handle every remaining edge and every cell.

**Theorem.** If (1) holds and $`\sum_i a_i\exp(2\pi \mathrm{i} i/L)\ne0`$, ordinary distance exchanges on a common subdivision strictly lower the peak. The harmonic condition is automatic when $`m/n\le2/5`$.

When every active edge with two zero slopes also maximizes on the reflected edge, the second vector is automatic for $`2m\lt n`$. Indeed $`u=\sum_jD_j`$ gives $`H_k\cdot u=2m-n`$ on these edges by the [incidence identity](adjacent-contacts.md#an-explicit-direction-for-one-sign-and-a-necessary-condition-on-both-signs). In particular, for a palindrome with ratio at most $`2/5`$ it suffices to find the strictly inward weak mean $`d`$. There is no need to assume that the whole native path already keeps the peak from rising.

## Why the first harmonic is present at low peaks

This estimate applies to every complementary pair of densities on $`[-1,1]`$ of mass one. Let $`f`$ be the first density, $`r=\int xf(x)\,dx`$, $`z=\int e^{\pi\mathrm{i} x}f(x)\,dx`$, and $`P`$ the peak overlap. Then

```math
P\gt\frac25+\frac35r^2-\frac3{10}|z|^2.
\tag{2}
```

Take independent positions $`X,Y`$ with the two densities. The difference $`X-Y`$ has density bounded by $`P`$, mean $`2r`$ and variance $`2/3-2r^2`$ by complementarity. Its characteristic function at frequency $`\pi`$ equals $`-|z|^2`$. Apply

```math
T(x)=1+\tfrac12\cos(\pi x)-\tfrac12 x^2
```

to the **centered** difference. The expectation is at least $`2/3+r^2-|z|^2/2`$. The test function is positive for $`|x|\lt1`$ and negative for $`|x|\gt1`$. Indeed, at $`x=1+v`$ one needs $`1-\cos(\pi v)\lt2v+v^2`$ for $`v>0`$. Through $`1/2`$ use $`1-\cos(\pi v)\le\pi^2v^2/2\lt5v^2`$. Above $`1/2`$ use $`1+\sin(\pi(v-1/2))\le1+\pi(v-1/2)\lt4v-1\le2v+v^2`$. The integral of the positive part is $`5/3`$. Hence the expectation is strictly below $`5P/3`$. Equality would force the continuous difference density to equal $`P`$ throughout the interior and zero immediately outside. Continuity follows from translation continuity in the integral norm and boundedness of the densities. This proves (2).

Rescaling the word to this interval gives $`P=m/n`$. Its $`z`$ is the indicated discrete Fourier sum times the nonzero integral on the first cell. Thus $`P\le2/5`$ forces a nonzero coefficient. Haugland's upper bound is below $`0.381`$, so this includes every possible finite minimizer.

## The correction on integer contacts

For a contact $`k`$ put $`j=|k|`$, $`h=L-4m`$ and $`\Delta_k=m-C(-k)`$. Counting unlike pairs gives

```math
B_\sigma(k)=h-j+\Delta_k,\qquad A_\sigma(k)=B_\sigma(k)+\Delta_k .
\tag{3}
```

The second identity is the [uniform-direction calculation](cell-transfers.md#a-uniformly-weak-decrease-always-gives-a-strict-finite-move). It lets us offset a large uniform part of a quadratic term by a **second-order uniform change of means**.

Write $`\theta=2\pi/L`$ and $`c=\sum_i a_i\exp(\mathrm{i}\theta i)`$. When $`c\ne0`$, set

```math
x=|c|^{-1}\sum_{s=1}^{L-1}\cos(s\theta)V_s,\qquad
y=|c|^{-1}\sum_{s=1}^{L-1}\sin(s\theta)D_s.
```

At cell $`i`$, combining the two sums gives $`x_i+\mathrm{i}y_i=c\exp(-\mathrm{i}\theta i)/|c|`$. Indeed each other cell $`l`$ contributes the difference $`a_l-a_i`$ with phase $`\exp(\mathrm{i}\theta(l-i))`$, and the phases including $`l=i`$ sum to zero. Consequently

```math
A_x(k)+A_y(k)=(L-j)\cos(2\pi j/L).
```

For $`0\le t\le1`$ one has

```math
(1-t)\cos(2\pi t)\ge1-\frac{41}{10}t .
\tag{4}
```

Up to $`1/6`$ use $`\cos(2\pi t)\ge1-20t^2`$ and $`1+20t(1-t)\le1+100/36`$. From $`1/6`$ through $`1/4`$, concavity gives the chord $`6(1/4-t)`$, and multiplying by $`1-t`$ still gives at least $`4(1/4-t)`$. Above $`1/4`$, use $`\cos(2\pi t)\ge-(44/7)(t-1/4)`$. After multiplication and subtraction of the right side of (4), the lower bound is a quadratic with positive leading coefficient and negative discriminant.

Put $`\beta=41/10`$. By (3) and (4),

```math
9A_\sigma(k)+A_x(k)+A_y(k)-(9+\beta)B_\sigma(k)
\ge L-\beta h+(9-\beta)\Delta_k\gt0 .
\tag{5}
```

Indeed [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2) gives $`m/n\ge0.379005`$, so $`h/L\lt0.242`$ and $`1-0.242\beta>0`$. All four vectors $`3\sigma\pm x\pm y`$ point strictly inward, since both coordinates of the unit phase have absolute value at most one. Averaging their autocorrelations gives exactly the first three terms of (5).

## Realizing the correction without losing the interiors

Here is the general construction. Let $`Z=\{k\in K:B_d(k)=0\}`$. Suppose there are finitely many pairs $`s_l\in S,o_l\in O`$ with $`s_l\pm o_l`$ inward and a real number $`b_*`$ such that

```math
R(k)=\frac1p\sum_{l=1}^p(A_{s_l}(k)+A_{o_l}(k))-b_* B_\sigma(k)>0
\qquad(k\in Z).
\tag{6}
```

For (5) use $`p=2`$ with $`s_1=3\sigma+x`$, $`s_2=3\sigma-x`$, $`o_1=o_2=y`$ and $`b_*=9+\beta`$. If $`Z`$ is empty the native direction already suffices.

Start with the within-cell direction $`w^0(r)=d+\tau p_0(r)u`$, where $`p_0`$ is minus one in the first half and plus one in the second. The [half-cell formula](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) gives at $`k+v`$, $`0\le v\le1`$,

```math
B_{w^0}(k+v)=(1-v)B_d(k)+vB_d(k+1)+\tau\min(v,1-v)H_k\cdot u.
```

Use $`\tau>0`$ small. The direction is strictly inward and on each active edge the slope is strictly negative in the open interval by (1). In particular it has a uniform negative margin in the middle half of every such interval.

Leave the outer quarters of every cell unchanged. In the second quarter put many identical short periods. Use the following proportions in each period, writing $`\bar s=p^{-1}\sum_l s_l`$.

* For each $`l`$ and sign use $`(\eta/\delta)(s_l\pm o_l)`$ for a fraction $`\delta/(2p)`$ of the period.
* For the remaining fraction $`1-\delta`$ use $`(d-\tau u-\eta\bar s)/(1-\delta)`$.

Reflect into the third quarter, reversing the signs of all $`O`$ terms, including $`u`$. Choose $`\eta>0`$ small enough for the two remaining vectors to be strictly inward. Take $`0\lt\delta\lt1/2`$ rational. Call the resulting shape $`w`$. The period means are exactly the original values of $`w^0`$. The midpoint-even part of $`w`$ is in $`S`$ and its midpoint-odd part in $`O`$ at every phase.

At each integer shift, the two phases in the overlap coincide. Averaging the products over the periods gives

```math
A_w(k)=\frac{\eta^2}{2\delta p}\sum_l(A_{s_l}(k)+A_{o_l}(k))+O(1)
```

where the remainder stays bounded as $`\delta`$ goes to zero. The first variation there remains $`B_d(k)`$. Set $`q=b_*\eta^2/(2\delta)`$. By (6) we may fix one sufficiently small rational $`\delta`$ for which $`A_w(k)-qB_\sigma(k)>0`$ throughout $`Z`$.

Taking enough periods preserves strict negativity inside all original active edges. Indeed the integral of $`w-w^0`$ up to any within-cell cut is zero outside the middle half, and inside it is bounded in each coordinate by the period length times a fixed bound after $`\delta`$ has been chosen. The first variation uses only such integrals at $`v,1-v`$, since each translated color has at most one cut per cell. The error is therefore zero near the ends and uniformly small elsewhere. This is the [inward-pulse construction](adjacent-contacts.md#exact-test-at-a-prescribed-weak-mean-direction) with a new correction to the means.

Use the profile

```math
a+\epsilon w+\epsilon^2 q\sigma.
\tag{7}
```

For (5), $`q>0`$, so even a vanishing coordinate of an inward pulse causes no box problem. For general (6) one may first add a sufficiently small positive multiple of $`\sigma`$ to each $`s_l`$ to make the signs strict while preserving the strict inequalities. At the zero knots the leading change is $`\epsilon^2(qB_\sigma-A_w)\lt0`$. Every other maximizing knot of the common fine grid falls to first order. Inactive knots have strict slack. For small enough $`\epsilon>0`$ the box constraint and the strict improvement thus hold at once, including between knots by interpolation.

Finally, the [distance identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) give signed expansions for both changes on this fixed subdivision. All pieces may have rational lengths, so take a common grid of $`2N`$ fine cells. If the change in (7) has distance coefficients $`\gamma_j(\epsilon)`$, use the ordinary coefficients $`1/N-\gamma_j(\epsilon)`$. They are nonnegative for sufficiently small positive $`\epsilon`$, since each $`\gamma_j(\epsilon)`$ tends to zero. Their result is the complement of (7), with all overlap lags reflected. This is a single combination of ordinary exchanges on the original word.

## An exact alternative even with a missing harmonic

The following statement uses only (1). Let $`J`$ consist of positive $`j`$ at which **both** $`j,-j`$ are in $`K`$. Ordinary exchanges fail to improve the peak at every feasible amplitude **if and only if** there is a probability $`\rho`$ on $`J`$ such that

```math
\sum_j j\rho_j=h,\qquad
Q(v)=\sum_j\rho_j A_v(j)\le0
\quad\text{for every }v\in S\text{ and for every }v\in O .
\tag{8}
```

These are two negative semidefinite matrix constraints on the indicated subspaces separately. The obstruction implies failure even for arbitrary finite measures on real distances. That direction of the assertion does not require (1).

**Sufficiency of the obstruction.** By (3), $`Q(\sigma)=0`$. Since $`\sigma\in S`$, polarizing $`Q(\sigma+t v)\le0`$ for both signs of $`t`$ shows that the cross term vanishes for every $`v\in S`$. That cross term is the weighted sum of $`B_v(j)+B_v(-j)`$, by expanding $`\sigma=b-a`$. Now take any real exchange $`w`$. Its cell means belong to $`S`$, so the linear term in the weighted average over the signed lags with weights $`\rho_j/2`$ vanishes. For reflected phases $`r,1-r`$ its two vectors are $`s+o,s-o`$ for $`s\in S,o\in O`$. The averaged quadratic expression is $`Q(s)+Q(o)\le0`$. Integrating proves that the weighted overlap cannot decrease. The phase identities hold for each single distance and hence almost everywhere for a finite measure by Fubini and linearity.

**Necessity under (1).** If (8) is infeasible and $`J`$ is nonempty, there are finitely many $`x_l\in S,y_l\in O`$ and a real $`\alpha`$ such that

```math
\sum_l(A_{x_l}(j)+A_{y_l}(j))-\alpha(h-j)>0\qquad(j\in J).
```

Indeed the vectors on the left form a convex cone, with nonnegative scalings absorbed by square roots. If it misses the open positive orthant, separation gives a nonzero nonnegative functional nonpositive on the cone. Normalizing it gives (8), since the coefficient of $`h-j`$ is free. Closedness of the cone is unnecessary. Use a zero pair if needed, including when $`J`$ is empty.

With $`p`$ pairs, replace each by the two pairs $`(C_0\sigma\pm\sqrt p\,x_l,\sqrt p\,y_l)`$. For large $`C_0`$ both signs give strictly inward shapes even after adding or subtracting the odd term. Take $`b_*=C_0^2+\alpha`$ in (6), now with $`2p`$ pairs. At paired contacts (6) is the strict inequality just obtained. At all other contacts its left side grows as $`C_0^2\Delta_k`$ by (3), so one large $`C_0`$ suffices. The construction of (7) gives descent. This proves the alternative.

## What a finite minimizer would still have to satisfy

For a word attaining the limiting ratio, infeasibility of (1) gives a purely linear obstruction. Write $`E=\{k:k,k+1\in K\}`$. There are nonnegative cell weights $`r_i`$, contact weights $`\lambda_k`$ and edge weights $`\mu_k`$ supported on $`E`$ with

```math
\begin{aligned}
\sum_i r_i+\sum_{k\in E}\mu_k&>0,
\\ \sum_{k\in K}(\lambda_k+\mu_k+\mu_{k-1})B_v(k)&=\sum_i r_i\sigma_i v_i
&& (v\in S),
\\ \sum_{k\in E}\mu_k H_k\cdot w&=0 && (w\in O).
\end{aligned}
```

Take missing weights to be zero. This is exactly Farkas' alternative applied to (1), using $`-\sigma_i d_i\le-1`$ for the first rows. If some strictly inward weak $`d`$ exists, testing the equality on it forces all $`r_i`$ to vanish. Then some edge has positive weight, both its endpoints have zero slope for **every** weak inward direction, and the contact combination annihilates every native distance. In particular, isolated zero slopes cannot obstruct the construction in that case.

This conclusion constrains a putative finite minimizer. Failure of (1) alone does not prove failure of all exchanges.

## A finite example and reproducible checks

Use the 18-cell word `001001111101011000` from the [range example](exchange-range.md#an-18-cell-partition-that-needs-a-changing-ratio-of-weights-at-short-range). It has peak four and every cell is a maximizing endpoint. Both distance spaces have dimension 15. In cell order use

```text
d = 2 2 -2 1 2 -1 -1 -2 -1 -2 3 -2 1 -5 -2 3 2 2
```

The direction is strictly inward and belongs to $`S`$. Its slopes in increasing order of the ten contacts are

```text
-1 -3 0 0 0 0 -6 -5 -8 -12
```

Thus $`Z=\{-2,-1,1,2\}`$. The midpoint rows at $`-2,1`$ give $`-2,-1`$ on $`u=-D_{13}`$. Small positive scaling of $`u`$ gives the strict inequalities on the two zero edges while retaining a negative margin on the others, and a joint scaling then gives (1). The autocorrelation of $`d`$ at 2 is $`-3`$. The unrefined move therefore raises that knot by $`3\epsilon^2`$, and an additional uniform quadratic correction to that move alone has zero slope there.

Here is a rational version of the pulse certificate. For $`j=1,\ldots,17`$ take the coefficients of $`V_j`$ in $`x`$ and $`D_j`$ in $`y`$ from the first and second lines, respectively.

```text
 9  8  5  2 -2 -5 -8 -9 -10 -9 -8 -5 -2  2  5  8  9
 3  6  9 10 10  9  6  3   0 -3 -6 -9 -10 -10 -9 -6 -3
```

Use the two pairs $`(100\sigma\pm x,y)`$ and $`b_*=15000`$. The inequalities in (6) hold even on all ten contacts. For (7) the checker takes $`\tau=1/16`$, $`\eta=1/200`$, $`\delta=1/64`$ and $`2^{14}`$ periods in the second quarter. On the middle halves of the maximizing intervals, the first-order margin before inserting the periods is at least $`1/64`$. Each cell has one sign throughout, so a partial-period integral of the difference from the base has magnitude at most twice the absolute base integral on a whole period. Summing over both cuts in each of the 18 cells bounds the slope error by $`729/131072\lt1/64`$. The corrected quadratic margins at magnitudes 1 and 2 are $`459482/39375`$ and $`511967/57600`$. The original word also admits other successful exchanges. The example tests the upgrade of this specified mean on two opposite tied intervals.

Run `python3 -I -O -B check_harmonic_correction.py` here. The [exact checker](check_harmonic_correction.py) reuses the campaign's rational linear algebra, contact and midpoint tests. It verifies the scalar bounds, ranks, slopes, inward signs and quadratic certificate. The continuum argument is a written proof. No Lean verification is claimed.

**Scope and prior work.** [Fang's fixed-mean analysis](https://hexagonmath.org/pdf/2612.00872v1) and the earlier [cell transfers](cell-transfers.md), [midpoint test](adjacent-contacts.md), [moving means](moving-cell-means.md), [reflection rates](reflection-rates.md) and [endpoint construction](endpoint-correlations.md) give the underlying first-variation and refinement methods. The new step permits a quadratic uniform change of means alongside inward pulses. The first harmonic then supplies a common positive margin at every contact, without a same-color support test, a restriction on end colors or an assumption of nonnegative autocorrelations for the initial mean. Condition (8) describes an obstruction at **all amplitudes** under the stated linear hypotheses. We have no example satisfying (8) and no proof that (1) always holds.
