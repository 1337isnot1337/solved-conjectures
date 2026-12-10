# Uniform approximation of all feasible distance exchanges

Fix any balanced binary partition with $`L=2n`$ unit cells. Let $`p_*`$ be the infimum of the **normalized** peak overlap after any nonnegative combination of the [distance exchanges](exchange-range.md#a-second-order-condition-for-lowering-the-peak), at any feasible amplitude. Allow any finite nonnegative measure of distances. Let $`p_q`$ be the same minimum allowing only distances $`j/q`$, where $`q`$ is a positive integer. Then
```math
p_q-\frac1q\le p_*\le p_q .
```
The bound is uniform in the board size, the original coloring, and the number and amplitudes of the exchanges. In particular a strict improvement exists if and only if some dyadic grid admits a strict improvement with rational nonnegative weights. The theorem reduces the unrestricted exchange question for a fixed partition to a sequence of finite optimizations. Proving strict improvement for every partition with three or more tied shifts remains open. Independent mathematical review is pending.

## A bound on the total exchange at cell edges

Write $`a_i`$ for the initial red indicator. For $`0\le j\le L`$ let $`E_j`$ be the number of unordered pairs of cells at integer distance $`j`$ with opposite colors, with $`E_0=E_L=0`$. Restrict distances to $`[0,L]`$, as larger ones act trivially. Define
```math
N(s)=E_{\lfloor s\rfloor}+E_{\lceil s\rceil}.
```
Every feasible nonnegative exchange measure $`\eta`$ satisfies
```math
\int N(s)\,d\eta(s)\le L .
```

Indeed, at every point of a given cell all exchanges have the same weak sign. Feasibility of $`f=a+\int V_s\,d\eta(s)`$ therefore bounds $`\int\lvert V_s(x)\rvert\,d\eta(s)`$ by one almost everywhere. For each of the $`2L`$ one-sided cell edges, take a sequence of such points approaching from inside. At a noninteger distance $`s=d+u`$, the two neighbors of the left edge of cell $`i`$ lie in cells $`i+d,i-d-1`$ when on the board. At its right edge the neighbors lie in $`i+d+1,i-d`$. Each opposite-color pair at distance $`d`$ or $`d+1`$ contributes two to the sum of the one-sided limits of $`\lvert V_s\rvert`$, one at either end of the transfer. At an integer distance $`s=j`$ each pair contributes four, and $`N(j)=2E_j`$. Thus the summed limits equal $`2N(s)`$ for every distance. Fatou’s lemma on the $`2L`$ edge constraints proves the bound. A distance with $`N(s)=0`$ has zero direction almost everywhere. On discarding these null directions, the total measure is at most $`L`$.

## Rounding distances preserves feasibility

Let $`h=1/q`$ and write $`P_h`$ for averaging on each cell of width $`h`$. For $`s=(j+\theta)h`$, $`0\le\theta\le1`$, the exchange identity is
```math
P_h V_s=(1-\theta)V_{jh}+\theta V_{(j+1)h}.
```
Each directed summand on a fine cell sees its two neighboring fine-cell values in these proportions. The off-board contribution is zero and obeys the same identity. This is the [cell-mean identity used for first-order slopes](exchange-distances.md#all-real-distances-in-the-first-order-test), applied on the refined grid. Rounding each exchange weight in those proportions therefore gives exactly $`g=P_h f`$. The rounded profile is attainable by exchanges, takes values in $`[0,1]`$ and has the original mass.

For the error, consider a single noninteger distance $`s=d+u`$ in original cell units. Each opposite-color pair at distance $`d`$ transfers across two intervals of length $`1-u`$ in its two cells. Each such pair at distance $`d+1`$ transfers across intervals of length $`u`$. Each interval is anchored at an original cell edge, and its contribution has height $`1`$ or $`-1`$. Averaging one such indicator changes it only on the fine cell containing its moving endpoint. If the indicator occupies fraction $`z`$ there, its $`L^1`$ error is $`2hz(1-z)\le h/2`$. There are two intervals per pair. At integer distances averaging changes nothing. The triangle inequality and the edge bound now give
```math
\int\lvert f-g\rvert
\le\int\|V_s-P_hV_s\|_1\,d\eta(s)
\le h\int N(s)\,d\eta(s)\le hL .
```

## Passing from profile error to peak error

Write $`C_f(t)=\int f(x)(\mathbf1_I-f)(x+t)\,dx`$ for the overlap in cell units and put $`e=f-g`$. For $`t`$ a multiple of $`h`$, both terms linear in $`e`$ vanish because $`e`$ has zero mean in every fine cell. Consequently
```math
C_g(t)=C_f(t)+\int e(x)e(x+t)\,dx
\le C_f(t)+\int e(x)^2\,dx .
```
This aligned-shift cancellation is the known fixed-mean calculation. On a fine cell with mean $`z`$ the positive and negative parts of $`e`$ have equal integrals. Pointwise $`e^2\le(1-z)e_++z e_-`$. Integration on each cell gives $`\int e^2\le\frac12\int\lvert e\rvert`$. Since $`g`$ is a grid profile, its full peak occurs at a grid shift. Thus its peak exceeds the peak of $`f`$ by at most $`hL/2`$ in cell units. Dividing by $`n=L/2`$ gives $`1/q`$. Infimizing over $`\eta`$ proves the claim. [Prior fixed-mean identity, `3.1](https://gocheckyourself.org/reports/gcy-p87-erdos36-upper-record-v1/) · [Earlier repository formulation](README.md#necessity)

The constant in the aligned-shift error bound is sharp in the limit even for one exchange. Take an alternating binary word of even length $`L`$, choose $`q\ge2`$ and give distance $`1/(2q)`$ weight one. The move swaps strips of that width on both sides of each of the $`L-1`$ color boundaries. All $`2(L-1)`$ strips occupy half of distinct fine cells. The moved profile is binary and its projection has height $`1/2`$ in those fine cells. At zero shift the normalized increase is therefore $`(1-1/L)/q`$. This gives sharpness for an individual grid shift. The optimal uniform error constant for the minimized peaks is still undetermined.

For each $`q`$ the weights can be restricted to a closed finite polytope by removing null columns and imposing total weight at most $`L`$. The box constraints are linear in the weights. The objective is the maximum of finitely many rational quadratic polynomials at the grid shifts, so the finite minimum exists. On taking dyadic $`q`$, the upper bounds decrease to $`p_*`$. A normalized improvement of size $`\delta>0`$ survives on every grid with $`q>1/\delta`$. Rounding the finitely many resulting weights down to nearby nonnegative rationals preserves the box because all transfers have the same sign at each point. The profiles remain balanced, and strictness persists by continuity.

The measure infimum is itself attained. After removing null directions, take a weakly convergent subsequence of a minimizing sequence of measures of mass at most $`L`$ on $`[0,L]`$. For each fixed grid the rounded weights converge because the weights in the two-neighbor interpolation are continuous functions of distance. The uniform bound on the $`L^1`$ distance from each profile to its rounded profile then makes the original sequence along this subsequence Cauchy in $`L^1`$. For each fixed grid, the limiting cell means agree with those of the profile of the weak limit measure by continuity of the rounded weights. Dyadic cell means determine an integrable function, so the two limits agree. Feasibility passes to this limit. The overlaps of two feasible profiles differ uniformly by at most twice their $`L^1`$ distance, so its peak is the infimum.

## Where a coarse grid loses strictness

On the [40-cell partition](exchange-distances.md#a-sharp-distinction-between-small-and-finite-moves), the profile with increment $`(2V_1+V_{11/3}+3V_{94/3})/36`$ has normalized peak $`1555/3888\lt2/5`$. Rounding just these weights onto integer distances gives increment
```math
(6V_1+V_3+2V_4+6V_{31}+3V_{32})/108 .
```
Its normalized peak is $`46661/116640>2/5`$, uniquely at shift 14. Other integer exchanges can improve this partition. This calculation shows why the approximation theorem uses increasingly fine grids and a quantitative error term. [Exact projection and signed-overlap replay](check_exchange_grid.py)

## Comparison with known bounds on finite attainment

Independently of exchanges, the existing bounds put the limiting constant strictly between $`51/134`$ and $`8/21`$. If the ratio of a finite word were equal to it, the integers $`134m-51n`$ and $`8n-21m`$ would both be positive. The identity
```math
n=21(134m-51n)+134(8n-21m)
```
then gives $`n\ge155`$. Thus the established numerical bounds alone already exclude every partition on fewer than 310 cells, with any number of tied shifts. The finite examples above give information about the exchange method. [Samar’s lower certificate](https://github.com/jsamar/erdos36-lower-bound-lean4/tree/6cd32947f50778308988f564845b4fe4eabb715a) · [Haugland’s upper construction](https://arxiv.org/abs/1609.08000)

## Exact checks

```sh
python3 -I -O -B check_exchange_grid.py
```

The verifier also checks the sharp aligned-shift example, the edge accounting, the profile projection and the aligned-shift error identity on small boards, including distances adjacent to null integer exchanges. All calculations use integer or rational arithmetic.
