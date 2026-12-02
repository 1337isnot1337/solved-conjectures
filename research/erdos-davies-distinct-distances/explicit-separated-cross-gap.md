# An explicit separated cross-distance gap

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This gives finite constants for the [separated cross-palette gap](separated-cross-palette-gap.md). The numerical choices are conservative and are not claimed to be optimal.

Let $`A,B`$ have $`m\ge100`$ points each, with distinct distances at each cross row and column. Let $`r,s`$ be their diameters and $`L`$ their centroid separation. If
```math
 (r+s)/L\le 10^{-4},
```
then they determine **more than $`1.0001m`$** exact cross distances.

Suppose otherwise and write $`\epsilon=|\Delta(A,B)|/m-1\le10^{-4}`$, $`\lambda=(r+s)/L\le10^{-4}`$. In coordinates parallel and perpendicular to the centroid direction $`e`$, the [pinned mean bounds](near-saturated-cross-blocks.md#1-the-range-shrinks-to-the-product-of-the-diameters) give
```math
 D\le8rs,\quad
 |\text{longitudinal coordinate in }A| \le \lambda r/2,\quad
 |\text{longitudinal coordinate in }B| \le \lambda s/2
```
about the respective centroids, where $`D`$ is the squared palette range. For the latter bounds use $`8\epsilon\le1`$ in the earlier formula.

## 1. Asymmetric trimming forces nonnegligible transverse means

Let $`M_A`$ be the mean absolute transverse coordinate of $`A`$, divided by $`r`$, and define $`M_B`$ similarly. Suppose $`M_A\le0.006`$. Markov's inequality keeps at least $`0.9m`$ points in $`A'`$ at normalized transverse coordinate magnitude at most $`0.06`$. They have diameter $`r'\le(0.12+\lambda)r`$.

Take $`B'`$ of minimum diameter $`s'`$ among all subsets of $`B`$ of size $`\lfloor0.75m\rfloor`$; this is at least $`0.74m`$, and $`s'>0`$. The cross palette $`P'`$ between the two subsets contains at least $`0.9m`$ labels by any column. Its squared range $`D'`$ obeys the [unequal-size centered mean inequality](separated-cross-palette-gap.md#2-asymmetric-trimming-makes-the-narrow-range-too-narrow). The coefficient of $`D'`$ on the right is at most
```math
 \frac{1.0001-0.74}{0.74}+\frac{1.0001-0.9}{0.9}<0.47.
```
Consequently $`D'<8r's'`$.

Use the two original diameter pins $`p_-,p_+`$ of $`A`$. Their direction $`f_0`$ satisfies $`|f_0\cdot e|\le\lambda`$. In coordinates $`(x,y)`$ of $`B`$ about their midpoint along $`f_0`$ and its positive perpendicular, we have $`|x|\le2\lambda L`$ and $`y\ge0.99L`$. At each pin, at most $`0.1001m`$ edges have squared labels outside $`P'`$. Thus at least $`0.7998m`$ points have their two labels both in the squared interval of width $`D'`$. For any two of these points, subtraction and averaging of their squared radii give
```math
 |\Delta x|\le D'/r,\qquad
 |\Delta y|\le (D'+4\lambda L\,|\Delta x|)/(1.98L)
              \le 3\lambda D'/r .
```
The qualifying set has diameter at most $`(1+3\lambda)D'/r`$, which is smaller than $`s'`$ because $`8(1+3\lambda)(0.12+\lambda)<0.962`$. It contains more than $`\lfloor0.75m\rfloor`$ points, a contradiction. Exchanging the roles shows that both $`M_A,M_B>0.006`$.

## 2. The pinned deviations force two narrow, balanced lobes

Write $`x_p`$ and $`y_q`$ for the transverse coordinates in units of $`r`$ and $`s`$, respectively. The [centered-deviation inequalities](near-saturated-cross-blocks.md#2-centered-mean-absolute-deviations) give
```math
 M_B\,\big||x_p|-M_A\big|\le H,\qquad
 M_A\,\big||y_q|-M_B\big|\le H,\quad
 H\le16\epsilon+\lambda^2/2\le0.001600005.
```
Each mean is at most $`1/2`$ since each normalized coordinate has mean zero and range at most one. A diameter pair has transverse gap at least $`\sqrt{1-\lambda^2}`$ in those units. If both means are at least $`b>0`$, the inequalities imply each mean is at least $`\tfrac12\sqrt{1-\lambda^2}-H/b`$: each endpoint of its diameter pair has absolute coordinate at most its mean plus $`H/b`$. Use $`b=0.006`$ to obtain both means $`>0.23`$, then $`b=0.23`$ to obtain both means $`>0.493`$. Thus every point has its absolute normalized transverse coordinate within $`0.00325`$ of its own cell's mean. In particular it is greater than $`0.489`$; the two sign lobes of each cell have diameters less than $`0.01`$ times the full cell diameter. Since the signed coordinates average zero, the [population deviation bound](near-saturated-cross-blocks.md#2-centered-mean-absolute-deviations) is $`H/(2M_A M_B)<0.004`$. Each lobe has at least $`0.49m`$ points.

The sum of the two additive pin-only squared-radius terms oscillates by at most $`2\epsilon D\le0.0016rs`$. The exact mixed term $`-2u\cdot v`$ has opposite signs on the same-sign and opposite-sign lobe pairs, with absolute magnitude $`>0.47rs`$ in either case, from $`0.489^2rs`$ in the transverse product and at most $`\lambda^2 rs/4`$ in the longitudinal product. Thus the two squared bands are disjoint. Each includes at least $`0.49m`$ labels; as the entire palette has at most $`1.0001m`$, each includes less than $`0.511m`$. Trim the four lobes to the minimum of their populations $`k\ge0.49m`$. Every trimmed lobe pair has cross slack less than $`0.05k`$, since $`0.511/0.49<1.05`$.

## 3. The internal receiver angle is large enough

Swap the two original cells if needed so that $`r\le s`$, then take an $`A`$-lobe as source and the two $`B`$-lobes as receivers. The trimmed source diameter $`r_*\le0.01r`$; receiver diameters $`s_{*,j}\le0.01s`$. The new centroid separations $`L_j`$ lie in $`[(1-\lambda)L,(1+\lambda)L]`$. The direction determinant satisfies $`\kappa\ge0.9s/L`$: the separation vector of the two receivers has transverse component at least $`0.978s`$, longitudinal component at most $`\lambda s`$ and norm at most $`s`$, while either source-to-receiver vector differs from $`Le`$ by at most $`\lambda L`$. Its cross product with the receiver separation thus has magnitude at least $`(0.978-\lambda)Ls`$, before dividing by $`L_1L_2`$.

In particular $`r_*\le \kappa\min_j L_j/8`$. Apply the [two-receiver inequality (1)](cross-palette-dimer-obstruction.md#1-two-receiver-directions-below-the-three-halves-threshold) with the trimmed lobe populations and slack ratios at most $`0.05`$. Its right side is at most
```math
 \frac8{0.9s/L}\,
       \frac{2(0.05)(0.01s)}{(0.9)(0.99L)}
 < 0.01,
```
whereas its left side is one. This contradiction proves the explicit bound. The finite argument only needs distinctness in cross rows and columns, and does not require any minimum internal spacing.

The obstacle to the conjecture itself is unchanged: the global near-floor palette does not give a pair of separated cells whose full cross palette lies below this threshold.
