# Shrinking strips and the rate of descent in Erdős #36

**Partial theorem. Independent review is pending.** On every finite balanced partition, at any real distance cap, we characterize the best limiting drop in peak per unit of total color change. We give finite approximations with an explicit error bound. The formula includes several distances at which the exchange vanishes, even if a whole interval of distances does nothing.

The distinction between small total change and small height change matters for finding improvements. On the word
```text
111110001000000001100111101011101001001110
```
every cell is an endpoint of a maximizing pair. Through distance three **every nonzero first-order move fails**, and any improving move must change some heights by more than $`1/304`$. Yet for $`0\lt t\le1/8`$ the ordinary move
```math
v_t=\tfrac13 V_t+\tfrac t3 V_3
```
changes total color by $`\|v_t\|_1=24t`$ and lowers the peak from 10 to exactly
```math
10-\frac{t-2t^3}{9}.
```
The thin strips have height of order one, so their quadratic contribution survives in the limiting rate. [Exact example](#the-42-cell-example) · [Verifier](check_shrinking_strips.py)

The question whether *some* exchange at *some* amplitude lowers the peak for every partition remains open. A positive rate suffices. A zero rate leaves room for a smaller order of descent, and even a negative rate allows a finite improvement away from the initial word.

## Setting

Use $`L=2n`$ cells of unit length indexed from zero. Let $`a`$ be the binary red indicator of mass $`n`$, and $`b`$ its on-board complement, both extended by zero. Write
```math
\begin{aligned}
[f,g]_x&=\int f(z)g(z+x)\,dz,\qquad C(x)=[a,b]_x,\qquad m=\max C,
\\ B_v(x)&=[v,b]_x-[a,v]_x,\qquad A_v(x)=[v,v]_x .
\end{aligned}
```
The perturbed overlap is $`C+B_v-A_v`$ and its peak is $`P(v)`$. The original overlap interpolates its integer counts affinely. Let $`K`$ be the integer maximizers. The other maximizing shifts are interiors of the intervals $`[k,k+1]`$ with both endpoints in $`K`$. A lower real peak with balanced heights in the unit box excludes attainment of the limiting ratio by this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For on-board $`z`$, let $`V_s(z)`$ sum $`a(z\pm s)-a(z)`$ over on-board neighbors. Put it equal to zero elsewhere. An ordinary exchange of range at most $`R`$, with $`0\lt R\le L`$, is
```math
v=\int_{[0,R]} V_s\,d\nu(s),\qquad 0\le a+v\le1 ,
```
where $`\nu`$ is a finite nonnegative measure. Exchanges preserve mass and point inward cell by cell. Consequently
```math
X=\|v\|_1=\int N(s)\,d\nu(s),\qquad N(s)=\|V_s\|_1.
```
This size counts both ends of a transfer. Discard null distances where $`N(s)=0`$. We measure distance from the original word. Define
```math
\Gamma_R=\lim_{\xi\downarrow0}\ \sup_{0\lt X\le \xi}\frac{m-P(v)}{X}.
\tag{1}
```
The limit exists by nesting, since small nonzero moves are possible near distance zero and $`|B_v|,|A_v|\le X`$.

## Two kinds of terms in the formula

**Fixed distances.** Put $`r=R-\lfloor R\rfloor`$ and let $`G`$ consist of the real numbers with fractional parts among $`0,r,1-r`$, omitting 1 as a fractional part. Take $`d`$ to be a nonnegative combination of the non-null $`V_s`$ for $`s\in G\cap[0,R]`$. No height bound is required on $`d`$. For an integer cap these are just the original integer distances.

We use the [real-distance projection](real-exchange-cutoff.md#finite-tests-for-an-arbitrary-real-distance-limit). Moving each distance to its two enclosing grid points with linear interpolation weights preserves $`B_d(x)`$ at all $`x\in G`$. It also preserves the integral norm, since the cell means and hence $`N`$ interpolate between successive integers. Indeed each forward or backward term changes cell index on a strip of width equal to the fractional part of the distance. At a fixed lag the linear response can change slope only at an integer or when a strip boundary meets a cut of its kernel, giving precisely the two reflected fractional parts of the lag as possible additional breaks. The converse in the lag variable shows $`B_d`$ is affine between grid points.

**Shrinking strips.** Take all pairs $`(j,e)`$ with $`j`$ a null integer, $`e=\pm1`$, $`N(j+e)>0`$ and $`j+e y\in[0,R]`$ for sufficiently small $`y>0`$. Here $`j+e`$ must be in $`[0,L]`$. Affine interpolation of $`N`$ shows that these are all possible approaches from non-null distances to its zero set.

Give each pair a finite nonnegative measure $`\mu_{j,e}`$ on widths $`0\lt y\le Y`$, allowing zero measures and any finite $`Y>0`$. For small $`t>0`$ put
```math
w_t=\sum_{j,e}\int V_{j+e t y}\,d\mu_{j,e}(y),\qquad
N_w=\|w_t\|_1/t=\sum_{j,e} N(j+e)\int y\,d\mu_{j,e}(y).
```
Require $`\|w_t\|_\infty\le1`$ for all sufficiently small $`t`$. This is just a finite set of inequalities on the total weights. To see it, in cell $`i`$ the column at $`j+e t y`$ is zero except on the first and last strips of width $`t y`$. Its values there are, respectively,
```math
a_{i-e(j+e)}-a_i,\qquad a_{i+e(j+e)}-a_i ,
```
using zero for a missing **difference**. Indeed every on-board neighbor at distance $`j`$ has the same color as $`i`$. On each side of each cell all nonzero contributions agree in sign. The limiting absolute height at that edge is the sum of the corresponding weights and must be at most one. Each pair contributes to at least one edge, so every individual measure has mass at most one.

For each $`k\in K`$ and real $`u`$ define
```math
b_k(u)=B_{w_t}(k+t u)/t,\qquad
q_k(u)=A_{w_t}(k+t u)/t
```
using any sufficiently small $`t`$. These values are independent of that choice. In coordinates measured in units of $`t`$ about each cell boundary, the strips have fixed widths and the lag shifts the boundary by $`u`$. Changing variables cancels the factor $`t`$. This works whenever $`t(2Y+|u|)\lt1`$. For $`|u|\ge2Y`$, $`q_k(u)=0`$ and $`b_k(u)`$ is constant on either tail. For neighboring contacts write $`b_{k,+}=b_k(2Y)=b_{k+1}(-2Y)`$. Indeed everywhere between $`k+2tY`$ and $`k+1-2tY`$ the linear kernel samples the same colors on the strips and the quadratic is zero.

## The rate theorem

For $`k\in K`$ set
```math
p_k(u)=(m-C(k+1))u_++(m-C(k-1))(-u)_+ .
```
For any data above put $`N=\|d\|_1+N_w>0`$, and let $`H`$ be the maximum of the following two lists, ignoring empty lists.
```math
\begin{aligned}
&B_d(k)+b_k(u)-q_k(u)-p_k(u)
&& (k\in K,\ -2Y\le u\le 2Y),
\\ &B_d(x)+b_{k,+}
&& (k,k+1\in K,\ x\in G,\ k\lt x\lt k+1).
\end{aligned}
\tag{2}
```
The first list has the same supremum over all real $`u`$ by the tail formulas. In particular
$`|H|\le 2N`$, using $`u=0`$ for a lower bound.

**Theorem.** For every word and cap as above,
```math
\Gamma_R=\sup_{d,\mu}(-H/N).
\tag{3}
```
Finite atomic measures suffice for the supremum. If the rate is positive, fixed distances and finitely many distances approaching null integers lower the peak for all sufficiently small $`t>0`$. The construction uses only ordinary nonnegative exchanges. For rational caps, [finite tests with explicit error](#finite-approximation-with-an-error-bound) approximate (3) to any desired accuracy.

### Constructing exchanges

Use $`v_t=(w_t+t d)/(1+t\|d\|_\infty)`$. This preserves the box and has size $`t N+O(t^2)`$. The normalization changes the overlap by $`O(t^2)`$ uniformly, since it changes the profile by that much in integral norm and all heights stay bounded. The quadratic terms involving $`t d`$ are also $`O(t^2)`$. On $`|x-k|\le 2tY`$ the rescaled excess over $`m`$ therefore equals the first expression in (2) up to $`O(t)`$, using the Lipschitz bound for $`B_d`$.

In the remaining middle of every maximizing interval the strip contribution is the constant in the second list. There $`B_d`$ reaches its maximum at a grid point or a truncated endpoint, the latter covered by the first list. On a side leaving a contact with positive deficit, beyond the strips the old overlap falls at speed at least one and the linear correction $`t B_d`$ has Lipschitz constant tending to zero. Thus up to a fixed small neighborhood boundary its maximum with the strip term is at the near end. Away from all contact neighborhoods and all maximizing intervals there is fixed slack. These observations give $`P(v_t)=m+t H+O(t^2)`$. This proves one inequality in (3).

### Capturing arbitrary concentrations

Take any sequence of feasible moves with $`X\to0`$. We may assume $`X>0`$. In fixed disjoint neighborhoods of the null integers the non-null distances have coordinates $`s=j+e y`$ as above. Take the neighborhood radii below $`1/8`$. Only the portions with $`N(s)>0`$ matter. There $`N(s)=y N(j+e)\ge y`$. The weight elsewhere is $`O(X)`$ since the remaining non-null portions are bounded away from the zero set.

We can split $`v=w+z`$, where $`w`$ uses those sides through width $`b`$, so that
```math
b\to0,\qquad X/b\to0,\qquad bM=o(X),
\tag{4}
```
with $`M`$ the total weight used by $`z`$. Indeed take the dyadic $`b`$ in $`[X^{2/3},X^{1/3}]`$. For each width $`y`$ the sum of the $`b\lt y`$ is at most $`2y`$. Thus the sum of $`bM`$ over the choices is $`O(X)`$, and the number of choices tends to infinity. Choose one minimizing $`bM`$. In particular $`M=o(1)`$.

Use the measures in $`w`$ with their actual widths as the strip data, so $`Y=b`$. Inward signs give the height bound. Project $`z`$ to the fixed grid to obtain $`d`$, so $`N=X`$. All quadratic terms involving $`z`$ together have absolute value at most $`4MX=o(X)`$ by $`\|z\|_\infty\le2M`$. For $`|u|\le 2b`$ we have
```math
|B_z(k+u)-B_d(k)|\le 4(L+1) M |u|=o(X).
```
This follows by translating the two original colors, each of total variation at most $`L+1`$, and using exact projection at $`k`$.

Consequently the actual excess over $`m`$ at $`k+u`$ equals the first expression in (2) up to $`o(X)`$. Here the strip rescaling identities hold at scale one since $`4b\lt1`$. Every fixed interior grid point of a maximizing interval is eventually outside the boundary neighborhoods. At each of these points the excess is the second expression up to $`o(X)`$. Thus $`P(v)\ge m+H-o(X)`$. This proves the converse even for an arbitrary sequence of measures and arbitrarily many scales.

### Finite approximation with an error bound

For an integer $`p\ge4L`$ restrict widths to the positive multiples of $`1/p`$ through $`2^p`$, and restrict $`1/2\le N\le1`$. Write $`G_p`$ for the supremum of $`-H/N`$ there. Then
```math
0\le\Gamma_R-G_p\le\frac{26L+24}{p}.
\tag{5}
```
The bound is for convergence. The grid can be very large.

First scale any data to $`N=1`$ by multiplying all widths and $`d`$ by the same factor. This scales $`H`$ by that factor too, after rescaling $`u`$ in (2). Choose $`b`$ among $`2^0,2^1,\ldots,2^{p-1}`$ so that the total strip weight $`M`$ on widths above $`b`$ satisfies $`bM\le2/p`$. This follows from the same sum as in (4) and $`N_w\le1`$.

Keep the shorter strips. Transfer the longer ones to $`d`$ by forming their move at some sufficiently small scale $`t`$, projecting it to the fixed grid and dividing the result by $`t`$. This preserves $`N`$ and every linear term at the native knots. At interior grid points choose $`t`$ small enough that all strips give their constant interior values. The second list is then unchanged. In the first list we need only $`|u|\le2b`$ for the new data. There the linear error is at most $`8(L+1)bM`$ by the translation estimate before division by $`t`$ with lag change $`t u`$. The quadratic error is at most $`4M`$ by bounding the removed heights by $`2M`$ and using $`N_w\le1`$. Hence $`H`$ increases by at most $`(16L+24)/p`$.

Round every remaining width down to a multiple of $`1/p`$, discarding zero. This can only decrease absolute strip heights. The loss in $`N`$ is $`\delta\le2L/p`$, since the sum of the limiting heights in absolute value on all $`2L`$ cell sides is at most $`2L`$. The linear terms change by at most $`\delta`$ and the quadratic terms by at most $`2\delta`$, by the integral norm bound and heights at most one. The old and new maxima can be compared on the common domain of all $`u`$. Thus the ratio changes by at most $`5\delta`$, using the bound $`|H_{\mathrm{new}}|\le2N_{\mathrm{new}}`$ for the change of denominator. This proves (5) and the finite-atom assertion.

Only finitely many offsets are needed on this grid. The linear terms and strip correlations interpolate affinely between multiples of $`1/p`$ since all strip boundaries in the rescaled coordinates lie on that mesh. For rational $`R`$ the resulting test of a proposed rational rate uses polynomial inequalities of degree at most two with rational coefficients in finitely many weights. For example, a rate at least $`c`$ requires every entry in (2) to be at most $`-c N`$. The feasible weights are bounded by the height and size constraints and form a closed set after removing null columns. Thus the maximum exists and real closed field decision and bisection suffice in principle.

## What changes at isolated maxima?

Suppose zero is the **only** null distance in range. Then a positive rate requires a fixed-distance direction $`d`$ with strictly negative slopes on every maximizing interval, including its endpoints. In particular, **if there are no isolated maxima, a positive rate is equivalent to strict first-order descent**. This conclusion requires no separation or rank hypothesis.

Indeed choose data with $`H\lt0`$. A short strip pair gives opposite heights at the two sides of each interior jump. In the interior of a maximizing interval these cancel in the linear term, so $`b_{k,+}=0`$. Near an integer lag put
```math
g_k=B_{V_1}(k),\qquad
T_k=\sum_i r_i r_{i+k},\qquad r_i=a_i-a_{i-1}\quad (1\le i\lt L),
```
taking $`r_i=0`$ elsewhere. The [strip identities](local-exchange-mass.md#cancellation-at-cell-boundaries) give
```math
b_k(u)=g_k\int(y-|u|)_+\,d\mu_{0,1}(y).
```
At $`u=\pm2Y`$ both strip terms vanish. Choose the sign pointing into a maximizing interval. Then $`p_k(u)=0`$, so $`B_d(k)\lt0`$. The interior nodes and interpolation give the claim. Conversely, strict descent at every real maximizer suffices by taking no strips and using fixed-grid projection.

With isolated contacts present, consider just a unit width with weight $`1/3`$ at zero in the strip data. Write
```math
d_\pm=m-C(k\pm1),\qquad d_0=\min(d_+,d_-) .
```
For this choice the worst contribution from the strips and the original deficit at $`k`$ is
```math
\max_u \big(b_k(u)-q_k(u)-p_k(u)\big)
=\tfrac19\max\{3 g_k-2 T_k,\ T_k-9d_0,\ -18d_0\}.
\tag{6}
```
The odd shape with heights $`\pm1`$ on the two neighboring unit strips has autocorrelation $`2,-1,0`$ at offsets $`0,1,2`$, interpolated affinely. Thus $`q_k`$ at those offsets is this list times $`T_k/9`$. The linear values are $`g_k/3,0,0`$. Taking the better sign for the deficit gives (6).

## The 42-cell example

For the displayed word the exact checker gives
```math
m=10,\qquad K=(-13,-12,2,3,5,7,8,9,10,11,12).
```
Both colors have size 21. Every cell is covered by a maximizing pair, so the sum of the two fractions in the [endpoint test](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts) is $`20/21`$. For the columns of distances $`1,2,3`$ the slopes at 5 and 9 and the column sizes are
```math
\begin{pmatrix}
-3&1&2
\\ 2&2&-1
\\ 34&38&38
\end{pmatrix}.
```
Three times the first row plus five times the second gives $`(1,13,1)`$. Including the zero column and interpolating shows that every ordinary exchange through three satisfies
```math
3B_v(5)+5B_v(9)\ge X/38 .
```
This precludes any nonzero move with all slopes nonpositive. Since $`|A_v|\le X\|v\|_\infty`$, strict improvement forces $`\|v\|_\infty>1/304`$. The first cell never changes at this cap, so even the complement cannot be approached.

For the move in the introduction choose $`d=V_3/3`$ and the strips in (6). In contact order the worst contributions at each knot in (2), multiplied by nine, are
```math
(-9,-18,-6,-60,-1,-6,-3,-1,-3,-17,-18).
```
There are no interior grid nodes. The strip height is $`1/3`$, so the move needs no normalization for small $`t`$. Its size is $`(34+38)t/3=24t`$. Thus $`\Gamma_3\ge1/216`$. The isolated contact at 5 and the interior contact at 9 both have leading drop $`t/9`$.

For the exact peak on $`0\le t\le1/8`$ the formula for $`v_t`$ preserves the box by the inward signs and the bound $`1/3+2t/3`$. The profile jumps only at integers and at integers plus or minus $`t`$. Its overlap interpolates between differences of those cuts. It suffices to test the 425 families $`k+e t`$ for $`-42\le k\le42`$ and $`e\in\{-2,-1,0,1,2\}`$. At these lags each integral is a cubic or lower polynomial in $`t`$. Indeed all cuts of the two factors are integers plus multiples of $`t`$ with coefficients of magnitude at most three. Their order is fixed for $`0\lt t\le1/8`$, the widths are affine and the heights affine. Continuity includes zero.

The verifier evaluates the proposed peak minus each overlap at $`t=0,1/24,2/24,3/24`$ and checks nonnegative cubic Bernstein coefficients on this interval. Concretely, writing these samples as $`a_0,\ldots,a_3`$, the coefficients in the degree-three Bernstein basis at $`8t`$ are $`a_0`$, $`(-5a_0+18a_1-9a_2+2a_3)/6`$, its reversed-sample counterpart and $`a_3`$. The basis functions are nonnegative. All four samples vanish at lag $`9-t`$, giving equality there.

## Checks and scope

Run `python3 -I -O -B check_shrinking_strips.py` here. The [checker](check_shrinking_strips.py) reuses the [existing exact exchange and correlation primitives](check_real_exchange_cutoff.py). It also tests strip scaling on every balanced word through eight cells, using all available sides of all null distances simultaneously. It checks 3,480 instances of grid projection at selected lags. The proof of the rate formula and error bound is written. There is no Lean verification.

[The earlier integral-norm obstruction](local-exchange-mass.md) handles even arbitrarily slow strict improvement under hypotheses on a supporting probability. The new formula treats all partitions and caps, including zero sets with intervals, for descent proportional to integral norm. [The successive tests](successive-moves.md) study small height changes. [Fang](https://hexagonmath.org/pdf/2612.00872v1) studies fixed cell means and [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) studies dilation and repair at jumps. The [published reconstruction](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-36-minimum-overlap) concerns approximation to the unrestricted constant. The 42-cell example tests a method and lies above the known upper bound. The unrestricted exchange question, finite attainment and the value of the constant remain open. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
