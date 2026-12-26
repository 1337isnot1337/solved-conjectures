# Shrinking strips and the rate of descent in Erdős #36

**Partial theorem. Independent review is pending.** On every finite balanced partition, at any real distance cap, we characterize the best limiting drop in peak per unit of total color change. At prescribed integral change $`X`$ the rate differs from its limiting value by $`O(\sqrt X)`$. Finite tests with $`p^2`$ strip widths approximate the limit to within $`(10L+8)/p`$ on $`L`$ cells. The formula includes several distances at which the exchange vanishes, even if a whole interval of distances does nothing.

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

### Clipping wide strips

We may normalize to $`N=1`$ by multiplying all widths and $`d`$ by the same factor. This scales $`H`$ by that factor too, after rescaling $`u`$ in (2). On these normalized data $`d`$ has bounded supremum norm and $`B_d`$ has bounded Lipschitz constant, uniformly for the fixed board and cap. This follows from the finite grid of non-null columns and additivity of size.

For real $`p\ge1`$ define $`H^{[p]}`$ by restricting the first list to $`|u|\le p`$ and retaining the full second list. Replace every width $`y>p`$ by $`p`$, without changing its weight. Transfer the excess to the fixed distances as follows. For each pair $`(j,e)`$ project
```math
\frac1t\int_{y>p} V_{j+e t(y-p)}\,d\mu_{j,e}(y)
```
to the fixed grid and add the result to $`d`$, using any sufficiently small $`t>0`$. Denote the new maximum by $`H'`$. The new data have the same size one, satisfy the height bounds and obey
```math
H'\le H^{[p]}+8/p\le H+8/p .
\tag{4}
```

Indeed, every removed part of a strip has depths between $`t p`$ and $`t y`$ from its cell edge. For $`|u|\le p`$ at lag $`k+t u`$ the linear kernel on this removed part samples exactly the same pair of colors as at lag $`k`$, up to endpoints. It is constant on that cell at lag $`k`$. Thus the removed part contributes precisely the same linear term as the equal-width replacement at lag $`k`$. At each fixed interior grid point all the strips sample constant colors on each side of every cell, so the replacement preserves those linear terms too. Projection preserves all the indicated values and the size. Clipping only reduces absolute heights in the strip data.

The removed weight comes from widths above $`p`$, of total weight at most $`1/p`$ by the size constraint. Hence the change in strip height is at most $`1/p`$ and the rescaled quadratic changes by at most $`2/p`$, expanding the difference of the two products. For either set of strips and any $`|u|\ge p`$ we also have $`|q_k(u)|\le4/p`$. In the rescaled coordinates the two factors at lag $`k+t u`$ are at depths from their respective cuts with sum at least $`|u|`$. Only cuts separated by $`k`$ can pair for sufficiently small $`t`$. At least one depth is at least $`p/2`$, where absolute height is at most $`2/p`$ by the same weight estimate. Bound that factor by its height and integrate the other, summing the two choices. For the clipped strips the linear term is constant separately on each tail starting at $`\pm p`$ since every width is at most $`p`$. The deficit cannot decrease outwards. Comparison with the original value at $`p`$ or $`-p`$ now costs at most $`8/p`$ in the quadratic. This proves (4).

### Exchanges at a prescribed size

In fact, writing $`S`$ for the right side of (3), we have
```math
\sup_{\|v\|_1=X}\frac{m-P(v)}{X}= S+O(\sqrt X)
\qquad (X\downarrow0)
```
over feasible ordinary exchanges. The constants may depend on the word and cap. This also proves (3). Use $`p=X^{-1/2}`$ in both directions.

**Construction.** Start with any normalized data and apply (4), so that all widths are now at most $`p`$. In this paragraph use $`w_t,d,H`$ for these clipped data. Set
```math
t=\frac{X}{1-X\|d\|_\infty},\qquad
v=\frac{w_t+t d}{1+t\|d\|_\infty}.
```
The move has size exactly $`X`$ by the inward signs and preserves the box. It respects the cap for all sufficiently small $`X`$ since $`tp=O(\sqrt X)`$ and there are finitely many available sides. The normalization changes overlaps by $`O(X^2)`$ uniformly, since the profile changes by that much in integral norm and heights stay bounded. Quadratic terms involving $`t d`$ are also $`O(X^2)`$.

On $`|x-k|\le 2tp`$ the excess over $`m`$ divided by $`X`$ equals the first expression in (2) up to $`O(\sqrt X)`$. Use the Lipschitz bound for $`B_d`$, $`t/X=1+O(X)`$ and $`p_k(u)=O(p)`$. In the remaining middle of each maximizing interval the strip contribution is constant and its quadratic vanishes. There $`B_d`$ attains its maximum at a grid point or a truncated endpoint, the latter already covered. On a side leaving a contact with positive deficit the old overlap falls at speed at least one. Beyond the strips up to a fixed small neighborhood boundary, the strip contribution is constant and $`t B_d`$ has Lipschitz constant tending to zero, so the near end gives the upper bound. Away from those neighborhoods and the maximizing intervals there is fixed slack. Thus $`P(v)\le m+X(H+O(\sqrt X))`$ uniformly. Accounting for (4) proves the lower bound on the best rate at size $`X`$.

**Converse.** Given an arbitrary feasible exchange $`v`$ of size $`X`$, take neighborhoods **only of null integers in the allowed interval** $`[0,R]`$, with common radius $`\rho\lt1/8`$. Choose $`\rho`$ also below one quarter of the least positive grid spacing. These neighborhoods are disjoint. Any null integer just beyond the cap has fixed positive separation from the allowed interval and is omitted. Take the part in those neighborhoods as strips $`w_X`$, using width coordinate $`y=|s-j|/X`$. The largest width needed is at most $`\rho/X`$. The height bound follows by the inward signs. The remaining part $`z`$ of the exchange has total weight $`O(X)`$ since all remaining non-null distances are bounded away from the zero set of $`N(s)`$. Project $`z/X`$ to the fixed grid for $`d`$. These data are normalized to size one.

At every lag $`k+Xu`$ with $`|u|\le p`$ the strip identities hold at scale $`X`$ since $`2\rho+Xp\lt1`$. At each fixed interior grid point the strips give their constant interior values. Terms of the quadratic involving $`z`$ are $`O(X^2)`$ since $`\|z\|_\infty=O(X)`$. At the fixed nodes projection is exact for the linear term. At $`k+Xu`$ we have
```math
|B_z(k+Xu)/X-B_d(k)|=O(X|u|)=O(\sqrt X)
```
by translating the two original colors of total variation at most $`L+1`$ each. Thus $`(P(v)-m)/X\ge H^{[p]}-O(\sqrt X)`$. By (4), $`H^{[p]}\ge H'-8/p\ge -S-8/p`$. This proves the upper bound on the rate, even for measures with arbitrarily many scales of concentration.

### Finite approximation with an error bound

For an integer $`p\ge4L`$ restrict widths to $`1/p,2/p,\ldots,p^2/p`$ and impose $`1/2\le N\le1`$. Write $`G_p`$ for the supremum of $`-H/N`$ there. Then
```math
0\le\Gamma_R-G_p\le\frac{10L+8}{p}.
\tag{5}
```
Normalize and clip by (4). Round every remaining width down to a multiple of $`1/p`$, discarding zero. This can only decrease absolute strip heights. The loss in $`N`$ is $`\delta\le2L/p`$, since the sum of the limiting heights in absolute value on all $`2L`$ cell sides is at most $`2L`$. The linear terms change by at most $`\delta`$ and the quadratic terms by at most $`2\delta`$, by the integral norm bound and heights at most one. The old and new maxima can be compared on the common domain of all $`u`$. Thus the ratio changes by at most $`5\delta`$, using the bound $`|H_{\mathrm{new}}|\le2N_{\mathrm{new}}`$ for the change of denominator. This proves (5) and the finite-atom assertion.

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

Run `python3 -I -O -B check_shrinking_strips.py` here. The [checker](check_shrinking_strips.py) reuses the [existing exact exchange and correlation primitives](check_real_exchange_cutoff.py). It also tests clipping and strip scaling on every balanced word through eight cells, using all available sides of all null distances simultaneously. It checks 3,480 instances of grid projection at selected lags. The proof of the rate formula and error bound is written. There is no Lean verification.

[The earlier integral-norm obstruction](local-exchange-mass.md) handles even arbitrarily slow strict improvement under hypotheses on a supporting probability. The new formula treats all partitions and caps, including zero sets with intervals, for descent proportional to integral norm. [The successive tests](successive-moves.md) study small height changes. [Fang](https://hexagonmath.org/pdf/2612.00872v1) studies fixed cell means and [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) studies dilation and repair at jumps. The [published reconstruction](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-36-minimum-overlap) concerns approximation to the unrestricted constant. The 42-cell example tests a method and lies above the known upper bound. The unrestricted exchange question, finite attainment and the value of the constant remain open. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
