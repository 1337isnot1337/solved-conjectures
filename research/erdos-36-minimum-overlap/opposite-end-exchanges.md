# Opposite end colors and short exchange distances

Orient a balanced word on $`L=2n`$ unit cells with a red left end and a blue right end. Write $`h`$ for the shorter of these two monochromatic end runs. With both colors zero outside the board, their overlap is $`C_a(t)=\int a(x)b(x+t)\,dx`$. Put $`m=\max C_a`$ and assume both signs attain $`m`$, as required for finite attainment by [signed padding](extremal-profiles.md#equal-maxima-on-the-two-sides). Define the maximizing magnitudes
```math
P=\{t\in[0,L]:C_a(t)=m\},\qquad N=\{t\in[0,L]:C_a(-t)=m\}.
```
Let $`W`$ be the width of the longest interval in $`N`$. Four consecutive maximizing integer shifts have width three. An isolated maximum has width zero. A range-$`r`$ exchange uses a nonnegative mixture of the distance directions $`V_s`$ on the original word with $`0\lt s\le r`$, preserving the defining box and mass constraints. A strictly better balanced profile excludes attainment of the limiting ratio by that word, by the continuous characterization of Erdős’s problem. [Erdős, `18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/abs/2201.05704)

**Sharp range theorem.** For every $`0\lt r\le h`$, a range-$`r`$ exchange strictly lowers the negative one-sided peak exactly when $`r>W/4`$. A direction with strictly negative first variation at every negative contact exists exactly when $`r>W/2`$. If $`P\subseteq N`$, the same equivalences hold for the **full peak**. In particular, $`P\subseteq N`$ and $`W\lt4h`$ exclude finite attainment. The number and separation of plateaus are unrestricted.

For independently placed plateaus, a second theorem reduces strict first-order descent with arbitrary real distances through $`h`$ to a finite test at the positive contacts and the negative run length. For a longest run of four, the negative partners of the two middle shifts of each positive four-member run already suffice for strict descent. A 36-cell example shows that the two end ranges of the distance interval can both be insufficient at every amplitude. Enlarging either range by any positive amount permits a strict improvement. The results await independent mathematical review.

## Two convolution identities

Here $`V_s(x)=\sum_{e=\pm s}\mathbf1_I(x+e)(a(x+e)-a(x))`$ on $`I=[0,L]`$. Extend the red indicator to a function $`A`$ on the line, constantly one to the left and zero to the right. A finite weight measure $`\nu`$ on $`(0,h]`$ defines the even measure of total mass one
```math
K=\delta_0+\int(\delta_s+\delta_{-s}-2\delta_0)\,d\nu(s).
```
On the board $`K*A`$ is exactly the moved red profile $`g=a+\int V_s\,d\nu`$. When a neighbor lies outside, the original cell has the same color as the constant continuation. Outside the board the convolution retains the original continuation. The paired transfers preserve mass. The identities below also permit a negative central coefficient of $`K`$ when the exchange is feasible.

Define $`F(t)=\int_{\mathbb R}A(x)(1-A(x-t))\,dx`$, $`D(t)=\int_0^t(A(x)-A(L-x))\,dx`$ and $`G=F+D`$. These are Lipschitz functions. On $`[0,L]`$,
```math
F(t)=C_a(-t),\qquad D(t)=C_a(t)-C_a(-t),\qquad G(t)=C_a(t).
```
At a negative shift every contributing pair in the extended integral is on the board. The difference of the two board overlaps is the red mass on the first $`t`$ units minus that on the last $`t`$ units. For $`x\ge0`$, $`F(-x)-F(x)=x`$ follows by integrating $`A(u)-A(u+x)`$ on the line. For $`t\le0`$ one has $`D(t)=t`$, and for $`t\ge L`$ one has $`D(t)=L-t`$. In particular $`G\le m`$ on the line. Also $`D(t)=t`$ for $`0\le t\le h`$, so $`F(-t)=C_a(t)`$ there and $`F\le m`$ on $`[-h,\infty)`$. Every point of $`N`$ exceeds $`h`$ since the positive overlap is larger by $`t`$ on the initial strip and $`C_a(0)=0`$.

For the zero-extended board colors of the moved profile the identities are
```math
\begin{aligned}
C_g(-t)&=(K*K*F)(t),
\\ C_g(t)&=(K*K*F)(t)+(K*D)(t)
=(K*G)(t)+((K*K-K)*F)(t),\qquad 0\le t\le L .
\end{aligned}
```
Convolving both extended colors convolves their overlap with $`K*K`$ by evenness. Its negative shift again sees exactly the on-board overlap. The derivative of the prefix-minus-suffix mass of $`g`$ equals $`K*D'`$ almost everywhere by evenness. The mass difference is zero at zero and $`(K*D)(0)=0`$ because $`D(t)=t`$ throughout the symmetric support. Integration proves the second identity.

## Proof of the sharp ranges

At the midpoint of a negative plateau of width $`W`$, all shifts in the convolution with $`K*K`$ stay on the plateau if $`2r\le W/2`$. Total mass one then leaves the overlap exactly $`m`$. For the first variation write $`K=\delta_0+\epsilon H_0`$, where $`H_0`$ has total mass zero and support in $`[-r,r]`$. The negative first variation $`2H_0*F`$ vanishes at that midpoint if $`r\le W/2`$. Both obstructions allow any number of distances.

For sufficiency let $`H`$ be the uniform probability measure on $`[-r,r]`$, and take $`K=(1-\epsilon)\delta_0+\epsilon H`$ with $`0\lt\epsilon\le1/2`$. This is a feasible exchange of weight $`\epsilon\,ds/(2r)`$ at distance $`s\in(0,r]`$. At any $`t\in N`$, $`F(t)=m`$ and $`F\le m`$ throughout $`[t-2r,t+2r]`$. If $`4r>W`$, $`F`$ is strictly below $`m`$ on a nonempty open subset of that interval. An interval crossing zero already contains $`F(0)=0`$. The component $`\epsilon^2H*H`$ of $`K*K`$ has strictly positive density on $`(-2r,2r)`$, hence $`C_g(-t)\lt m`$. If $`2r>W`$ then $`H`$ itself sees a deficit, giving strictly negative first variation there.

At a positive contact $`t\in P\subseteq N`$, $`G(t)=F(t)=m`$ and $`K*G\le m`$. The zero-mass measure
```math
K*K-K=(-\epsilon+\epsilon^2)\delta_0
       +(\epsilon-2\epsilon^2)H+\epsilon^2H*H
```
is nonnegative away from zero. Subtracting $`F(t)`$ inside its convolution gives a strictly negative contribution when $`4r>W`$. For $`2r>W`$ the positive first variation $`(H-\delta_0)*(G+F)`$ is strictly negative by the deficit in $`F`$.

To pass from the original contacts to every shift, on each closed half of the shift interval the finite piecewise affine overlap obeys $`m-C_a(t)\ge c\,\mathrm{dist}(t,T)`$ for some $`c>0`$ and its contact set $`T`$ there. This follows from the slope on each segment leaving a contact and compactness away from those segments. The Lipschitz constant of $`C_g-C_a`$ on each half is $`O(\epsilon)`$ by the two convolution identities and the Lipschitz bounds of $`F,G`$. Comparing any point to its nearest original contact proves strict descent for small enough $`\epsilon`$, including contacts where the loss first occurs at order $`\epsilon^2`$. Finite mixtures suffice. Approximate $`H`$ by symmetric finite sums within the prescribed interval. Translation continuity on the finite board gives convergence of the profiles in $`L^1`$ and uniform convergence of the overlaps and first variations. For rational witnesses choose a slightly smaller radius still above the threshold. [Rational-grid approximation](exchange-grid.md)

The positive-side argument also applies without $`P\subseteq N`$ if every $`t\in P`$ maximizes $`F`$ on $`[t-2r,t+2r]`$ and either $`G`$ drops below $`m`$ somewhere in $`(t-r,t+r)`$ or $`F`$ drops below $`F(t)`$ somewhere in $`(t-2r,t+2r)`$. The negative-side condition remains $`4r>W`$.

## First-order test for independently placed plateaus

Write $`c_k=C_a(k)`$ and $`U_k=c_k+c_{-k}`$ for all integers $`k`$. Counts outside their support are zero. Let $`\Delta_s^2u(k)=u(k-s)+u(k+s)-2u(k)`$ and write $`\ell_-`$ for the number of knots in the longest negative maximizing run. A strictly improving first-order mixture of any real distances at most $`h`$ exists exactly when $`\ell_-\le2h`$ and there are nonnegative weights $`w_1,\ldots,w_h`$ satisfying
```math
\sum_{s=1}^h w_s\,\Delta_s^2U_k\lt0
\qquad\text{for every positive integer }k\text{ with }c_k=m .
```
At a positive contact $`k`$ the slope under $`V_s`$ is $`\Delta_s^2(2F+D)(k)=\Delta_s^2U_k`$. The even sequence $`U`$ agrees with $`2F+D`$ down to $`-h`$ by the end-strip identities. Every active magnitude is at most $`L-h`$ because $`c_{L-h}=h`$ and larger magnitudes have fewer than $`h`$ pairs. At a negative contact $`-k`$ we have $`k>h`$, and the slope is $`2(c_{-k-s}+c_{-k+s}-2m)\le0`$. Every such knot has some strictly decreasing distance $`s\le h`$ precisely when $`\ell_-\le2h`$. A longer run has a central knot with zero slope at every such distance.

Real distances project to neighboring integers with the same first variations at integer knots, by taking cell means. Thus strict descent implies the conditions. Conversely, perturb the weights in a strict solution to make them all positive. Every negative contact knot now strictly decreases, and the positive inequalities persist. The direction is constant on native cells and its slope interpolates linearly between knots, so strictness holds throughout each plateau. [Projection proof](exchange-distances.md#all-real-distances-in-the-first-order-test)

The word `1100000011111111100100010100` has $`n=14`$, $`m=7`$, $`h=2`$ and the same four maximizing magnitudes 5 through 8 on both signs. Every cell participates in a maximizing pair. Its sharp finite-amplitude and first-order thresholds are $`3/4`$ and $`3/2`$. For example $`a+V_{7/8}/3`$ has normalized peak $`125/252\lt1/2`$ at shifts $`\pm54/8`$.

## The two middle shifts of a four-member run

Assume the ends have opposite colors as above and no five consecutive shifts maximize. If the two middle shifts of **every positive four-member run** also maximize at their negatives, the single exchange
```math
a+\tfrac13 V_1+\tfrac1{36}V_{L-1}
```
has peak at most $`m-1/108`$. There is no matching requirement on shorter positive runs or on the outer members of a four-member run.

More precisely, put $`d_j=a_j-a_{L-1-j}`$ for $`0\le j\lt L`$. The same improvement holds unless some positive maximizing run $`u,u+1,u+2,u+3`$ has at least one of the following patterns:
```math
\begin{aligned}
c_{u-1}=m-1,\quad d_{u-1}=1,\quad d_{u+2}=-1,
\\ \text{or}\qquad c_{u+4}=m-1,\quad d_u=1,\quad d_{u+3}=-1 .
\end{aligned}
```
Write $`g=a+V_1/3`$. By the [five-count identity](four-consecutive-shifts.md#proof-of-the-three-shift-exclusion), at interior positive knots $`2\le k\le L-2`$ the numerator $`9C_g(k)`$ is the weighted sum of the counts at $`k-2,\ldots,k+2`$ with weights $`(1,2,3,2,1)`$ plus $`d_{k-2}-d_{k+1}`$. This correction is at most two. At $`k=1`$ the same upper bound on the boundary correction holds and the zero count already costs two in the weighted sum. No five consecutive counts equal $`m`$. To exceed $`9m`$ the weighted sum must lose exactly one, and both units of boundary correction are needed. A one-unit loss occurs only when one outer count is $`m-1`$ and the other four equal $`m`$. These are exactly the two displayed patterns, with excess $`1/9`$ at $`u+1`$ and $`u+2`$ respectively.

For $`j`$ in that run, $`D(j)=c_j-c_{-j}\ge0`$ and $`D(j+1)-D(j)=d_j`$. In the first pattern $`D(u+2)=D(u+3)+1\ge1`$, and in the second $`D(u+1)=D(u)+1\ge1`$. Thus one of the middle shifts must lack its negative partner.

In the absence of both patterns, every interior positive knot of $`g`$ has count at most $`m`$. At equality the boundary correction is at least one, since the weighted sum has a deficit. The exact endpoint-swap formula in the five-count proof shows that a transfer of size $`e`$ reduces this count by $`e(1-g_k+g_{L-1-k})\ge e/3`$. Indeed the original positive correction is at most $`b_{k+1}+a_{L-2-k}`$, and the endpoint coefficient is at least one third of this quantity. Other interior positive counts already miss by at least $`1/9`$ and cannot increase. Every interior negative count of $`g`$ misses by at least $`1/9`$ because its boundary correction vanishes. The endpoint move increases it by at most $`2e`$. At zero the previous estimate gives at most $`8m/9+2e-2e^2`$, and at the two extreme knots the product is at most $`(1-e)^2`$. Taking $`e=1/36`$ proves the claimed bound at all knots, and hence at all real shifts.

For example, `1100000011111111010010011000` has positive maximizing shifts 2, 4, 5, 6, 7 and negative maximizing magnitudes 5, 6, 7, 8. Every cell participates in a maximizing pair. The partner at −4 is missing, but the two middle shifts of the positive four-member run have their partners. The displayed move lowers the normalized peak from $`1/2`$ to $`373/756`$, uniquely at −6.

## A separated pair that requires an intermediate distance

On the 36-cell word `110100000001100011111101011111000100` the peak count is nine, at shifts 3 through 6 and −14 through −11. Every cell is an endpoint of a maximizing pair. Consider all nonnegative measures supported in $`[0,1]\cup[35,36]`$. At within-cell coordinate $`0\lt x\lt1`$ let $`p(x)=\int_{(0,1]}\mathbf1_{x\lt s}\,d\nu(s)`$ and $`e(x)=\int_{[35,36)}\mathbf1_{x\lt36-s}\,d\nu(s)`$. Both decrease weakly with $`x`$. Write $`p^*(x)=p(1-x)`$ and likewise for $`e`$. The vector added to the original cells at this coordinate is
```math
p(x)l+p^*(x)r+e(x)z+e^*(x)y .
```
Here $`l_i=a_{i-1}-a_i`$ and $`r_i=a_{i+1}-a_i`$ with constant continuation, and $`z=-\delta_0,\ y=\delta_{35}`$ on the native cells. The last two terms transfer color from the leftmost cell to the rightmost cell.

The two new counts have the exact sum
```math
C_g(5)+C_g(-12)=18+\tfrac12\int_0^1(p-p^*)(e-e^*)\,dx\ \ge18 .
```
For verification, sum the linear changes at $`k=5,-12`$ on the four basis vectors in order. Their row is $`(1,-1,0,0)`$. The matrix with entries $`-\sum_{k\in\{5,-12\}}\sum_i v_i w_{i+k}`$ is
```math
\begin{pmatrix}
0&-1&0&-1
\\ 1&0&-1&0
\\ 0&0&0&0
\\ 1&1&0&0
\end{pmatrix}.
```
Integrating the expansion cancels the linear row and yields the displayed product by reflection. The factors have the same sign on each half of the cell. At least one of these two lags therefore retains an overlap of nine or more, including at finite amplitude.

The distance restriction is sharp at both ends. The native profile $`g_*=a+V_1/3+V_{35}/12`$ has peak nine only at $`5,-12`$. In that order its first variations along the original directions $`V_1,V_2,V_{35},V_{34}`$ are respectively $`(7,-7)/12`$, $`(-32,-34)/12`$, $`(-16,16)/12`$ and $`(-36,24)/12`$. At these integer knots the slopes interpolate in the distance by the cell-mean argument, now with the native heights of $`g_*`$ in the linear kernel. For every $`0\lt d\le1`$ the slopes along $`V_{1+d}-V_1`$ are $`d(-13/4,-9/4)`$. Along $`V_{35-d}-(1+d)V_{35}`$ they are $`d(-1/3,-2/3)`$. Add a sufficiently small positive multiple of either direction to $`g_*`$. The original exchange weights stay nonnegative and their total stays at most $`5/12`$, which suffices for the box. Continuity of the slope and compactness away from the two contacts give strict descent over all real shifts. A simpler finite witness is $`a+V_2/3`$ with normalized peak $`38/81`$ at shifts 3 and 5. Duplicating every original cell by the same factor scales all distances and plateau widths by that factor and preserves all normalized peaks in these constructions.

## Scope and verification

The [subsequent window tests](clustered-shifts.md) require six maximizing shifts in eight consecutive places of a single sign and, when four is the longest run, five in six places on each sign. These conditions also apply to plateaus with different positive and negative magnitudes.

Haugland and White establish the continuous setting. The [previous four-shift theorem](four-consecutive-shifts.md) left opposite solid ends with runs of four maximizing shifts on both signs. The middle-shift theorem excludes matched middles independently of all shorter runs. The range theorem gives sharp distances for reflected positive contacts and an exact short-range first-order test when the plateaus have independently placed centers. The [previous range thresholds](exchange-range.md) concern centered words with equal end colors and a different 40-cell example. The example ratios here were already excluded as values of the limit by Haugland’s upper bound. The December 9 bounded check of the papers above, the [formal problem](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/), the [bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), the two permanent repo catalogues and the issue and review history found no matching range theorem. General finite attainment and the exact value of the constant remain open.

The standard-library [exact checker](check_opposite_end_exchanges.py) compares the convolution identities with direct full correlations on 352 profiles, checks the signed slope formulas on 1,275 boards, certifies the middle-shift bound or its stated boundary pattern on all 17,386 qualifying red-left words through 18 cells, and reproduces the example peaks, coefficient matrix and range extensions. These are author checks for the written arguments. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)

```sh
python3 -I -O -B check_opposite_end_exchanges.py
```
