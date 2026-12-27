# Moving exchange distances near the complement in Erdős #36

**Partial theorem, independent review pending.** For ordinary distance exchanges, a drop proportional to the total change near the complementary word can always be achieved by **holding all weights fixed and moving finitely many distances affinely**. In fact this recovers the optimal limiting rate. There is no rank, endpoint or plateau hypothesis.

A useful equivalent test asks for one improving exchange whose profile agrees with the complementary word on the middle half of every cell of some uniform subdivision. We prove the test in both directions. A finite approximation for the best rate works even when the total change is arbitrarily small. The number of cells needed in the proof can be large.

On a [34-cell example](#a-path-that-height-scaling-cannot-replace) passing the endpoint test, with changes restricted to eight specified cells, every sequence of improvements tending to zero in height has limiting rate zero. A single pattern with constant weights and moving distances gives a positive rate. The cell restriction is for this separation only. [Exact checker](check_affine_exchanges.py)

A positive rate suffices for improvement. The theorem leaves open whether every finite word admits an improving exchange of some size.

## Problem and conventions

Let $`a`$ be a balanced binary red indicator on $`L=2n`$ unit cells. Its on-board complement is $`b`$, and $`\sigma=b-a`$. All profiles are extended by zero. Write
```math
[g,h]_x=\int g(z)h(z+x)\,dz,\qquad
C_f(x)=[f,\mathbf1_{\mathrm{board}}-f]_x,\qquad P(f)=\max_x C_f(x).
```
Put $`m=P(a)=P(b)`$ since complementation reflects the lags. Both original overlaps interpolate linearly between integer knots. A balanced profile in the unit box with peak below $`m`$ excludes attainment of the limiting ratio by this partition. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

An ordinary exchange is a profile
```math
f=a+\int_{[0,L]}V_s\,d\nu(s),\qquad 0\le f\le1 ,
```
where $`V_s(z)`$ sums $`a(z\pm s)-a(z)`$ over on-board neighbors of the on-board point $`z`$ and vanishes off board. The finite measure $`\nu`$ is nonnegative. Each exchange preserves mass. In this note **all distances through the board length are allowed**.

For $`c=a`$ or $`b`$ let $`X_c=\|f-c\|_1`$. In particular $`X_a+X_b=L`$. The signs of $`u=f-c`$ are fixed by $`c`$. We use
```math
C_f=C_c+B^c_u-A_u,\quad
B^c_u(x)=[u,\mathbf1_{\mathrm{board}}-c]_x-[c,u]_x,\quad A_u(x)=[u,u]_x .
\tag{1}
```
Both correction terms have absolute value at most $`X_c`$.

## The rate at the complementary word

In the rest of the theorem use $`X=X_b`$. Define
```math
\gamma=\lim_{\xi\downarrow0}\ \sup_{0\lt X\le\xi}\frac{m-P(f)}X.
```
The limit exists by nesting and (1). By the uniform exchange $`\sum_{j=1}^{L-1}V_j=n\sigma`$, all constant mixtures of the two words are possible.

Let $`\mathcal E_q`$ consist of finite ordinary exchanges with $`X>0`$ and $`f=b`$ almost everywhere on the middle half of every cell of the subdivision into $`q`$ equal parts per original cell. Thus on the refined grid all changes from $`b`$ lie in the two outer quarters. We take $`q`$ to be a positive integer.

**Theorem.** With $`p`$ any positive integer, set
```math
M=L(2(L+1)p+2)+1,\quad Q=32^M,\quad D=M+5LQ.
```
Let $`\gamma_p`$ be the supremum of $`(m-P(f))/X`$ in these classes through $`q\le Q`$, using at most $`D`$ distances. Then
```math
\gamma=\sup_{q\ge1,\ f\in\mathcal E_q}\frac{m-P(f)}X,
\qquad
0\le\gamma-\gamma_p\le\frac8p .
\tag{2}
```
The same theorem holds if specified original cells must stay equal to $`b`$, provided arbitrarily small nonzero moves with that restriction exist. All steps preserve the restriction.

Every profile in the supremum gives a path from $`b`$ of ordinary exchanges with fixed weights and affine distances. At fraction $`0\lt t\le1`$ the new integral distance from $`b`$ is $`tX`$ and the drop in peak is at least $`t(m-P(f))`$. In particular for every sufficiently small **prescribed** size the optimal rate tends to $`\gamma`$. A positive rate is equivalent to a strict improvement in some $`\mathcal E_q`$.

### Shrinking toward the refined cell edges

Work temporarily in refined cell units, multiplying all lengths, overlaps and integral norms by $`q`$. Write $`u=f-b`$. On phases $`r\in[0,1]`$ take the increasing piecewise affine map $`\phi_t`$ through
```math
(0,0),\quad (1/4,t/4),\quad (3/4,1-t/4),\quad (1,1).
```
It commutes with reflection $`r\mapsto1-r`$. Move each distance $`j+r`$ to $`j+\phi_t(r)`$ with its original weight. A forward neighbor changes index at phase $`1-r`$ and a backward neighbor at $`r`$. Thus the new change $`u_t`$ at phase $`\phi_t(x)`$ equals $`u`$ at phase $`x`$ in every cell, away from the cuts. In particular the box constraint persists. Only the outer quarters carry any change, so the size scales by $`t`$.

At any integer $`k`$ and $`|h|\le1/2`$ we have
```math
C_{b+u_t}(k+th)=(1-t)C_b(k)+t C_f(k+h).
\tag{3}
```
The initial term interpolates. For the linear term, the two translated colors can cut each cell only at phases $`|h|`$ and $`1-|h|`$ before shrinking. The integrals through these cuts scale by $`t`$. This holds even for $`|h|>1/4`$ because the middle half is empty of changes. For the quadratic term, only strips at edges separated by $`k`$ can contribute, since both original strips extend at most $`1/4`$ from an edge. Other separations at equality give at most endpoint contact. In coordinates about the edges, scaling by $`t`$ therefore multiplies the product integral by $`t`$.

On $`[k+t/2,k+1-t/2]`$ the quadratic term vanishes and the linear correction is constant. The overlap is affine there. Taking maxima proves the path claim and $`\gamma_p\le\gamma`$. At $`t=0`$ the profile is $`b`$ by continuity in integral norm of each moving column.

## An approximation proportional to the change

Here is the reason boundedly many distances suffice even as $`X`$ goes to zero. For either reference word $`c`$ and every feasible exchange, there is a feasible exchange $`g`$ with at most $`M`$ distances preserving **both** integral distances and satisfying
```math
\sup_x |C_f(x)-C_g(x)|\le 8 X_c/p.
\tag{4}
```
In particular one can use the nearer word. This gives the same additive error $`8/p`$ for the optimal drop divided by $`\min(X_a,X_b)`$ at any nonzero distance from both words, including away from the endpoints.

Discard null distances. By the [cell-edge bound](exchange-grid.md#a-bound-on-the-total-exchange-at-cell-edges), the remaining weight is at most $`L`$. Indeed the column has the same weak sign at each point as every other column, and every non-null column has absolute size at least one at two or more one-sided cell edges in the limiting sense. One can also use the cited bound directly. Take the measure of fractional parts of the distances, and add the probability on phases with density
```math
r\longmapsto X_c^{-1}\sum_{i=0}^{L-1}|f(i+r)-c_i|.
```
If $`X_c=0`$, use the original or complementary word directly. Otherwise this joint measure has mass at most $`L+1`$. Cut at its quantiles for every positive multiple of $`1/p`$ through the total mass, adding the reflected cuts and the two endpoints. Each **open** piece has mass at most $`1/p`$, even with atoms. There are at most $`2(L+1)p+2`$ cut points.

Project each distance onto the enclosing cuts within its integer interval using linear interpolation weights. This is phase averaging of $`f`$ in each cell on every piece. Indeed each of the two neighbors switches at just one phase and the reflected partition is the same. Its mean on the piece is the interpolation of the two endpoint choices. Thus $`g`$ is feasible, each cell mean is preserved and the fixed signs give the two norm equalities.

Within each piece each of the two neighbor terms can vary by at most the distance weight on that piece or its reflection. Consequently $`\|f-g\|_\infty\le2/p`$. For the linear difference in (1), full pieces cancel. In either bracket the kernel cuts at a single common phase across the cells. The total integral of $`|f-g|`$ over the cut piece across all cells is at most $`2X_c/p`$ by the second measure and averaging. This bounds the two linear terms together by $`4X_c/p`$. The difference of the two quadratics is at most $`(2/p)(X_c+X_c)`$. This proves (4).

## Converting an arbitrary small change near the complement

Fix $`p`$ and use (4) with $`c=b`$. Take a sequence $`X\downarrow0`$ approaching the limiting rate and replace its members by the approximants. Call such an approximant $`f=b+u`$ again. We lose at most $`8/p`$ in rate. We show how to put each approximant in the class of (2) with a further loss tending to zero.

### Moving the cuts away from the middle

There is $`1\le q\le32^M`$ such that all distances in refined units are within $`1/32`$ of integers. Indeed put the fractional parts of the first $`32^M+1`$ simultaneous multiples, including zero, into $`32^M`$ boxes of side $`1/32`$, padding with zero coordinates if necessary. Subtract two in the same box. This is just simultaneous Dirichlet approximation.

Work in the refined units, writing $`Y=q X`$ for the size and $`N=nq`$ for the mass of each color. Since $`q`$ is bounded for fixed $`p`$, $`Y`$ tends to zero. All the cuts of $`f`$ within cells are at depths at most $`1/32`$ from their edges. Write $`d_i`$ for the common value of $`u`$ on the middle $`15/16`$ of cell $`i`$. We have $`\|d\|_\infty\le2Y`$. Also $`d`$ belongs to the span of the integer columns of the refined word. Rounding every distance to its nearest integer gives exactly these middle values for $`f`$ and the uniform integer exchange gives $`b`$.

With $`s`$ denoting phase and $`r=\min(s,1-s)`$, put
```math
\lambda(s)=
\begin{cases}
1 & r\lt1/8,
\\ 3 & 1/8\lt r\lt1/4,
\\ 0 & r>1/4 .
\end{cases}
```
Values at the cuts are immaterial. Replace $`u`$ by $`\widetilde u=\lambda u`$ in every cell. The unchanged outer eighths contain all the cuts, and elsewhere $`u=d`$. Thus the replacement keeps every cell mean, has size $`Y`$, vanishes on all middle halves and preserves the box for small $`Y`$. Its difference from $`u`$ is bounded in height by $`4Y`$.

### Controlling the full peak

In refined units write $`\psi(h)=\int_0^h\lambda(s)\,ds`$ on $`[0,1]`$. This map is nondecreasing, commutes with reflection and fixes the two outer eighths. Integrating the new change through phase $`h`$ gives exactly the integral of the old one through $`\psi(h)`$, since all moved values are constant on the affected part before replacement. Hence for every integer $`k`$,
```math
B^b_{\widetilde u}(k+h)=B^b_u(k+\psi(h)).
```
Here and below, this linear identity uses the change from $`b`$ in (1).

On the outer eighths, the original overlap is unchanged at the compared lags and the difference in the two quadratic corrections is at most $`8Y^2`$ by the height and size estimates. For $`1/8\le h\le7/8`$ the same range holds for $`\psi(h)`$. Both quadratic corrections there are $`O(Y^2)`$. Indeed the two phases cannot both be within $`1/32`$ of integers, so one factor is bounded by $`6Y`$. Integrate the other and sum the two choices. On a maximizing interval the original overlap is constant. On every other interval its value in this middle range is below the original peak by at least $`1/8`$ in refined units, since the refined counts are integral. That fixed slack dominates all corrections for small $`Y`$. We conclude
```math
P(b+\widetilde u)\le P(f)+O(Y^2)
```
in refined units.

### Realizing the correction with nonnegative weights

The signed correction $`z=\widetilde u-u=(\lambda-1)d`$ is an exchange combination with coefficient sum in absolute value $`O_q(Y)`$. To see this, first express $`d`$ in a fixed basis from the integer columns. Its coefficients are $`O_q(Y)`$ by finite dimensionality. For $`0\lt h\le1/2`$ put $`I_h=\mathbf1_{\{\min(s,1-s)\lt h\}}`$. Directly from the two neighbor switches,
```math
V_{j+h}-V_j+V_{j+1}-V_{j+1-h}=I_h(V_{j+1}-V_j).
```
Sum from $`j=0`$ to one below a chosen integer to mask that column, using $`V_0=0`$. Now $`\lambda-1=3I_{1/4}-2I_{1/8}-1`$. The signed coefficients $`c_s`$ of $`z`$ thus use just the five phases $`0,1/8,1/4,3/4,7/8`$.

For each phase $`h`$ we have the [uniform exchange identity](successive-moves.md)
```math
\sum_{j=0}^{2N-1} V_{j+h}=N\sigma.
```
Every cell sees all the others once, with any terms from its own cell zero. For every negative $`c_s`$ add $`-c_s`$ at every distance of its phase in this identity. Discard the null board-length column if present. This adds $`\tau\sigma`$ in total, with $`\tau=N\sum_s(-c_s)_+=O_q(Y)`$. Combine with the exchange producing $`f`$ and divide **all** weights by $`1+\tau`$. They are nonnegative, use at most $`M+5Lq`$ distances, and yield precisely
```math
b+\frac{\widetilde u}{1+\tau}.
```
The middle halves remain unchanged from $`b`$. The normalization costs $`O_q(Y^2)`$ in integral norm and thus also in peak. The new size is $`Y/(1+\tau)`$. Since $`|m-P(f)|\le2X`$ in original units and rates are invariant under rescaling the board, the additional loss in rate tends to zero. There are only finitely many $`q`$ for fixed $`p`$. This completes (2).

### Finite tests and scope of the reduction

For fixed bounds on the number of distances and on $`q`$, comparisons of the supremum with rational numbers are decidable by real polynomial inequalities. Order the fractional cuts and their reflections together with the quarter cuts, including coincidences. On each nonempty piece heights are affine in the weights. Test the box and middle-half conditions there. To compute the peak it suffices to check differences of the profile cuts, including the board ends. After ordering the translated cuts the product integrals are sums of affine lengths times products of heights. The size is likewise polynomial using the fixed signs. For a proposed rate $`c`$, test existence with $`X>0`$ and every overlap strictly below $`m-c X`$. This tests whether the supremum exceeds $`c`$ without assuming attainment. [Real quantifier elimination](https://doi.org/10.2307/1969640)

The bounds in (2) are large. Their purpose is a finite approximation to any prescribed accuracy. They do not in general decide equality of the limiting rate to zero. The earlier [absolute grid bound](exchange-grid.md) controls the peak at arbitrary amplitude. The [shrinking strips analysis](shrinking-strips.md) concerns distance from the original word. It localizes large heights near the null distances. Near the complement, cancellation can leave narrow regions of large change at other phases. The simultaneous subdivision and the correction above handle these phases without a rank hypothesis.

## Application to weak first moves

Every word satisfying the [linear test and nonzero harmonic in the harmonic correction theorem](harmonic-correction.md#the-linear-test) has $`\gamma>0`$, even if the constructed direction has zero slope at several original maxima.

The cited proof gives a fixed step function $`w`$, a real constant $`c`$ and a perturbation
```math
v=\epsilon w+\epsilon^2 c\sigma
```
for which $`a+v`$ stays in the box and all integer maximizing overlaps strictly decrease for every sufficiently small $`\epsilon>0`$. The function $`B^a_w`$ is nonpositive at those knots and strictly negative on all open maximizing intervals, by the pulse construction there. Both terms in $`v`$ have fixed signed distance expansions.

Compress $`v`$ within each cell by sending its left half to the first quarter and its right half to the last quarter, leaving zero in the middle. Call the result $`v'`$. At every integer shift the linear and quadratic terms are each halved. On an open maximizing interval, the linear part of the compressed $`w`$ at $`k+h`$, $`0\lt h\le1/4`$, is $`B^a_w(k+2h)/2`$ by the two cut integrals. There is a reflected formula near the right endpoint. In the middle it is the value at the midpoint of the old interval divided by two. Hence it is strictly negative throughout the open interval. The compressed changes have a fixed finite set of cuts, so first-order strictness at all noninteger maximizing differences of cuts, strict decrease at the integer contacts, and fixed slack at all other differences give $`P(a+v')\lt m`$ for small $`\epsilon`$.

For clarity, the [reflected mask identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) still give a signed distance expansion after compression. The even and odd parts of the phase vectors under reflection lie in the two required spans at every piece and are zero in the new gap. The coefficients are $`O(\epsilon)`$ by linearity on the fixed subdivision. To realize $`b-v'`$ use the uniform phase identity to offset each negative coefficient of $`-v'`$. This consumes a fraction $`O(\epsilon)`$ of $`\sigma`$. Fill the rest with the uniform integer exchange. Now $`b-v'`$ belongs to $`\mathcal E_1`$ and has strictly lower peak. This proves the assertion by (2).

## A path that height scaling cannot replace

Use the [34-cell word and support of the successive tests](successive-moves.md#two-rounds-are-needed)
```text
1111101000010000001010001111111100
```
with $`R=(4,6,15,17,18,19,28,30)`$ in zero-based indexing. Its peak is eight and every cell occurs in a maximizing pair. In this example the defect from the chosen reference word must vanish off $`R`$.

There are no nonzero ordinary changes supported on $`R`$ from the original orientation. Every non-null integer distance affects an outside cell, as checked exactly. Integral means of the real columns interpolate and the signs prevent cancellation. At the complementary orientation, let $`f=b-v`$ so $`P(f)=P(a+v)`$. The kernel at the maximizing lag $`-10`$ vanishes on $`R`$. Thus
```math
8-P(f)\le A_v(-10)\le\|v\|_\infty\|v\|_1.
```
In particular any improving sequence tending to the complement in height has rate tending to zero. The earlier [path on thirds](successive-moves.md#a-path-on-thirds) gives such a sequence.

Take $`H=8192`$. In the order of $`R`$, let the signed vector $`d`$ have inward magnitudes
```math
(9,1,4,13,3,1,1,4).
```
It is zero elsewhere. Form three columns $`x,y,z`$ by taking $`d`$ three times and adding $`H^2`$ times these rows on the indicated cells.
```math
\begin{array}{c|rrr}
i&x&y&z
\\ 4&-1&-2&0
\\ 15&1&2&0
\\ 18&0&0&-3
\\ 19&2&0&1
\end{array}
```
On the twelve equal parts of each cell use the successive values
```math
H^3 v=(x,x,y,0,0,0,0,0,0,y,z,z).
```
The [exact checker](check_affine_exchanges.py) gives $`f=b-v\in\mathcal E_1`$ and
```math
X=\frac{4H^2+36}{2H^3},\qquad
8-P(f)=\frac{H^2+3}{2H^6}.
```
It expands $`y`$ and $`(x+z)/2-y`$ in integer distance columns. The two even masks have widths $`1/4,1/6`$. The odd mask of width $`1/6`$ uses $`(z-x)/2`$ in the forward-minus-backward columns. For each phase the largest positive signed coefficient of $`v`$, or zero if larger, is allocated uniformly on that phase. These allocations use less than two fifths of the uniform exchange. Fill the remainder at phase zero and subtract the signed expansion. The verifier counts 166 positive weights, including one at distance zero. That column is null. The other 165 columns all act on the word. The verifier reconstructs the profile and evaluates the peak at every fine-grid lag.

Apply (3) with these fixed weights. The complementary peak at 10 realizes equality at every scale, since the peak of $`a+v`$ is at $`-10`$ and the original word also maximizes there. Thus
```math
\frac{8-P(f_t)}{\|f_t-b\|_1}
=\frac{H^2+3}{H^3(4H^2+36)}>0
\qquad(0\lt t\le1).
```
The location of the exchange distances, even with fixed weights, changes what is possible at a given rate.

## Verification and comparison

Run `python3 -I -O -B check_affine_exchanges.py` here. The [checker](check_affine_exchanges.py) uses the earlier exact linear algebra and contact checks. It tests the shrinking identity, interpolation on a nonuniform partition, and the middle-half replacement on all balanced words through eight cells. The general limiting argument is a written proof. No Lean verification is claimed.

The starting word, the support and the two perturbation vectors are from [the successive tests](successive-moves.md). The new conclusions are the rate formula, the approximation proportional to the change, and the conversion to paths of fixed weights. [Fang](https://hexagonmath.org/pdf/2612.00872v1) treats fixed cell means. [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) considers dilation and repair at jumps. The [published moment reconstruction](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-36-minimum-overlap) addresses the value of the infimum. The example has peak ratio above the known upper bound. Finite attainment, the universal exchange question and the exact constant remain open. [Campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
