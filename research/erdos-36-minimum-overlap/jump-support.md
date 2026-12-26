# How far from a color change must the profile move?

**Partial results for Erdős #36. Independent review pending.** We study where the resulting profile differs from the partition, up to complementation. The exchange distances can be long. This differs from a [cap on distances](half-cell-range.md).

* Any improvement confined within a quarter cell of the color changes can be compressed into arbitrarily narrow strips, even for arbitrary heights and a measure of exchanges.
* For heights constant on each side of each cut and varying as odd polynomials in a small parameter, success at any width implies success at half a cell with the **same height polynomials**. We give a linear test for a cubic correction.
* On 26 cells with seven consecutive maximizing shifts, a strip width **strictly greater than one quarter** is necessary and sufficient. On 22 cells the threshold for arbitrarily small changes constant on each strip is **strictly greater than one third**. Both words pass the endpoint test. In both, the even and odd distance ranks are deficient. The improvements use ordinary nonnegative exchanges.

These tests do not decide whether every finite partition admits an improving distance exchange. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2) · [Exact checker](check_jump_support.py)

## Setting

Let $`a,b`$ indicate red and blue on $`L=2n`$ unit cells numbered from zero, with each color of mass $`n`$. Extend each separately by zero. Write
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad
 C(k)=[a,b]_k,\qquad m=\max C,\qquad K=\{k:C(k)=m\}.
```
Use the integral version for real lags and step profiles. A red change $`x`$ in the box changes the overlap by
```math
 B_x-A_x=[x,b]-[a,x]-[x,x].
```
All maxima are over real lags. The original overlap interpolates linearly. A balanced competitor of smaller peak precludes attainment by the original partition in the [continuous formulation](https://arxiv.org/abs/1609.08000).

An ordinary exchange adds a nonnegative combination of $`V_s`$ to the original red profile. At each board point $`z`$ this column sums $`a(z\pm s)-a(z)`$ over on-board neighbors. Allow finite nonnegative measures of distances. Require the final profile in the unit box. We count an improvement $`a+x`$ when either it or its on-board complement is an ordinary exchange result. Complementation reverses lags. The support restriction is on $`x`$ in both cases, as in the [successive tests](successive-moves.md).

Put $`J_i=a_i-a_{i-1}`$ for $`1\le i\lt L`$ and zero elsewhere. A width budget $`h\le1/2`$ allows changes at distance at most $`h`$ on either side of each cut $`i`$ with $`J_i\ne0`$. Ignore null sets.

## Compressing an arbitrary improvement

Suppose $`0\lt h\le1/4`$ and a change meeting this budget lowers the peak to $`m-\eta`$, with $`\eta>0`$. For every $`0\lt c\lt1`$ we can meet budget $`ch`$ and lower the peak by at least $`c\eta`$.

Compress the change horizontally about each cut by factor $`c`$, filling the rest with zero. This preserves the box and balance. To do it with ordinary exchanges, move each distance toward the nearest integer by multiplying its offset from that integer by $`c`$. Split half-integer weights equally between the two choices. For $`j+s`$ with integer $`j`$ and $`0\le s\lt1`$, the forward neighbor index changes from offset $`j`$ to $`j+1`$ on the last $`s`$ of a cell. The backward neighbor changes from offset $`-j`$ to $`-j-1`$ on the first $`s`$. Missing neighbors give zero contributions. Thus on the outer $`c/2`$ at each end we replay the original half at scale $`c`$. In the middle the column gives the average of its two traces at the original midpoint, with the stated split at a tie. Integrating gives the same rule for the change, by bounded convergence. This also holds if we implement the complement, since the conversion adds only a cellwise constant and changes a sign. The original change vanishes near the midpoint.

Write $`F=B_x-A_x`$ and use $`F_c`$ for its compressed version. For $`|s|\le2h`$,
```math
 F_c(k+cs)=c F(k+s).
```
In the quadratic term, strips can meet only at cut separations $`k`$, since the next separation is at least $`1-2h\ge2h`$ away. Touching endpoints have zero measure. In each linear term the translated original color at a strip sees only the cut at the matching integer, since $`h+2h\lt1`$. Changing variables proves the identity. By linear interpolation of $`C`$, the new deficit there is the convex combination with weights $`c,1-c`$ of the old moved deficit at $`k+s`$ and the original deficit at $`k`$. Between these neighborhoods the quadratic term vanishes and the linear one is constant. The deficit is affine there. This proves the bound.

## The strip coordinates

Use heights $`u_i`$ on the first $`h`$ and $`w_i`$ on the last $`h`$ of cell $`i`$. Put $`X=(u,w)`$. Let $`S`$ be the span of the native $`V_j`$ and $`O`$ the span of their forward-minus-backward analogues, for $`1\le j\lt L`$. Define $`U`$ by
```math
 u_i=0\ (J_i=0),\quad w_i=0\ (J_{i+1}=0),\qquad
 u+w\in S,\quad w-u\in O.
 \tag{1}
```
For arbitrary changes on the strips, their averages on the two sides must belong to $`U`$. Indeed, reflection of the within-cell coordinate puts the even part in $`S`$ and the odd part in $`O`$ by the neighbor calculation above. For a complement use also $`1-2a=n^{-1}\sum_j V_j`$ on the board. This works for measures by linearity.

Conversely, for rational $`h`$, all sufficiently small pairs in $`U`$ respecting the box give ordinary exchanges up to complement. The [even and odd masks](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) realize the two parts by signed distances on the same rational grid. Choose a fixed linear right inverse on the image. If there are $`N`$ fine cells of each color, subtract the resulting small coefficients from $`1/N`$ at every positive grid distance below the board length. The result is nonnegative and implements the complement. Real widths below are analyzed as profiles. A rational working width within a given budget suffices for every construction.

Define the linear rows $`I_k,E_k`$ and quadratic forms $`P_k,R_k,S_k`$ on $`X`$ by
```math
\begin{aligned}
 I_k&=B_{u+w}(k), & P_k&=[u,u]_k+[w,w]_k,
\\ E_k&=[u,b]_k+[w,b]_{k+1}-[a,u]_{k+1}-[a,w]_k,
 & R_k&=[w,u]_{k+1},\quad S_k=[u,w]_k .
\end{aligned}
```
Put $`F_k=I_k-P_k`$. The change divided by $`h`$ at integer $`k`$ is $`F_k`$. For $`h\le s\le1-h`$ the normalized change at $`k+s`$ is
```math
 E_k-(2-s/h)_+R_k-(2-(1-s)/h)_+S_k.
 \tag{2}
```
The forward shifted color sees offsets $`k,k+1`$ on the first and last strips. The backward color sees $`-k-1,-k`$. The last strip meets a first strip $`k+1`$ cells ahead in length $`(2h-s)_+`$, the first meets a last strip $`k`$ cells ahead in length $`(2h-1+s)_+`$. For $`0\le s\le h`$ the formula becomes
```math
 (1-s/h)F_k+(s/h)(E_k-R_k)-(2-(1-s)/h)_+ S_k .
 \tag{3}
```
Here like strips overlap in length $`h-s`$ and the first cross term has length $`s`$. At the far end use $`1-s,F_{k+1}`$ and interchange $`R_k,S_k`$. Thus for fixed width there are finitely many knots, all independent of the heights.

## Reducing an entire class of paths to halves

Let the entries of $`X(t)\in U`$ be odd polynomials in $`t`$, respecting the box for all sufficiently small $`t>0`$. Call a fixed width successful if these heights strictly lower the peak for all sufficiently small positive $`t`$. Then

1. success persists at every larger width through $`1/2`$,
2. success anywhere in $`(1/4,1/3]`$ gives success everywhere in that interval,
3. success at or below $`1/4`$ gives success at every positive width through $`1/2`$.

The required smallness may depend on the new width. The same argument works if different fixed subsets of the first and last strips are allowed in (1).

Indeed, on each fixed grid of knots from (2)–(3), slack persists wherever the old overlap is below $`m`$. At the integers in $`K`$ require $`F_k\lt0`$, independent of width. Only edges $`k,k+1\in K`$ need further checks. Suppress $`k`$ in $`E,R,S`$ and read inequalities for small positive $`t`$.

For $`h\le1/3`$, the two tests at $`s=h,1-h`$ are $`E-R\lt0`$ and $`E-S\lt0`$. For $`h\le1/4`$ one needs also $`E\lt0`$. These tests suffice. The coefficients of $`R,S`$ in (2) before subtraction are nonnegative with sum at most one, and the sum is strictly positive throughout if $`h>1/4`$. If $`E\le0`$, use convex combinations. If $`E>0`$, both $`R,S`$ are positive and dominate $`E`$ in order, since $`E`$ is odd and the other two even. Thus every fixed nonzero nonnegative combination exceeds $`E`$ for sufficiently small $`t`$. Test just the finitely many knots. Formula (3) adds no further tests here.

For $`1/3\le h\le1/2`$ set $`r=3-1/h`$, increasing from zero to one. The additional tests, at $`s=1-2h,h,1-h,2h`$ respectively, are
```math
\begin{aligned}
 r F_k+(1-r)(E-R)&\lt0, & E-R-rS&\lt0,
\\ E-rR-S&\lt0, & r F_{k+1}+(1-r)(E-S)&\lt0 .
\end{aligned}
\tag{4}
```
The outer tests persist by interpolation toward the aligned tests. Adding the middle two gives $`E\lt(1+r)(R+S)/2`$. Hence $`E\lt R+S`$. This is immediate when $`R+S\ge0`$. Otherwise $`E`$ is negative and must dominate $`R+S`$ in order by parity. Both middle tests therefore persist by interpolation toward $`r=1`$. This proves the assertions.

### A linear test for the second move

Fix a first pair $`V\in U`$ strictly inward on the allowed coordinates. On each old maximizing knot of the chosen subdivision, write the normalized change as $`L(X)-Q(X)`$ with $`L`$ linear and $`Q`$ quadratic. Use
```math
 X(t)=t V+t^3Y,\qquad Y\in U,\qquad
 Q(V,Y)=Q(V+Y)-Q(V)-Q(Y).
```
Require $`(L(V),-Q(V))\le_{\mathrm{lex}}(0,0)`$ everywhere. At equalities require
```math
 \big(L(Y),-Q(V,Y)\big)\lt_{\mathrm{lex}}(0,0).
 \tag{5}
```
These are linear tests for $`Y`$. For example enumerate which first entries vanish and use a common margin one for the required strict signs by homogeneity. The terms have degrees one, two, three and four, leaving only $`-t^6 Q(Y)`$. So (5) suffices. A sixth-order improvement can escape this test. The same width reduction holds for strict decrease through degree four, by the preceding interpolation argument applied to the polynomials truncated at that degree.

Take $`V=(-J_i,J_{i+1})_i`$ in paired notation, so the first move is $`t V_h`$. Write $`T_k=[J,J]_k`$ and $`D_k=2m-C(k-1)-C(k+1)`$ for contacts. Directly, using the [one-cell slope identity](jump-layers.md#slope-and-first-distance-to-an-interaction),
```math
 I_k(V)=T_k-D_k,\quad P_k(V)=2T_k,\qquad
 E_k(V)=0,\quad R_k(V)=-T_k,\quad S_k(V)=-T_{k+1}.
```
The two strips at a cut cancel in $`E_k`$. In particular, if $`T\le0`$ on $`K`$, at half width only interiors with $`T_k=0`$ and edges with $`T_k=T_{k+1}=0`$ need (5). All the linear constraints then live on the original two vectors of cell heights, regardless of how many consecutive shifts tie.

## A sharp quarter cell on seven consecutive maxima

Use the word
```text
10000001111111011100001100
```
Here $`m=6`$ and in increasing order
```math
\begin{aligned}
 K&=(-9,-8,-7,-6,-5,-4,-3,2,3,8,9),
\\ T|_K&=(-1,0,0,0,0,0,-1,-1,-1,0,-1).
\end{aligned}
```
Every cell belongs to a maximizing pair. On the ten-dimensional space $`U`$,
```math
 E_{-9}+E_{-8}+3E_{-4}+5E_8=0 .
 \tag{6}
```
For arbitrary strip changes at width $`h\le1/4`$, each indicated midpoint has zero quadratic term by disjointness up to null sets. The linear terms are $`hE_k`$ on the strip averages because the shifted original colors are constant on the strips. Thus (6) forbids strict descent at every amplitude, even with variable heights.

For sufficiency, choose a rational width in $`(1/4,1/3]`$ within budget. In the first block list $`u_i`$ at cuts $`i`$ in increasing order, in the second list $`w_{i-1}`$ at those same cuts. The cuts are $`1,7,14,15,18,22,24`$. In this ordering take
```math
 Y=(-11,-17,1,5,17,-16,-21\quad\vert\quad16,12,-1,-5,20,21,-21).
```
This lies in $`U`$. Check at thirds. The aligned equalities of the first move are at $`-8,-7,-6,-5,-4`$, where $`I_k(Y)`$ is respectively $`-10,-2,-42,-79,-57`$. The following table gives the remaining equalities. A dash means the first move has already given a strict drop at that knot.

| Edge starting at $`k`$ | $`E_k(Y)`$ | $`R_k(V,Y)`$ at the first third | $`S_k(V,Y)`$ at the second third |
|---|---|---|---|
| −9 | 0 | — | 10 |
| −8 | 0 | 10 | 2 |
| −7 | 0 | 2 | 42 |
| −6 | −79 | −37 | 0 |
| −5 | −79 | 0 | −22 |
| −4 | 0 | 57 | — |
| 8 | 0 | 10 | — |

This gives (5), including the mixed terms on all four edges in (6). The width reduction proves sufficiency for every budget strictly above one quarter.

## A sharp third for small constant heights

Use the word
```text
1111100001000001100111
```
Here $`m=5`$, again every cell belongs to a maximizing pair, and
```math
\begin{aligned}
 K&=(-9,-8,-3,-2,2,3,4,5,8,9,10),
\\ T|_K&=(-1,-1,0,-2,-2,0,0,0,-1,-1,0).
\end{aligned}
```
For **arbitrary sufficiently small** constant strip heights, every width $`0\lt h\le1/3`$ fails. The smallness bound is uniform in this interval. No polynomial hypothesis is needed for the obstruction.

Indeed take lags $`3,4,4+h,10-h`$. Their normalized linear rows are $`I_3,I_4,E_4,E_9`$ and the corresponding quadratic terms before subtraction are $`P_3,P_4,R_4,S_9`$. On the four-dimensional $`U`$ the rows have rank three with
```math
 153 I_3+23 I_4+454 E_4+454 E_9=0 .
 \tag{7}
```
All four linear and quadratic forms vanish on the line spanned by $`V`$. Write $`X=p V+Z`$ with $`Z`$ in a fixed complementary space. By (7) and the rank, the maximum of the four linear forms is at least $`c\|Z\|`$ for a constant $`c>0`$. Indeed it is positive on the unit sphere of that space by the positive relation. Each quadratic form is bounded in absolute value by $`C\|X\|\,\|Z\|`$ for a fixed $`C`$, by expansion about $`pV`$. Thus small $`X`$ cannot lower all four values, including when $`Z=0`$.

For rational $`1/3\lt h\lt1/2`$ take the cuts $`5,9,10,15,17,19`$ in the previous convention and set
```math
 Y=(22,-3,-12,15,-22,12\quad\vert\quad-4,0,-5,-5,21,-19)\in U.
```
The only aligned first-move equalities are at $`3,4`$, with $`I_3(Y)=-3,I_4(Y)=-59`$. The middle two tests of (4) are strict at degree two unless both jump correlations vanish. In those cases $`E_3(Y)=-3,E_4(Y)=-35`$. For the outer tests an equality requires a flat aligned endpoint, since $`r>0`$ and each first-move term being averaged is nonpositive. At the edges incident to $`3,4`$ we also have $`E_2(Y)=-3`$, so the third-degree coefficient there is strictly negative. In particular $`E_9(Y)=39`$ is harmless because $`D_{10}>0`$. This proves sufficiency for every budget above one third. This second lower bound leaves variable heights and changes bounded away from zero open.

## Exact arithmetic

Run `python3 -I -O -B check_jump_support.py` in this directory. To reproduce the finite linear algebra, take bases of the perpendicular spaces to the even and odd columns by rational elimination. Restrict rows $`(p,p)`$ from the first and $`(-q,q)`$ from the second to the listed strip coordinates and take their common kernel. On its basis the checker verifies (6), (7), the ranks and membership of both corrections. The native ranks are $`24,24`$ and $`18,18`$ respectively. The script checks the leading signs directly on subdivided words and reconstructs actual nonnegative weights at $`t=2^{-30}`$ for widths $`3/11`$ and $`2/5`$. It checks the resulting box, mass and peak at all fine knots by exact arithmetic. The argument for whole intervals of widths is analytic.
