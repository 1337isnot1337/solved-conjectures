# Short maximizing shifts must be spread out

**Partial theorem for Erdős #36, independent review pending.** If the maximizing magnitudes strictly below half the board lie in one sufficiently short interval, a nonnegative mixture of ordinary distance exchanges lowers the entire peak. The larger magnitudes may be arbitrarily numerous and separated. In particular, one short magnitude suffices at any location. A quantitative version constrains every obstructing probability distribution, even when more short maxima exist. The general distance exchange question and the value of the limiting minimum remain open.

## Statement

On $`L=2n`$ unit cells let $`a`$ be the indicator of the red cells, with $`n`$ ones, and $`b=1-a`$ the blue indicator. Extend both by zero off the board. Write
```math
C(k)=\sum_i a_i b_{i+k},\qquad m=\max_k C(k),\qquad K=\{k:C(k)=m\}.
```
All shifts here are integers unless specified. A contact is a member of $`K`$. It is short if $`|k|\lt n`$, long otherwise. Zero is inactive. Let $`J`$ count the interior changes of color.

For an on-board cell $`i`$ put
```math
V_s(i)=\sum_{\substack{j\text{ on board}\\|i-j|=s}}(a_j-a_i),\quad
G=1-2a=\frac1n\sum_{s=1}^{L-1}V_s,\quad
B_W(k)=\sum_i W(i)(b_{i+k}-a_{i-k}).
```
The equality for $`G`$ counts each neighbor of opposite color once. These directions are balanced and point into the box of feasible heights. An obstruction is a probability $`\lambda`$ on $`K`$ with $`\sum_k\lambda_k B_{V_s}(k)\ge0`$ for every distance $`s`$.

**Theorem.** Any obstruction gives the short contacts mass $`p>9/41`$. Sample $`k,k'`$ independently from its conditional law on short contacts. Write $`t=|k|`$, $`t'=|k'|`$, $`h=|t-t'|`$. Then
```math
\mathbb E\left[2\big(C(h)+C(-h)\big)+\frac72 h\right]>\frac{m}{16}.
\tag{1}
```
In particular the short magnitudes in its support have diameter strictly greater than $`m/(16J+28)`$.

**Consequence.** Suppose there are no short contacts or the diameter of all short magnitudes is at most $`m/(16J+28)`$. There is a strictly improving direction in the convex hull of $`G`$ and the pairs $`V_t,V_{L-t}`$ for the short magnitudes $`t`$. The same holds whenever every probability on the short magnitudes fails (1). No span assumption is needed.

Indeed we will only test the obstruction on these columns. Finite minimax then gives a direction with negative first variation at every contact. For small positive $`\epsilon`$ the new heights $`a+\epsilon W`$ are feasible, with overlap
```math
C(k)+\epsilon B_W(k)-\epsilon^2\sum_i W(i)W(i+k).
```
The inactive integer knots have strict slack. For unit step profiles the overlap interpolates the integer knots affinely, so the full real peak decreases. By the continuous characterization, this excludes finite attainment at the word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Orienting the contacts

For $`0\le u\le L`$ set $`H(u)=C(u)-C(-u)`$. Expanding the products gives the red count in the first $`u`$ cells minus that in the last $`u`$. In particular $`H`$ is 1-Lipschitz. Write $`d_k=m-C(-k)=\mathop{\mathrm{sgn}}(k)H(|k|)\ge0`$ at contacts. The [uniform exchange calculation](shift-distribution.md#the-uniform-exchange) gives
```math
B_G(k)=L-|k|-3m-C(-k)=L-|k|-4m+d_k.
```
This is at most $`L-4m`$ at short contacts and at most $`n-3m`$ at long ones. The earlier mass bound follows since $`n/m\le1/0.379005\lt66/25`$ by [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2), and hence
```math
0\le\sum_k\lambda_k B_G(k)\lt m(41p-9)/25.
```

Choose $`\zeta`$ to be the sign of $`H(n)`$, breaking a tie arbitrarily. At every long contact $`\ell`$ of sign opposite to $`\zeta`$, the Lipschitz estimate gives $`d_\ell\le|\ell|-n`$. Thus
```math
B_G(\ell)\le n-4m.
\tag{2}
```
This extra unit of $`m`$ in the long bound lets us choose coefficients that work across different long contacts.

## A short and a long contact

Fix a sign $`\tau`$ for the short contacts. For any $`3/14\le p\le1`$ use the following table. Divide each displayed triple by the sum of its first two entries to get $`(\alpha,\beta,\gamma)`$. Put $`W_t=\alpha V_t+\beta V_{L-t}+\gamma G`$. At a shared endpoint either row applies.

| Relation | Range of $`p`$ | Numerators |
|---|---|---|
| $`\tau=\zeta`$ | $`[3/14,2/5]`$ | $`(2,2,5)`$ |
| $`\tau=\zeta`$ | $`[2/5,1]`$ | $`(3,1,1)`$ |
| $`\tau=-\zeta`$ | $`[3/14,3/10]`$ | $`(10,1,18)`$ |
| $`\tau=-\zeta`$ | $`[3/10,2/5]`$ | $`(4,0,5)`$ |
| $`\tau=-\zeta`$ | $`[2/5,1]`$ | $`(2,0,1)`$ |

**Pair inequality.** At each short contact $`k`$ and each long contact $`\ell`$, with $`t=|k|`$,
```math
p B_{W_t}(k)+(1-p)B_{W_t}(\ell)
\lt -pm/16+3p\,d_k\mathbf1_{\{\mathop{\mathrm{sgn}}(k)\ne\tau\}} .
\tag{3}
```
The same coefficients work for every such pair on this board. The exact finite proof appears below.

## Averaging the exchanges

Let $`\rho`$ be the conditional law on short contacts. Choose $`\tau`$ to minimize $`\mathbb E_\rho[d_k\mathbf1_{\{\mathop{\mathrm{sgn}}(k)\ne\tau\}}]`$. Choosing the sign of the independent sample $`k'`$ instead gives an upper bound for this minimum. By exchangeability that bound equals
```math
\frac12\mathbb E\big[(d_k+d_{k'})\mathbf1_{\{kk'\lt0\}}\big]\le\frac12\mathbb E h.
```
For opposite signs the sum on the event is $`|H(t)-H(t')|`$.

Suppose $`p\lt1`$. Average (3) over $`k`$ and an independent long contact $`\ell`$ drawn conditionally from $`\lambda`$. The average long term is already the one for the fixed direction $`\overline W=\mathbb E_\rho W_t`$. To obtain that direction in the short term, replace $`W_t`$ by $`W_{t'}`$ there and average. The cost in the slope is at most
```math
\|W_{t'}-W_t\|_1\le 2\big(h+C(h)+C(-h)\big).
```
Indeed in each neighbor direction the two shifted sites disagree on at most $`C(h)+C(-h)`$ cells where both exist, with at most $`h`$ further cells having just one neighbor. The same bound applies to the complementary distances. Use $`\alpha+\beta=1`$ and cancellation of $`G`$. [Distance comparison](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

The expected slope of $`\overline W`$ under $`\lambda`$ is nonnegative. Combining these inequalities and dividing by $`p`$ proves (1). If $`p=1`$, use $`\mathbb E_\rho V_t`$ directly. The [diagonal bound](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s) gives $`B_{V_t}(k)\le-m`$ and the same replacement costs at most $`2(h+C(h)+C(-h))`$.

Finally $`C(h)+C(-h)\le Jh`$, by charging each disagreement to a crossed jump. For two independent draws in an interval of diameter $`D`$, $`\mathbb E h\le D/2`$. Indeed, at each cut the probability of separation is $`2x(1-x)\le1/2`$, where $`x`$ is the mass on one side. Thus the left side of (1) is at most $`(J+7/4)D`$, proving the diameter assertion.

## Finite proof of the pair inequality

Reflect if necessary to make $`k`$ positive, carrying both sign choices along. Sort $`t,L-|\ell|`$ as $`u\le v\le n`$. At each center $`x`$ record five red bits in cyclic order at residues
```math
0,\quad u,\quad v,\quad L-v,\quad L-u
```
added to $`x`$ modulo $`L`$. Record also the number $`w`$ of these sites before wrapping. The normalized frequencies $`X`$ of the $`5\cdot 2^5=160`$ records count centers divided by $`m`$. Repeated sites simply force some records to be absent.

The [verifier](check_short_shift_dispersion.py) uses the following constraints on $`X\ge0`$.

1. The center is balanced. Its red count times 25 is at most 66. Every site has the same red count. The wrap indicators of residues $`s,L-s`$ sum in aggregate to the total population, since they count $`s`$ and $`L-s`$ centers.
2. For distinct slot indices $`i,j`$, keep the two colors and the indicator
   $`\mathbf1_{\{j\ge w\}}-\mathbf1_{\{i\ge w\}}+\mathbf1_{\{j\lt i\}}`$
   of crossing the board cut on the directed arc from the first to the second. Indexing starts at zero. The counts agree for all pairs with the same formal difference of slot vectors $`(0,0),(1,0),(0,1),(0,-1),(-1,0)`$. Translating the center to align the first site is a bijection that preserves the arc and the two colors. The forward arc length is the formal difference evaluated at $`u,v`$, plus a multiple of $`L`$ fixed by the cyclic order. Equivalently, first use strict spacings to choose this multiple and retain it at a tie. A directed red-blue count at fixed crossing status is at most one because its actual signed displacement is then fixed.
3. The two contact counts are one. If the long sign is opposite to $`\zeta`$, impose (2) in the form $`2B_G(\ell)/m-L/m\le-8`$.

For a positive shift use the forward residue without a wrap and the opposite residue with a wrap for the backward neighbor. For a negative shift reverse these tests. The inward sign at the center is $`1-2a_x`$. Its product with the contact gradient gives the contribution for $`G`$. Multiply that by the number of unlike neighbors at the selected distance to get the contribution for each exchange. The two distance columns split the two cyclic neighbors according to their wraps.

For table numerators $`A,B,F`$ put $`S=A+B`$. At an endpoint $`p=P/Q`$, move the sign penalty to the left of (3), divide by $`m`$ and multiply by $`16QS`$. This gives an integer row $`c`$ with target $`cX\lt-PS`$. For each constraint $`M_iX\le b_i`$ use a nonnegative multiplier $`y_i`$, allowing either sign for equalities. The [certificate](short-shift-dispersion.json) supplies a positive integer $`D`$ and sparse integer multipliers satisfying
```math
\sum_i y_i M_i\ge D c\quad\text{coordinatewise},\qquad
\sum_i y_i b_i\lt-DPS.
```
Multiplying by the nonnegative population proves the bound. There are five intervals, two endpoints apiece, two choices each for the alignment of the short sign with $`\zeta`$, the relative sign of the long contact and the index of $`t`$. All 80 checks use integer arithmetic. Affinity in $`p`$ gives (3) throughout the intervals. The data can be obtained by maximizing the displayed row under the stated constraints, recovering rational dual multipliers and clearing their denominators. The replay does not use a numerical tolerance or a solver.

## A family passing the endpoint test

Take the following 126 bits in order.
```text
010111110011101010111110101111010110101100101111011011011111110
110000011000000000100000010100001000110001101100101010100110000
```
For integers $`h\ge1`$, $`d\ge40h`$, replace each bit by $`d`$ copies. In blocks $`3,14,15,82,109,113`$, indexed from zero, flip the first $`h`$ copies. Three flips go each way. The resulting word has $`n=63d`$, $`J=62`$, and
```math
m=31d-2h,\qquad K=\{-d\}\cup[d,d+h]\cup[63d,65d]
```
at integer knots. Every cell is an endpoint of a maximizing red-blue pair. The short diameter $`h`$ satisfies $`1020h\le m`$, so the theorem applies. Taking $`d=40h+1`$ gives unbounded runs with no common dilation factor, since the color changes at positions $`d`$ and $`3d+h`$ measured from the left edge.

Neither component of the following move gives strict descent alone. At $`d`$ the slope of $`G`$ equals $`d+8h`$, and at $`64d`$ the slope of $`V_d`$ equals $`d`$. The profile
```math
a+\frac{V_d+G}{8}
```
has peak $`(1897d+36h)/64`$ at $`3d`$, a decrease of $`(87d-164h)/64`$.

Here is how the finite checks prove the family formulas. The heights before and after the move are constant on the two parts of each block and independent of their lengths. Overlap breakpoints are among $`jd,jd\pm h`$. They keep their order for $`d>2h`$. At each breakpoint all overlaps and the two indicated slopes are homogeneous linear forms in $`d,h`$, since the boundaries of the intersected intervals have fixed order. The checker evaluates the forms on $`(40,1)`$ and $`(1,0)`$. The latter is the limiting case where coincident breakpoints have the same value. The first ray verifies the stated active set and the second has maximizing shifts $`-1,1,63,64,65`$. Every claimed active breakpoint maps to one of these five on the second ray. Strict slack away from the claimed intervals on the first ray therefore suffices throughout the cone. The same argument verifies the new peak and feasibility.

To verify endpoint coverage, use only the listed contact breakpoints. Within a block the original color and the possible partners at those shifts depend only on the position relative to $`0,h,2h,d-h,d`$. At $`(4,1)`$ the four subintervals each have one representative. The checker tests partner incidences there, without needing a peak assertion at that parameter. The jump count likewise depends only on the two bits in each block and the adjoining block edges.

```sh
python3 -I -O -B check_short_shift_dispersion.py
```

**Scope and prior work.** The [earlier obstruction bound](shift-distribution.md) covers the mass below the midpoint and a location restriction. Its single exceptional magnitude criterion has a size condition. The [two-contact theorem](two-active-distances.md) chooses a mixture for one pair. Here the same table covers a distribution of long contacts, and averaging gives the conditional spread restriction for arbitrary support. The family illustrates the exchange mechanism. Its normalized peak already exceeds the known upper bound. The December 23 check covered the cited sources, the [problem record](https://www.erdosproblems.com/36), the [optimization catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), both repository branches and [issue #1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278). No matching spread theorem was found in this bounded check. The pair table, dispersion argument and example are submitted for review.
