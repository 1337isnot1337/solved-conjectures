# Distance exchanges at short tied intervals in Erdős #36

**Partial theorem. Independent review is pending.** At every peak ratio at most $`0.381`$, two explicit exchange constructions below give sufficient conditions for improvement. One acts on the original cells. The second deals with the intervals left flat by a strictly inward weak move. In that case we can ignore **every isolated maximum** and every interval where at least one endpoint falls. Both constructions allow arbitrary longer maximizing shifts, including arbitrarily many consecutive ties on both signs. There is no rank or endpoint coverage hypothesis.

The main step is a discrete antiderivative taking paired exchange distances into the space of variations on half cells. It lets us prove quantitative bounds for two different obstructions with the same estimates. Neither obstruction has been ruled out in general. In particular this does not settle universal exchange descent, finite attainment or the limiting constant.

## Two width tests

On $`L=2n`$ unit cells indexed from zero let $`a`$ be the indicator of a set of size $`n`$ and $`b`$ its on-board complement. Extend both by zero. Write $`C(k)=\sum_i a_i b_{i+k}`$, $`m=\max C`$, $`K=\{k:C(k)=m\}`$. Call these signed shifts contacts. A contact is short if $`|k|\lt n`$. Let $`J`$ count interior changes of color. Assume $`m/n\le 0.381`$. The continuous reduction and Haugland's upper bound put **every possible finite minimizer** in this range. A strictly lower peak on a subdivision with heights in the unit box and unchanged mass rules out finite attainment. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For signed $`j`$ let $`F_j(i)=a_{i+j}-a_i`$ when both indices lie on the board, zero otherwise. Set
```math
V_s=F_s+F_{-s},\quad D_s=F_s-F_{-s},\quad
S=\mathop{\mathrm{span}}\{V_s\},\quad O=\mathop{\mathrm{span}}\{D_s\}
\quad (1\le s\lt L).
```
Use $`\sigma=b-a=n^{-1}\sum_s V_s`$ and $`B_v(k)=\sum_i v_i(b_{i+k}-a_{i-k})`$ for the first variation. The width of a set of magnitudes is its largest minus its smallest member, taken as zero on the empty set.

1. If the short contact magnitudes have width at most $`m/(2(J+3))`$, a nonnegative mixture of **two complementary distances and the uniform direction** lowers the full peak.
2. Suppose $`d\in S`$ satisfies $`\sigma_i d_i>0`$ everywhere and $`B_d\le0`$ on $`K`$. Keep only the edges $`[k,k+1]`$ with both endpoints in $`K`$ and both slopes zero. Collect the short endpoint magnitudes of these edges. If their width is at most $`m/(6(J+3))`$, an ordinary nonnegative distance combination on a subdivision lowers the peak. The larger width $`m/(2(J+3))`$ works if $`\mathbf1\in O`$.

The [earlier width theorem](short-shift-dispersion.md) gave $`m/(16J+28)`$ for all short contacts without the upper restriction on the ratio. The [two-band theorem](two-short-bands.md) applies to two narrow groups of contacts. The second assertion here concerns a different set that may be much smaller even when many short magnitudes maximize.

## Passing from the interval rows to cyclic distances

For $`1\le s\lt L`$ put $`U_s=V_s+V_{L-s}`$. This is the circular second difference of $`a`$, including the double contribution when $`s=n`$. Define
```math
P(s)=C(s)-C(-s)=\sum_{i=0}^{s-1}(a_i-a_{L-1-i}),
\qquad \bar P=\frac1L\sum_{s=0}^{L-1}P(s).
```
Extend $`P`$ by linear interpolation to $`[0,L]`$. It is 1-Lipschitz and $`P(L-s)=P(s)`$. For a zero-sum vector $`v`$ use $`(Tv)_i=\sum_{r\lt i}v_r+v_i/2`$ on the board and zero outside. For an interval between two consecutive signed contacts put
```math
H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k},\qquad
\bar B_v(k)=\tfrac12(B_v(k)+B_v(k+1)).
```
Summation by parts gives $`H_k\cdot Tv=-\bar B_v(k)`$. Indeed $`(Tv)_i-(Tv)_{i-1}=(v_i+v_{i-1})/2`$ also at both boundaries by the zero sum. Move the two differences in $`H_k`$ onto this primitive.

The required odd vectors have simple formulas. With cyclic indices write
```math
R_j(i)=a_{i+j}-a_{i-j}=D_j(i)-D_{L-j}(i),\qquad
W_s=\sum_{j=1}^{s-1}R_j+\tfrac12 R_s.
```
Then
```math
W_s=TU_s+P(s)\mathbf1,\qquad W_*=\frac1L\sum_{s=1}^{L-1}W_s=T\sigma+\bar P\mathbf1 .
\tag{1}
```
For the first equality, the difference of consecutive entries of the displayed sum for $`W_s`$ is the mean of the two corresponding entries of $`U_s`$, by telescoping. At index zero subtracting $`U_s(0)/2`$ leaves the first $`s`$ red mass minus the last $`s`$ red mass. The second equality follows by averaging. Both $`W_s,W_*`$ belong to $`O`$, even if the constant vector does not.

Let $`D=\sum_{j=1}^{L-1}D_j`$ and $`h_k=|H_k\cdot\mathbf1|`$. The [signed incidence calculation](adjacent-contacts.md#an-explicit-direction-for-one-sign-and-a-necessary-condition-on-both-signs) gives $`H_k\cdot D=2m-nh_k`$ on every contact edge. Take $`z=0.762`$, or $`z=0`$ when $`\mathbf1\in O`$. For any $`\alpha\ge0`$ put $`c=P(s)+\alpha\bar P`$. The following explicit $`u\in O`$ satisfies
```math
\begin{aligned}
u&=-W_s-\alpha W_*+
\begin{cases}
c\mathbf1 & (\mathbf1\in O),
\\ |c|D/n & (\text{otherwise}),
\end{cases}
\\ H_k\cdot u&\le\bar B_{U_s+\alpha\sigma}(k)+z|c|.
\end{aligned}
\tag{2}
```
Indeed the constant term in (1) contributes at most $`|c|h_k`$ in the second case, canceled by the incidence term apart from $`2m|c|/n`$. Thus it suffices to control ordinary knot slopes with a scalar error.

For the native problem use $`z=0`$ without any condition on $`O`$. Strictly negative slopes on all contacts for $`U_s+\alpha\sigma`$ give an ordinary direction straight away. The inactive knots have slack, all movements point weakly inward, and the real overlap interpolates between integer knots. For the interval problem use (2) on the retained edges. Strict negativity there gives the [linear test in the harmonic correction theorem](harmonic-correction.md#the-linear-test) together with the given $`d`$. That theorem implements ordinary nonnegative distances on a finite subdivision, including the second-order decrease needed at isolated zero slopes. If there are no retained edges one can take $`u=0`$.

## A quantitative version for every center

Choose any integer center $`1\le s\le n`$. For a contact put $`j=|k|`$, $`\epsilon=\mathop{\mathrm{sgn}}k`$ and
```math
f_s(k)=2C(\epsilon(j-s))+2(j-s)_++8(s-j)_+,
\qquad r_+=\max(r,0).
\tag{3}
```
Use the following exact constants.

| Situation | $`z`$ | $`q`$ | $`\ell`$ | $`\delta`$ |
| --- | --- | --- | --- | --- |
| Native, or intervals with $`\mathbf1\in O`$ | 0 | 1.28 | 0.93 | 1/2 |
| Intervals in general | 0.762 | 1.33 | 0.88 | 1/6 |

In the first assertion it suffices that $`f_s(k)\le\delta m`$ at all short contacts. In the second it suffices that on **each retained edge having a short endpoint**, the average of $`f_s`$ over its short endpoints is at most $`\delta m`$. An edge crossing the cutoff uses just its one short endpoint. The same center must work throughout.

To see the width statements, choose the smallest short magnitude under consideration, or $`s=1`$ if there are none. At displacement $`r\ge0`$ a red-to-blue pair must cross a downward change of color. Each such change accounts for at most $`r`$ pairs. The other sign uses upward changes. Thus $`2 C(\pm r)\le(J+1)r`$ at nonnegative integer $`r`$. At the chosen center the cost is at most $`(J+3)(j-s)`$.

## Bounding the slopes

Write
```math
x=s/m,\quad y=|P(s)|/m,\quad v=x-y,\quad
w=x+(1+z)y,\quad \alpha_0=w/\ell .
```
The following scalar facts are verified in the last section.
```math
\begin{aligned}
2n-4m+z|\bar P| &\le qm,\qquad n-4m+|P(n)|+z|\bar P|\le-\ell m,
\\ G=2-v-zy-\alpha_0(q-v)&>\delta\max\{1,(4+2\alpha_0)/8\}.
\end{aligned}
\tag{4}
```

First, $`B_\sigma(k)=L-4m-j+|P(j)|`$ at any contact, by [counting unlike pairs](shift-distribution.md#the-uniform-exchange). By (4) and the Lipschitz bound,
```math
B_\sigma(k)+z|\bar P|\le
\begin{cases}
(q-v)m+2(s-j)_+ & (j\lt n),
\\ -\ell m & (j\ge n).
\end{cases}
\tag{5}
```

Next, with $`r=(s-j)_+`$, the cyclic exchange satisfies
```math
B_{U_s}(k)\le
2(C(k-s)+C(k+s)-2m)+s-\epsilon P(s)+r+\epsilon P(r).
\tag{6}
```
For positive $`k`$, taking the full-line second differences of both zero-extended colors gives the first term. Discarding the off-board portions only decreases the slope, since the colors and the discarded exterior second differences are nonnegative. To make the differences cyclic, restore the wrapped translates inside the board. Red wrapped onto the left and blue wrapped onto the right contribute at most the red mass of the last $`s`$ cells plus the blue mass of the first $`s`$, which is $`s-P(s)`$. Red wrapped onto the right can contribute only from the first $`r`$ positions of the original word. The corresponding blue restoration uses the last $`r`$ positions. Together they contribute at most $`r+P(r)`$. Reflection proves the negative case.

At long contacts (6) gives $`B_{U_s}(k)+z|P(s)|\le wm`$. At short contacts use $`\epsilon P(j)=|P(j)|`$, so $`-\epsilon P(s)\le-|P(s)|+2|j-s|`$. One of the shifted counts is $`C(\epsilon(j-s))`$ and the other is at most $`m`$. It follows that
```math
B_{U_s}(k)+z|P(s)|\le
(-2+v+zy)m+2C(\epsilon(j-s))+2(j-s)_++4(s-j)_+ .
\tag{7}
```

Combine (5) and (7) with coefficient $`\alpha_0`$ on (5). Including both scalar errors, the bound at long contacts is zero. At short contacts it is at most
```math
-Gm+\max\{1,(4+2\alpha_0)/8\}\, f_s(k).
\tag{8}
```
By (4) this is strictly negative under the native test, or strictly negative on average over the short endpoints of each indicated edge under the interval test. Increase $`\alpha_0`$ slightly to make the bound at all long contacts strict too. There are only finitely many strict comparisons to preserve. This proves both claims by (2) and the native argument following it.

### Restrictions on obstructing probabilities

For any probability on $`K`$ with nonnegative expected slope on all the ordinary native distances, the short mass is positive and **for every center** the conditional expectation of $`f_s`$ given a short contact exceeds $`m/2`$. Average the same bounds. Equation (5) rules out zero short mass. Equation (8) gives the strict conditional inequality.

For any probability on retained edges whose average $`H_k`$ annihilates $`O`$, choose one of the two endpoints uniformly after sampling the edge. This law also gives positive mass to short contacts, and the corresponding conditional expectation exceeds $`m/6`$, or $`m/2`$ if $`\mathbf1\in O`$. Indeed (2) bounds an average equal to zero by the corrected slopes. For the short mass assertion use the same construction with $`W_*`$ alone and $`c=\bar P`$, then apply (5). In both settings the short mass is at least $`\ell/(q+\ell)`$, by using $`B_\sigma(k)+z|\bar P|\le qm`$ at all short contacts.

## Verification of the scalar bounds

The [integer and rational checker](check_tied_intervals.py) reuses the [hat averages and positive semidefinite kernels](prefix-imbalance.md#a-finite-set-of-averages) with the smaller fixed upper cap $`381/1000`$. Here are the exact steps for (4).

Scale lengths by $`n`$. On $`[0,1]`$ write $`H(t)=P(nt)/n`$ for the normalized prefix difference. The mean $`\mu`$ of the blue position minus the red position is $`2\int_0^1 H(t)\,dt=2\bar P/n`$ by symmetry and linear interpolation. Reflect if necessary to make it nonnegative. The earlier 297 certificates include exclusion of the bins $`[44,64],[64,90],[90,125]`$ in units of $`1/200`$. The earlier variance bound puts the mean inside the cover. [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2) gives $`n/m\le66/25`$.

In the [new data](tied-intervals.json) the first two lists exclude the bins $`[13,27],[27,44]`$ in the same units. The third proves $`\mu\lt 0.044`$ on the remaining bin. The next 49 entries give an upper bound $`b_i`$ with denominator 10000 and two certificates for the two signs of each hat mean $`H_i`$. In particular $`b_{48}=0.1536`$ and $`|H(1)|\le b_{48}+1/144\lt0.161`$. These bounds on the mean and on $`H(1)`$ imply the first line of (4).

For each list, subtract from the objective the indicated multiples of the rows of [the original relaxation](check_prefix_imbalance.py), in units of $`10^{-7}`$. Only the last mass equality permits a negative multiplier. For each residual triple $`(h,u,v')`$ on the hat means $`(H_i,U_i,V_i)`$ add to the weighted right side
```math
0.381\big(2u_++2v'_++(|h|-|u|-|v'|)_+\big).
```
This is the maximum over $`|H_i|\le U_i,V_i\le 0.762-|H_i|`$, by taking endpoints first at fixed $`|H_i|`$, then maximizing the resulting affine function. For a bin exclusion the objective is zero and the upper bound is strictly negative. Standard linear optimization supplies the multipliers. The verifier uses only their rational values.

For the nearest node $`i/48`$ to $`s/n`$, the [hat error](prefix-imbalance.md#recovering-the-pointwise-inequalities) gives $`|H(s/n)|\le b_i+13/1152`$. Thus it suffices to check the second line of (4) on
```math
\frac{\max(0,(i-1/2)/48)}{0.381}\le x\le
\frac{66}{25}\min(1,(i+1/2)/48),
\qquad 0\le y\le\frac{66}{25}(b_i+13/1152).
```
After multiplying by $`\ell`$, subtract each of the two required lower bounds separately. The differences are concave quadratics in $`y`$, so both endpoints suffice. At fixed $`y`$ each is monic quadratic in $`x`$. Check its vertex clipped to the stated interval. This proves (4) with strict margin on every rectangle.

Run `python3 -I -O -B check_tied_intervals.py` here. Besides the certificates, it checks the primitive and interval identity and the slope estimates on all balanced words through twelve cells, covering 16,514 contact and distance pairs. The finite examples are cross-checks. The argument for arbitrary length is a written proof with rational certificates, without Lean verification.

**Scope and attribution.** The proof uses the earlier incidence formula, uniform slope, harmonic correction and prefix relaxation linked above. [Fang's fixed-mean analysis](https://hexagonmath.org/pdf/2612.00872v1) treats the midpoint functional and reflection of offsets. The transfer (1)–(2) and the simultaneous estimates for native contacts and endpoints of flat edges are the steps submitted here. No conclusion is claimed for all widely separated short contacts or for every word passing the endpoint test. [Campaign and comparison record](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
