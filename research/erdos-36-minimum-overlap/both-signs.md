# Finite attainment in Erdős #36 requires tied neighbors on both signs

**Partial theorem.** A [separate Codex audit](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8085396928) checked the proof and examples. External review remains open.

If a finite balanced binary partition realizes the limiting minimum overlap, there are two consecutive positive maximizing shifts and two consecutive negative maximizing shifts. The conclusion is independent of the end colors. Isolated maxima on one side cannot suffice for attainment, however long the maximizing runs on the other side.

We prove this by constructing a balanced change of cell means. It makes every positive maximizing shift fall at a uniform first-order rate. It also makes every isolated negative maximum fall at that rate. Reflection gives the second choice. A scalar test handles some cases with ties on both signs.

For ordinary distance exchanges we give a separate span test for this construction. It works on the [two examples](#ordinary-exchanges-on-words-passing-the-endpoint-test), including one where neither of the two changes belongs to the span. We do not know whether an ordinary combination always succeeds, even in the one-sided case treated by the theorem.

## Two moves on the original cells

Write $`a`$ for the red indicator on $`L=2n`$ cells indexed from zero, $`e=L-1`$, and $`b`$ for the blue indicator. Extend both by zero. Let $`C(k)=\sum_i a_i b_{i+k}`$, $`m=\max_k C(k)`$ and $`K=\{k:C(k)=m\}`$. We call members of $`K`$ contacts. Zero is inactive. For a balanced change $`v`$ the overlap of the word with red heights $`a+\epsilon v`$ at any integer lag is
```math
C(k)+\epsilon B_v(k)-\epsilon^2 A_v(k),\qquad
B_v(k)=\sum_i v_i(b_{i+k}-a_{i-k}),\qquad A_v(k)=\sum_i v_i v_{i+k}.
```
These overlaps interpolate affinely between integer lags. A profile of the same mass with heights in the unit box and peak below $`m`$ rules out attainment of the limiting ratio at this partition by the continuous formulation. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For $`0\le i\le e`$ set
```math
\begin{aligned}
z_i&=(i+1)a_{i+1}+(L-i)a_{i-1}-(L+1)a_i,
\\ X_i&=z_i+L\mathbf1_{i=e},\qquad Y_i=z_i+L\mathbf1_{i=0}.
\end{aligned}
```
Both are balanced. Each $`a_j`$ contributes $`j+(L-1-j)-(L+1)=-2`$ to the sum of $`z`$, including at the ends. The addition replaces the missing $`2n`$ units. Both moves point inward, with entries of magnitude at most $`L+1`$. For instance $`a+X/(L+1)`$ averages the two neighboring heights with weights proportional to $`i+1,L-i`$, using blue just beyond the left edge and red just beyond the right edge. For $`Y`$ reverse the exterior colors.

**Slope identity.** At every $`1\le j\lt L`$,
```math
B_X(j)=(L-j)C(j-1)+(L+j)C(j+1)-2(L+1)C(j).
\tag{1}
```
Indeed $`-X`$ has the same neighbor formula on $`b`$ with the addition at zero. At a positive shift the red addition on the right and blue addition on the left cannot contribute. In the remaining terms a product $`a_r b_{r+j-1}`$ receives weights $`r`$ and $`L-r-j`$, whose sum is $`L-j`$. If a term is missing at an endpoint its weight is zero. A product $`a_r b_{r+j+1}`$ receives $`L-r-1`$ and $`r+j+1`$. The two subtractions give the last term of (1). Reflecting the word gives the same identity for $`B_Y(-j)`$ with all three lag signs reversed.

For $`k=\delta j\in K`$ with $`j>0`$ and $`\delta=\pm1`$ put
```math
\begin{aligned}
D_k&=2m+(L-j)(m-C(k-\delta))+(L+j)(m-C(k+\delta)),
\\ h_k&=1-\delta(a_j-a_{e-j}).
\end{aligned}
```
The two terms beyond $`2m`$ account for the inner and outer neighbor deficits. Since $`Y-X`$ adds $`L`$ at zero and subtracts $`L`$ at $`e`$, its slope is $`L h_k`$ at a positive contact and $`-L h_k`$ at a negative contact. Thus
```math
\begin{array}{c|cc}
 & B_X(k) & B_Y(k)
\\ k>0 & -D_k & L h_k-D_k
\\ k\lt0 & L h_k-D_k & -D_k .
\end{array}
\tag{2}
```

At an isolated contact both deficits are positive integers. Hence $`D_k\ge 2m+2L`$, whereas $`h_k\le2`$. If all negative contacts are isolated, $`B_X(k)\le-2m`$ at **every** contact. This includes having no negative contacts. Use $`Y`$ if the positive contacts are isolated. This proves the theorem once we take a sufficiently small step.

For an explicit bound use $`\epsilon=1/(2L(L+1)^2)`$. The quadratic cost is at most $`\epsilon/2`$ since $`|A_v|\le L(L+1)^2`$. The box holds and the peak is at most
```math
m-(2m-1/2)\epsilon .
```
Indeed every inactive knot starts at most at $`m-1`$ and has $`|B_v|\le L(L+1)`$. These inequalities suffice because $`L(L+1)+2m\le 2L(L+1)^2`$.

## A sharper restriction when both signs have intervals

Let $`r_+,r_-`$ be the minima of $`D_k/(Lh_k)`$ over positive and negative contacts respectively, omitting those with $`h_k=0`$. Set an empty minimum to infinity. For $`0\le t\le1`$ write $`v(t)=(1-t)X+tY`$. By (2), all contact slopes are strictly negative precisely when
```math
t\lt r_+,\qquad 1-t\lt r_- .
\tag{3}
```
Therefore a finite minimizer requires $`r_++r_-\le1`$. Both minima must occur on nonisolated contacts because an isolated one gives a ratio above one. In particular, **on each sign** there must be a nonisolated contact with $`h_k>0`$. This restriction uses only the original word. A strict solution of (3) suffices without any prescribed weak first move.

For ordinary exchanges put $`V_s(i)=\sum_{j=i\pm s}(a_j-a_i)`$, summing only over on-board neighbors. Use the real linear span $`S`$ of these columns at integer distances $`1\le s\lt L`$. In addition to (3) require $`v(t)\in S`$. This is automatic at rank $`L-1`$. At smaller rank impose the affine equations $`w\cdot v(t)=0`$ over a basis of the orthogonal complement. The allowed parameters from these equations form the full line, a singleton or the empty set.

Indeed, write $`v(t)=\sum_s c_s V_s`$. As $`\sum_s V_s=n(b-a)`$, the ordinary weights $`1/n-\epsilon c_s`$ applied to the original word give the exact on-board complement of $`a+\epsilon v(t)`$. For all sufficiently small positive $`\epsilon`$ these weights are nonnegative, the box holds and (3) gives a strict drop at every contact. The inactive knots retain slack. Complementation just reflects the lags. This is the earlier [complement implementation](exchange-distances.md#all-real-distances-in-the-first-order-test).

## Ordinary exchanges on words passing the endpoint test

In each example every cell occurs in a maximizing red-blue pair. No single native distance has strictly negative slopes at all contacts. Both examples have ratios above the published upper bound. Their purpose is to test the implementation.

**One run of eleven.** On
```text
1111001101010000001101
```
the peak is five. Its contacts are $`-1`$, the integers from 1 to 11, and 13 and 14. The negative side is isolated. The native columns have rank 20 on 22 cells. In addition to balance, their orthogonal complement has the following normal.
```text
25 25 25 67 97 38 -76 35 108 -33 -33 132 108 -49 -2 85 42 -30 70 119 25 0
```
Its products with $`X,Y`$ are $`-5,545`$ respectively. Thus only $`t=1/110`$ gives membership. For $`109X+Y`$ the largest contact slope is $`-1056`$. Dividing this direction by $`2^{17}`$ gives an ordinary implementation up to complement with normalized peak $`5359923519/11811160064\lt5/11`$.

**Intervals on both signs.** On
```text
10100100000111111101001100
```
the peak is six and the contacts are
```math
-13,-10,-9,-8,-7,-5,-4,\quad 1,2,4,5,6,7,8.
```
The rank is 25. The largest contact slopes of $`X,Y`$ are $`9,40`$ respectively. The largest for $`4X+Y`$ is $`-7`$. Dividing this mixture by $`2^{13}`$ gives an ordinary implementation up to complement with normalized peak $`7742215/16777216\lt6/13`$. Both examples dilate by repeating each cell and multiplying each distance by the repetition count. The entire overlap curve scales in both coordinates, so the same normalized decreases hold with arbitrarily long runs.

## Checks and comparison

Run `python3 -I -O -B check_both_signs.py` from this directory. The [exact verifier](check_both_signs.py) checks the two slope formulas at 115,316 signed lags of all 4,706 balanced words through fourteen cells. It checks the explicit gap on the 4,420 words with at least one side isolated. Mixtures work on 258 more words in that range. For the two examples it solves for the distance coefficients, checks nonnegativity of the complementary weights, reconstructs every height, verifies balance and checks every signed overlap. The arbitrary-length proof is written. No Lean verification is claimed.

The [signed padding argument](extremal-profiles.md#equal-maxima-on-the-two-sides) requires both signs to attain the maximum. The [five-shift result](five-consecutive-shifts.md) requires a long run somewhere. The [adjacent contact test](adjacent-contacts.md) starts with a weak mean and uses related boundary counts to lower interval interiors. Here (1) constructs the mean itself and (2) controls isolated contacts on the other sign. [Fang](https://hexagonmath.org/pdf/2612.00872v1) considers refinements with fixed parent means. [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) studies variations near jumps. We found no matching general two-sign necessity in the bounded comparison for [#1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8085131853). The universal exchange problem, finite attainment and the exact limiting constant remain open.
