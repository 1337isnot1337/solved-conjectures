# Five consecutive maximizing shifts are necessary for finite attainment

**Research candidate, December 23 UTC.** Let $`a`$ be a binary word with $`n`$ red and $`n`$ blue unit cells on a board of length $`L=2n`$. Extend the red indicator $`a`$ and the blue indicator $`b=1-a`$ separately by zero. Put
```math
c_k=\sum_i a_i b_{i+k},\qquad m=\max_{k\in\mathbb Z}c_k,\qquad K=\{k:c_k=m\}.
```

**Theorem.** If $`K`$ contains no five consecutive integers, a balanced fractional profile on the same board has peak strictly below $`m`$. Consequently $`m/n`$ exceeds the limiting minimum overlap $`\mu`$. If every color run has length divisible by $`d`$, attainment would require an entire maximizing interval of length at least $`4d`$ in original units. Apply the theorem after dividing the lengths by $`d`$, then interpolate and dilate.

The [previous theorem, part 2](four-consecutive-shifts.md) supplies ordinary distance exchanges except when four shifts tie on each sign and the ends have solid opposite colors for at least two cells each. Reflect if necessary so the word begins with `11` and ends with `00`. We handle these ends for every arrangement of the ties, including partitions passing the [endpoint test](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts). The passage from a fractional profile to the strict inequality for $`\mu`$ uses the continuous characterization in [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704). See also [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) and [Haugland](https://arxiv.org/abs/1609.08000).

## The move

An ordinary distance exchange $`V_s`$ adds to each point the sum of the differences between its neighbors' original red heights and its own, counting only neighbors on the board at distance $`s`$. All exchanges below use the original colors. Write $`e_j`$ for the indicator of native cell $`j`$, numbered from zero. Set
```math
\begin{aligned}
D&=4078,\qquad T=373,
\\ g&=a+(629V_{1/2}+315V_1+869V_{3/2})/D,
\\ f&=g+(T/D)(e_{L-2}-e_1).
\end{aligned}
```
The last term takes red from the second cell at the left and gives it to the second cell at the right. The difference of indicators equals $`V_{L-2}-V_{L-1}`$. **This representation uses a negative weight.** The [complement construction](end-depths.md) for small perturbations does not directly implement these fixed amplitudes at arbitrary board size. If both end runs have length exactly two and $`L\ge8`$, the same difference equals $`V_{L-3}`$ because the two outer pairs at that distance have matching colors. This gives an ordinary nonnegative combination in that case.

Subdivide into $`N=2L`$ half cells. Let $`A,B`$ be the repeated bits and $`G=Dg`$ on this grid. Allow any four real numbers $`0\le u_i\le T`$ for $`0\le i\le3`$. From $`G`$ form $`F`$ by subtracting $`u_i`$ at $`i`$ and adding it at $`N-1-i`$. Our choice for $`Df`$ is
```math
u^*=(0,0,T,T).
```
All transfers balance. The short moves change a height in numerator units by at most $`2(629+315+869)=3626`$, inward from its original value of zero or $`D`$. Even adding $`T`$ in the same direction keeps the result in the box. Define
```math
R_F(q)=\sum_{i\in I,\,i+q\in I}F_i(D-F_{i+q}),
\qquad S=2D^2=33260168,
```
where $`I=\{0,\ldots,N-1\}`$ is the board. The overlap at shift $`q/2`$ is $`R_F(q)/S`$. It is affine between consecutive half-grid shifts, so it suffices to check the integer numerators.

We prove $`R_{Df}(q)\le Sm-155`$ for every signed lag whenever there are no five consecutive maxima. For the proof below assume $`m\ge4`$, hence $`N\ge16`$. If $`m\le3`$, [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2) gives $`n\le7`$ since $`m/n\ge\mu\gt0.379`$. The [checker](check_five_shift_condition.py) verifies the inequality directly for every balanced word with the stated ends and no five consecutive maxima through 16 cells. The [earlier short-word replay](plateau-exchanges.md#exact-replay-and-the-remaining-case) also gives ordinary exchanges in the small residual cases.

## Interior lags

Write the fine-grid kernel at offsets $`-3,\ldots,3`$ as
```math
H=(869,315,629,452,629,315,869).
```
With $`*`$ denoting convolution and $`X^\vee_i=X_{N-1-i}`$, the full-line extensions satisfy
```math
F=H*A+P+U^\vee,\qquad D\mathbf1_{[0,N)}-F=H*B+U+P^\vee,
```
where, at offsets $`-3,\ldots,3`$,
```math
\begin{aligned}
P&=(-869,-1184,-1813,1813-u_0,1184-u_1,869-u_2,-u_3),
\\ U&=(0,0,0,u_0,u_1,u_2,u_3).
\end{aligned}
```
Indeed the first three entries of $`P`$ remove the convolution outside the board. The next three restore the missing same-color neighbors before the transfer. The opposite end has the colors reversed.

For $`4\le q\le N-8`$ and sign $`\epsilon`$, write $`q=2k+\phi`$ with $`\phi=0,1`$. In $`R_F(q)`$ the terms $`U^\vee`$ in red and $`U`$ in blue cannot contribute. Their partners would be outside the board, and the two discarded terms cannot pair with one another. In $`R_F(-q)`$ put blue first at lag $`q`$ and discard the two $`P`$ corrections by the same argument. The retained corrections at opposite ends are at least $`N-7`$ apart. Thus we have a common convolution term and two linear boundary terms.

The convolution term is $`\sum_{j=-3}^4 w_{\phi,j}c_{\epsilon(k+j)}`$. For each offset $`s`$ of $`H*H`$, write $`s+\phi=2h+r`$ with $`r=0,1`$. Its weight contributes $`2-r`$ copies at $`h`$ and $`r`$ copies at $`h+1`$, since each original bit was repeated twice. The rows are
```math
\begin{aligned}
w_0&=(2057792,4114170,6241408,8433428,6241408,4114170,2057792,0),
\\ w_1&=(755161,3042528,5329722,7502673,7502673,5329722,3042528,755161).
\end{aligned}
```
Both sum to $`S`$. Every five successive entries in the list of deficits $`m-c_{\epsilon(k+j)}`$ include a positive integer, even across zero or beyond the board. For a lower bound on the loss from $`Sm`$, replace each positive deficit by one and minimize the dot product over the eight-bit masks hitting each of the four five-place windows.

For a left correction $`X`$, group the coefficients of $`H*X`$ by $`\lfloor(s+\phi)/2\rfloor`$ at offset $`s`$. Indeed $`\sum_i X_i(H*B)_{i+q}=\sum_s(H*X)_s B_{q+s}`$ by symmetry, and the repeated bits agree within a group. Each group contributes at most the positive part of its sum. Reflection gives the same bound for the right term, even if the original bits used by the two terms overlap. Use $`X=P`$ for positive shifts and $`X=U`$ for negative shifts.

| Phase | Least loss | Both positive-shift corrections at most | Both negative-shift corrections at most | Least slack |
| --- | ---: | ---: | ---: | ---: |
| 0 | 6171962 | 6171604 | 6084376 | 358 |
| 1 | 6084883 | 6084728 | 6084376 | 155 |

Here $`u=u^*`$. For example, the phase-one groups for $`P`$ are $`(-755161,-3797689,-755277,-765769,-48,3042364,-10608)`$. Only one sum is positive. For $`U`$ the bound is $`4TD`$ in both phases. This proves strict descent at all interior lags.

## The other lags work for every transfer

For $`q\gt N-8`$ there are at most seven pairs on either sign, so $`R_F(\pm q)\le7D^2`$. At $`0\le q\le3`$ first use $`G`$, with $`u=0`$. The convolution loss from $`c_0=0`$ alone is at least $`4w_{\phi,-k}`$. For positive shifts and zero, the same grouping with $`P`$ at $`u=0`$ gives at most 9755152 for phase zero and 10616254 for phase one. There is no product of the two end corrections. For negative shifts, the left term now pairs $`P_i`$ with $`(H*B)_{i-q}`$. The latter vanishes at indices at most zero because blue starts at index four or later. The only possible positive contribution has $`q=1,i=2`$, at most $`869^2`$ per end.

Changing a product of two factors in $`[0,D]`$ increases it by at most $`D`$ times the sum of their positive increments. At positive lag or zero only $`4-q`$ increased right red cells and $`4-q`$ increased left blue cells can participate. Add at most $`2(4-q)TD`$. At negative lags add at most $`8TD`$. In each case the total is smaller than $`4w_{\phi,-k}`$ by more than 155, as the checker verifies. This finishes the proof.

## An exact test for ordinary exchanges, with no run-length bound

Keep the solid opposite ends and $`m\ge4`$. For every interior lag the exact excess over the original peak in numerator units is
```math
E_{\epsilon q}(u)=R_G(\epsilon q)-Sm+
\sum_{i=0}^3u_i\big(G_{q+i}-G_{N-1-q-i}-\epsilon D\big).
```
No two changed cells pair at such lags. Subtracting the two products affected by each depth gives the formula. The preceding small- and large-lag bounds apply without any condition on $`K`$.

For nonincreasing $`u`$, take $`u_4=0`$ and add ordinary distances $`L-(i+1)/2`$ with weights $`(u_i-u_{i+1})/D`$ to the short move. Each such distance transfers one unit at the first $`i+1`$ depths before weighting. The allowed vectors are the convex hull of five prefixes $`p_h`$, equal to $`T`$ on the first $`h`$ depths and zero elsewhere, $`0\le h\le4`$. Form the matrix with rows indexed by signed interior lags and entries $`E_{\epsilon q}(p_h)`$.

Either a convex combination of its columns is strictly negative in every row, giving an ordinary exchange, or a probability distribution on **at most five signed interior lags** gives a nonnegative average in each column. Indeed, in the four-dimensional simplex intersect the strict row half-spaces with the simplex. If the intersection is empty, finite Helly gives at most five already inconsistent rows. The finite minimax theorem on those rows gives the distribution. The converse follows by averaging. This alternative concerns only the specified family of moves.

The same test covers arbitrary real additional distances in $`[L-2,L]`$ with total weight at most $`T/D`$. Such a mixture moves a nonincreasing amount at each depth. Average that amount separately in each half cell. At the interior half-grid lags the short profile is constant on every partner half cell, and two changed cells never pair. Thus these averages preserve all interior rows exactly. The resulting step profile passes the outer-lag bounds automatically. Conversely the five prefixes are allowed real-distance moves. This gives an exact feasibility test in this range, including for arbitrary nonnegative measures of distances under the weight cap.

If no five consecutive shifts maximize, an obstructing distribution must charge both signs. The zero prefix works on all negative rows and the full prefix on all positive rows, by comparison with $`u^*`$ and the signs of the coefficients. More precisely, if $`\beta_i`$ denotes the distributional average of the coefficient of $`u_i`$, then
```math
\beta_0+\beta_1\ge155/T,\qquad \beta_2+\beta_3\le-155/T.
```
Compare the full and empty prefixes respectively with the strictly improving vector $`u^*`$.

For the [54-cell example](end-depths.md) beginning `11001111`, the five column maxima are $`2265715,106791,-2057543,248536,2966587`$. The prefix of length two works although both extreme prefixes fail. The [52-cell control](clustered-shifts.md) already improves at the empty prefix.

## Two ordinary exchanges force gaps at the reflected shifts

Assume again that no five consecutive shifts maximize. For a four-member run at signed shifts $`\epsilon(r+j)`$, $`j=0,1,2,3`$, with $`r>0`$ and $`\epsilon=\pm1`$, call
```math
(m-c_{-\epsilon(r+j)})_{j=0}^3
```
its reflected gaps, in order of increasing magnitude. Orient the solid opposite ends as above.

**Corollary.** If no nonnegative distance combination improves the full peak, both of the following must occur.

- Some positive four-member run has reflected gaps at least $`(0,1,2,3)`$ or at least $`(3,4,3,2)`$ coordinatewise.
- Some negative four-member run has reflected gaps at least $`(2,1,0,0)`$ coordinatewise.

The previous reduction and the short-word replay let us assume solid opposite ends and $`m\ge4`$. Consider two ordinary moves with coefficients at distances $`1/2,1,3/2,L-2`$ respectively,
```math
(629,315,869,186)/4078,\qquad (9,5,11,3)/56.
```
In each case the last distance moves equal amounts at all four depths. Use the preceding proof with short numerators $`a',b',c'`$, common transfer $`t`$ and denominator $`d`$. In the kernel and end corrections replace $`869,1184,1813`$ by $`c',b'+c',a'+b'+c'`$ respectively, and form the kernel with central entry $`d-2(a'+b'+c')`$. The box, small-lag and large-lag estimates still hold, using $`c'`$ in place of 869 in the small negative-lag estimate. The checker verifies these inequalities.

| Denominator | Phase | Least loss | Positive bound | Negative bound | Masks | Mask and color pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4078 | 0 | 6171962 | 6661180 | 6068064 | 4 | 12 |
| 4078 | 1 | 6084883 | 6828922 | 6068064 | 3 | 18 |
| 56 | 0 | 1130 | 1126 | 1344 | 4 | 228 |
| 56 | 1 | 1127 | 1124 | 1344 | 7 | 351 |

The first move is strict on every negative lag. The second is strict on every positive lag. Thus failure of each requires an interior row of its other sign $`\epsilon`$. Write the magnitude as $`q=2k+\phi`$. The case $`k=2`$ is impossible since four times the weight of $`c_0`$ exceeds both bounds. For $`k\ge3`$ the seven cells from $`k-3`$ through $`k+3`$ are on the board.

Here are the finite details giving the last two columns. Retain the $`7+\phi`$ nonzero weights, at offsets starting at $`-3`$. A mask $`z`$ marks precisely the nonmaximizing knots by ones. Keep only masks that hit every window of five and whose dot product with the weights is at most the larger correction bound. Each retained mask has exactly one run of four zeros. Index the mask from zero and put $`s=k-3`$. For $`0\le i\le6`$, let
```math
\eta_i=a_{s+i}-a_{L-1-s-i}.
```
If $`v_i`$ are the seven grouped coefficients for the sign being tested, the two corrections sum **exactly** to $`\sum_i v_i(1-\epsilon\eta_i)`$. At positive lag the left correction sees the blue bit and the right correction sees the reflected red bit. Negative lag interchanges the colors. Keep the pair only if this sum reaches the mask loss. Enumerating all $`3^7`$ possible color differences for each mask gives the last column.

Finally $`c_j-c_{-j}`$ is the red mass in the first $`j`$ cells minus that in the last $`j`$. Hence $`\epsilon(c_{s+i}-c_{-s-i})`$ differs from $`h_i=\epsilon\sum_{j\lt i,\,j\ge0}\eta_j`$ by a constant. At the zero positions of the mask the former equals the reflected gap and is nonnegative. The gaps are therefore bounded below by
```math
h_i-\min_{j:z_j=0} h_j .
```
On the four-zero run these four bounds dominate the claimed vector alternatives in every retained pair. In the positive calculation every retained pair further satisfies $`\eta_0=\eta_1=\eta_2=\eta_3=1`$ and $`\eta_5=-1`$. These are finite integer comparisons in `check_gap_test`. Each missing pattern gives a specific improving ordinary move. The presence of both patterns would leave other moves to test.

For example, on the 54-cell word above the two positive runs have reflected gaps $`(1,0,0,1)`$ and $`(2,3,2,1)`$. Neither meets the positive requirement. This word passes the endpoint test and the earlier density tests.


## An endpoint-test example with a sharp threshold for real distances

Consider the word
```text
1110010000000111111000000100000001000100000000111111111111110100010000001111111111111111101111111110000001000011001000
```
It has $`n=59`$, $`m=29`$ and maximizing shifts
```math
-52,-51,-50,-48,-47,-46,-45,-43,\quad 10,11,14,16,17,18,19,21.
```
Maximizing pairs use 58 red and 59 blue endpoints, so $`29/58+29/59\lt1`$. Both four-member runs survive the reflected-gap conditions. The two ordinary moves in the corollary raise the peak by $`739912/33260168`$ and $`217/(2\cdot56^2)`$ respectively.

**Threshold.** Fix the short profile $`g`$ from the first construction. Allow any nonnegative combination of additional distances in $`[L-r,L]`$, at any feasible amplitude. For $`0\le r\le3`$, strict improvement over the original word is possible exactly when
```math
r>r_*=\frac{4271587866}{1441640663}=2.9630045\ldots .
```
Thus no mixture of the five prefixes works, even if the cap on the long weights is lifted. At $`r=3`$ the single additional weight $`124/4078`$ at $`L-3`$ gives a margin $`13388/33260168`$. With the short coefficients free, the much simpler move $`a+V_6/2`$ has peak $`107/4`$ uniquely at shift $`-42`$. This example distinguishes the families of moves. Its initial ratio already exceeds [Haugland's bound](https://arxiv.org/abs/1609.08000).

**Necessity.** Use half-cell coordinates for both depth and lag and the same numerator scale $`S`$ as above. The two end runs each have length three in original units. An additional distance $`L-z/2`$ with weight $`t/D`$ subtracts $`t`$ from the leftmost strip of length $`z`$ and adds it to the rightmost such strip in numerator units. For $`0\le z\le6`$ the changes are linear at signed fine lags $`35,-95`$ because no two transferred cells interact there. The excesses over $`Sm`$ for this move are
```math
3020644-tB(z),\qquad -6084883+8156tz,
```
where $`B(0)=0`$ and the slopes of $`B`$ on the six successive unit intervals are
```math
1738,\quad2368,\quad3626,\quad4530,\quad5788,\quad6418.
```
These entries come from the interior formula at the six depths. Sum the changes for a mixture, or integrate for a nonnegative measure. The average $`B(z)/z`$ is nondecreasing for $`z>0`$. Strict improvement on both rows therefore requires
```math
\frac{B(2r)}{2r}>\frac{3020644\cdot8156}{6084883}
```
for $`r>0`$, since each term in the mixture has $`z\le2r`$. The equality lies on the last segment at $`2r_*`$. The null distance transfer at $`r=0`$ cannot improve the positive row.

**Sufficiency.** Take $`z=5+x`$ with $`0\lt x\lt1`$ and $`t=6084883/(8156z)`$. At $`z=2r_*`$ the two displayed rows have zero excess. We verify strict slack everywhere else at the breakpoints. Here $`t\lt126`$ and the terminal cells have more than 126 units of transfer room. For absolute fine lags through six, the largest initial excess of $`G`$ plus $`12\cdot126D`$ is negative. This allowance bounds every increase, by integrating the positive increments of the two factors. For absolute lags at least $`N-12`$ there are at most twelve units of paired length.

For an integer $`6\le q\lt N-12`$ fix the sign $`\epsilon`$, put $`Y_q=R_G(\epsilon q)-Sm`$ and set $`v_i=G_{q+i}-G_{N-1-q-i}-\epsilon D`$ for $`0\le i\le5`$. At absolute fine lags $`q`$ and $`q+1-x`$ the respective excesses are
```math
\begin{aligned}
&Y_q+t(v_0+v_1+v_2+v_3+v_4+xv_5),
\\ &xY_q+(1-x)Y_{q+1}+t(xv_0+v_1+v_2+v_3+v_4+v_5).
\end{aligned}
```
Indeed the coefficient for fractional lag $`q+y`$ is the integral of the piecewise constant row over $`[y,y+5+x]`$, with one entry per unit. The only interior breakpoint is $`y=1-x`$. There is no interaction between two changes throughout this range. Of the 872 listed values the checker finds only the two specified equalities. All others are below $`-11581`$.

Increase $`z`$ slightly while keeping $`tz`$ constant. The positive row is now strict and the negative row remains at equality. Decrease $`t`$ slightly to make the latter strict as well. All other listed values remain strict by continuity, including those at moving breakpoints. Affine interpolation between successive breakpoints proves descent at every real shift. Such a choice is available for every $`r>r_*`$.


## Checks and scope

```sh
python3 -I -O -B check_five_shift_condition.py
python3 -I -O -B check_four_shift_condition.py
python3 -I -O -B check_plateau_exchanges.py
```

The new checker reuses the [clustered-shift calculation](check_clustered_shifts.py), independently groups the boundary coefficients and tests the exact overlap formula on 1,275 balanced words with the oriented ends through 16 cells and four larger examples. The eight-bit computation controls the interior at every length. The small-word check is needed only for $`m\le3`$.

The bounded December 23 priority check covered the sources above, the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/), [bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), the [previous audit](review.md), both permanent branches and [campaign history](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The [earlier exchange work](https://github.com/1337isnot1337/solved-conjectures/pull/1308) supplied the reduction and stencil method. The second-cell transfer, five-prefix test, reflected-gap conditions and sharp example are proposed here. The 118-cell example was found by simulated annealing subject to the two local lag patterns. Its proof uses only the displayed word and exact arithmetic. Independent mathematical review is pending. A nonnegative combination for every word, finite attainment with longer plateaus, and the exact value of $`\mu`$ remain open.
