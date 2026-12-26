# Two long exchanges on unequal red ends in Erdős #36

**Partial theorem. Independent mathematical review pending.** Suppose the two ends of a balanced binary word have the same color and their solid runs have different lengths. Call that color red and orient the word with the **shorter red run on the right**. At positive shifts we count a red cell followed by a blue cell.

**If all negative maxima are isolated, a nonnegative combination of ordinary distance exchanges strictly lowers the entire peak.** There is no restriction on the positive maxima, even on shifts where the one-cell exchange raises the peak. The result does not require a rank test, a preliminary move or an uncovered cell. A color condition below also allows arbitrarily long ties on the negative side.

The [two-sign theorem](both-signs.md) already excludes finite attainment for isolated maxima on one sign by a position-dependent move. Its implementation by ordinary exchanges has a span condition. The [cyclic construction](cyclic-propagation.md) gives ordinary exchanges with different end colors. Here we treat matching end colors and use two distances near the separation of the first red and the last blue. In particular we can control the real intervals even when the [reflected moves](reflected-turns.md) have no known representation in the distance span. We leave general ordinary descent, finite attainment and the exact constant open.

## Orientation and the negative intervals

Number the $`L=2n`$ cells from zero through $`e=L-1`$. Write $`a,b`$ for the red and blue indicators of mass $`n`$ each, extended by zero. Set
```math
 [x,y]_j=\sum_i x_i y_{i+j},\qquad C(j)=[a,b]_j,\qquad m=\max C,\qquad K=\{j:C(j)=m\}.
```
Elements of $`K`$ are contacts. Put $`h=\min\{i:b_{e-i}=1\}`$ and $`w=\min\{i:b_i=1\}`$. Assume $`1\le h\lt w`$.

**Theorem.** For each maximal run $`-u,\ldots,-l`$ in $`K`$ with $`1\le l\lt u`$, assume
```math
 \begin{gathered}
 a_i=0,\qquad b_{e-h-i}=0 \qquad(l\le i\le u),
 \\
 b_{e-l},b_{e-l-1},\ldots,b_{e-u}\quad\text{are nonincreasing}.
 \end{gathered}
 \tag{1}
```
There is no test on isolated negative contacts or on any positive contacts. Then ordinary exchanges on the quarter-cell grid give a balanced profile in the unit box with peak below $`m`$ in original units. The weights can be arbitrarily small.

An ordinary column $`V_s`$ adds $`a_t-a_i`$ at each $`i`$ for each on-board neighbor $`t=i\pm s`$. It preserves mass. We take nonnegative combinations of the original columns. A balanced change $`x`$ gives the exact overlap change
```math
 B_x(j)-[x,x]_j,\qquad B_x(j)=[x,b]_j-[a,x]_j.
```
The overlaps of step profiles interpolate affinely between grid knots. Strict descent therefore excludes attainment of the limiting ratio by the original word via the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## The exchanges

First replace each cell by four equal copies. Use the same letters in fine units, so $`L,n,h,w,m`$ are multiplied by four and $`e=L-1`$ is recomputed. Contact runs stretch by a factor of four in width. There are no additional contacts off those runs by interpolation. Condition (1) persists, including the value at the last knot. Now $`h\ge4`$, $`w\ge h+4`$, $`m\ge4`$ and the two rightmost blue cells are consecutive.

Let $`d=e-h`$ be the last blue index. Use the cyclic second differences $`U_s=V_s+V_{L-s}`$ and the two transfers
```math
 T_0=\mathbf e_d-\mathbf e_0=V_d,\qquad
 T_1=\mathbf e_{d-1}-\mathbf e_1=V_{d-1}-V_d .
```
Indeed at distances $`d,d-1`$ no blue-to-red pair is possible since the first blue is at $`w`$. The red-to-blue pairs give the stated sums. Since the ends agree, $`U_1=V_1`$.

The radius of a contact is the largest integer $`v`$ with all knots from $`k-v`$ to $`k+v`$ in $`K`$. Take $`r`$ one more than the largest radius. Since zero and $`\pm L`$ are inactive, $`r\le n`$. Put
```math
 W=3U_1+4T_0,\qquad
 x(t)=t^2W+t^3T_1+\sum_{s=2}^r t^{6s-4}U_s .
 \tag{2}
```
The two long weights are $`4t^2-t^3`$ and $`t^3`$. All other weights are nonnegative and repeated distances add. For small positive $`t`$ the total neighbor weight at each cell is at most one, giving the box. The construction uses the distances divided by four in the original units.

## The order of the coefficients

Write $`Q(x,y)=[x,y]+[y,x]`$. We say a knot survives a degree when all changes through that degree are zero. We prove that the first nonzero coefficient at each contact is negative.

At stage one use the slopes of $`W`$ and $`T_1`$ in that order. At each subsequent stage $`s=2,\ldots,r`$ the following coefficients occur in order.

1. At degree $`6s-8`$ take the negative products of columns with indices $`p+q=s`$, counting $`W`$ as column one. Thus at stage two the coefficient is $`-[W,W]`$.
2. At degree $`6s-7`$ take $`-Q(T_1,U_{s-1})`$, with $`W`$ replacing $`U_1`$ at stage two.
3. At degree $`6s-4`$ take the slope of $`U_s`$.

The square of $`T_1`$ at degree six and all products of $`T_0,T_1`$ can be omitted after stage one on the survivors below. They have magnitudes among $`0,1,d-2,d-1,d`$. The survivors have magnitude at least two. Positive contacts have magnitude at most $`d-m+1`$ since there must be $`m`$ possible blue destinations ending at $`d`$. Negative ones satisfy the stronger bound $`e-w-m+1`$.

## Identities for the cyclic columns

When computing at a negative lag reverse the board and the vectors, and use the positive magnitude $`j`$. In this orientation put $`P_i=b_i`$, $`R_i=a_{e-i}`$. All $`a,b,C`$ in the following identities use this orientation. Set $`g_s=2m-C(j-s)-C(j+s)`$. For $`s\le j,L-j`$ the [cyclic boundary formula](monotone-runs.md#two-boundary-formulas) reads
```math
 \begin{aligned}
 B_{U_s}(j)={}&-2g_s+\sum_{i=0}^{s-1}
 (a_{e-i}P_{j+s-1-i}-a_iP_{j-s+i})
 \\ &+\sum_{i=0}^{s-1}(b_iR_{j+s-1-i}-b_{e-i}R_{j-s+i}).
 \end{aligned}
 \tag{3}
```
In particular the unit slope is $`-2g_1+P_j-P_{j-1}`$.

For $`p+q=s`$ write $`\Delta_p f(i)=f(i-p)+f(i+p)-2f(i)`$. At the same lags, with $`A=[b,b]`$, use
```math
 \begin{aligned}
 -[U_p,U_q]_j={}&-\Delta_p\Delta_q A(j)
 \\ &+\sum_{i=0}^{p-1}\big(b_i\Delta_q P(j-p+i)
                   -b_{e-i}\Delta_q P(j+p-1-i)\big)
 \\ &+\sum_{i=0}^{q-1}\big(b_i\Delta_p R(j+q-1-i)
                   -b_{e-i}\Delta_p R(j-q+i)\big).
 \end{aligned}
 \tag{4}
```
Indeed $`U_p=-\Delta_p b+E_p`$ on the full line. At left depths $`i-p,p-1-i`$ the errors are $`b_i,-b_{e-i}`$ for $`0\le i\lt p`$. The first removes an exterior copy and the second wraps the blue from the opposite end. At right depths interchange the two end strings. The two errors do not meet at this lag, since same-end pairs have separation at most $`s-1`$ and opposite-end pairs have separation at least $`L-s+1`$. The left error in the first column and right error in the second give exactly the two sums in (4), using $`b_{e-i}=1-R_i`$ on the board.

If the radius is at least $`s-1`$ and $`P`$ is constant from $`j-s+1`$ through $`j+s-2`$, the first sum in (4) is zero. Both blue end depths are at least four. Also
```math
 -\Delta_p\Delta_q A(j)=-g_s+P_{j+s-1}-P_{j-s}.
 \tag{5}
```
In fact $`A(x)=\sum_{i\ge x}b_i-C(x)`$ for $`x\ge0`$. It is affine on the inner window, and the two outer samples give (5).

## Positive contacts

Here $`P_i=b_i`$ and $`R_i=a_{e-i}`$ in the original orientation. At a positive contact
```math
 B_W(j)=-6g_1-3P_{j-1}-P_j-4R_{j+h}.
```
Indeed $`B_{T_0}(j)=-P_j-R_{j+h}`$ since all cells after the last blue are red. A survivor has radius at least one and all three displayed symbols zero, so $`j\ge2`$. Now $`B_{T_1}(j)=-P_{j+1}-R_{j+h+1}`$.

We prove that after stage $`v\ge1`$ every survivor has radius at least $`v`$ and
```math
 \begin{gathered}
 P_i=0\quad(j-v\le i\le j+v),
 \\
 R_i=0\quad(j+h-v+1\le i\le j+h+v),
 \\
 R_{j+h-v}=0\quad\text{also if }v>h.
 \end{gathered}
 \tag{6}
```
Stage one was just proved. The extra entry in the last line is important when a cyclic difference reaches past the red strip.

Suppose (6) holds at $`v=s-1`$. Consider first the ordinary products (4). The remaining sum with $`R`$ has the following signs.

* For $`b_i=1`$ in that sum, $`i\ge w`$ and $`q>w`$. All three indices of $`\Delta_p R(j+q-1-i)`$ lie between $`j+h-s+1`$ and $`j+h+s-1`$. For the lower bound use $`q-1-i\ge0`$ and $`p=s-q`$. The extra entry in (6) is available and the term vanishes.
* For $`b_{e-i}=1`$ we have $`q>i\ge h`$. The center $`j-q+i`$ is between $`j+h-s+1`$ and $`j-1`$. Its value is zero, again using the extra entry since $`s-1\ge q>h`$. Hence the second difference is nonnegative and occurs with a minus sign.

Thus every ordinary product in the change is at most $`-g_s-P_{j-s}`$ by (5). Here and below the bound is per ordered product before its positive multiplier.

For the terms with a transfer we use, for $`c=0,1`$ and $`p=s-1`$,
```math
 Q(T_c,U_p)(j)=P_{j+c-p}+P_{j+c+p}
                   +R_{j+h+c-p}+R_{j+h+c+p}.
 \tag{7}
```
Use $`c=0`$ at the first product degree, and $`c=1`$ only after $`g_s=0`$. In the first case $`j\ge s`$, in the second $`j\ge s+1`$. The corresponding far indices are on the board because $`j+p+c`$ is a contact and contacts are bounded above by $`d-m+1`$. The terms in $`Q`$ are
```math
 -U_p(j+c)+U_p(d-c-j)+U_p(d-c+j).
```
The first two centers are red and blue respectively by (6), so they give (7). The last is zero if off the board. Otherwise its right depth is $`h+c-j`$ and even after adding $`p`$ this is at most $`h-1`$. A neighbor wrapping through the end stays in the longer red run. This proves the identity including shifts shorter than the end length.

The first product degree therefore forces $`g_s=P_{j-s}=0`$ and $`R_{j+h-s+1}=0`$ on survival, using (7) with $`c=0`$. The second product degree forces $`P_{j+s}=R_{j+h+s}=0`$ by (7) with $`c=1`$. At stage two the positive multipliers from $`W`$ give the same implications.

Finally in (3) all $`P`$ terms are zero. Any addition with $`b_i=1`$ has $`i\ge w`$, so its $`R`$ sample lies in the vanishing interval already obtained. All subtractions are nonpositive. If $`s>h`$, the subtraction for $`i=h`$ forces the last entry in (6) at $`v=s`$. This completes the induction on the positive side.

## Negative contacts

For any negative contact the slope of $`T_0`$ is at most two. An isolated maximum has $`g_1\ge2`$, so the slope of $`W`$ is at most $`3(-4+1)+8=-1`$. This finishes the isolated case, with no colors to check.

For a remaining negative run use the reversed orientation of (3) and original lengths $`h,w`$. Put $`j=|k|`$. On the run $`[l,u]`$ condition (1) reads
```math
 R_i=P_{i+h}=0\quad(l\le i\le u),\qquad
 P_l\ge P_{l+1}\ge\cdots\ge P_u.
```
In particular $`l\ge w`$ by the original left red strip. The slope of $`T_0`$ is $`R_j+P_{j+h}=0`$, and $`W`$ strictly lowers the ends of the run. For interior contacts the slope is nonpositive, with equality only for $`P_{j-1}=P_j`$. The slope of $`T_1`$ there is $`R_{j+1}+P_{j+h+1}=0`$.

Inductively suppose the radius is at least $`s-1`$ and $`P`$ is constant on $`[j-s+1,j+s-2]`$. In (4) the $`R`$ samples are in the run so the second sum vanishes as well. In the first product degree the transfer product with $`T_0`$ vanishes. In the original orientation the two cells sampled by the cyclic column are $`j`$ and $`d-j`$. They and their neighbors at distance $`s-1`$ have constant respective colors by (1), and $`d+j`$ lies off the board.

Consequently each ordinary product gives (5). With no exit this is nonpositive and equality extends the constant string. An outer exit at $`j+s`$ is strict by monotonicity through $`u`$ if there is no inner exit, and by $`g_s\ge2`$ otherwise. With only an inner exit the value is at most zero. Thus any survivor still has $`j+s\le u`$. The product with $`T_1`$ now vanishes too. The corresponding centers are $`j+1,d-j-1`$, and $`[j+1-(s-1),j+1+(s-1)]`$ is contained in the run. The unused term at $`d-1+j`$ is off the board.

If $`s\le h`$, both end strips are red through length $`s`$ and (3) becomes $`-2g_s+P_{j+s-1}-P_{j-s}`$ by inner constancy. This strictly lowers any remaining exit. If $`s>h`$, the string through $`j+s-1`$ starting at $`j-s+1`$ is already zero. Indeed the old constant window reaches $`j+h`$ when $`s\ge h+2`$ and the new outer symbol is then zero by monotonicity. For $`s=h+1`$, the old window contains $`(j-1)+h`$, also zero by (1). Thus (3) is nonpositive and strictly negative at an exit, since the $`R`$ samples are all in the run. This completes the induction.

No contact can have radius $`r`$. Every first nonzero coefficient is negative and the finitely many noncontacts retain slack at small positive $`t`$. This proves the theorem.

## Exact checks and scope

Run `python3 -I -O -B check_two_long_exchanges.py` here. The [checker](check_two_long_exchanges.py) expands (2) by direct correlation, separately checks (4) at 39,128 choices of word, orientation, lag and ordered pair of distances through 14 cells, and verifies the actual nonnegative weights in three examples. It uses $`t=1/8`$ and truncates after the largest first nonzero degree among contacts. Truncation preserves the argument since the coefficient at any earlier degree is unchanged.

* `1111100000000011110001100111` has peak seven at $`-9,-8,-7,-3,3,\ldots,9`$. The unit slope is positive at five. Without the cubic term, at fine shift 18 the first change would be $`+2t^{10}`$. With the second transfer it is $`-3t^5`$.
* `1111001101010000001101` has eleven consecutive positive maxima and the sole negative maximum at $`-1`$. The one-cell exchange has positive slope at four, eight and ten.
* `110011111100000000111001` reaches degree 41 at fine shift 32. The leading coefficient is minus one. The larger trial $`t=1/4`$ failed the full peak comparison for this example, illustrating the small-parameter qualification.

Every cell of each example belongs to a maximizing pair. On the 4,653 qualifying oriented words through 18 cells the checker verifies all 18,323 leading decreases on the refined grids. There are 1,554 words with consecutive maxima, including 559 with all cells covered and eleven with ties on both signs. The one-cell exchange raises a maximum to first order on 336 words.

**Comparison.** The [campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) check covered both permanent branches, the open reviews, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). The [individual end transfers](end-depths.md#end-strips-with-unequal-extreme-displacements) and the [cyclic columns](cyclic-propagation.md) were available. The new steps are the timing of the second transfer and the two different vanishing windows in (6). We found no matching ordinary exchange theorem in this bounded comparison. The result does not give a new numerical bound for the minimum overlap.
