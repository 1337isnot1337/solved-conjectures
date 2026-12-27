# Why the successive tests cannot stall after a weak one-cell exchange

**Partial theorem for Erdős #36. Independent mathematical review pending.** Suppose that exchanging at distance one has nonpositive first variation at every maximum. Then the [successive tests](successive-moves.md#the-successive-tests) on the whole board always succeed. In fact one can use the distances $`1,2,3,\ldots`$ in order without optimizing the directions. There is no restriction on the length or pairing of the maximizing intervals, the end colors, the distance ranks or the peak ratio in this statement about the tests.

The distinction between the tests and the resulting exchanges matters.

* At the original **integer shifts**, a sufficient condition for actual ordinary exchanges is full rank of the odd distance directions. We give a weaker condition requiring a vector only at rounds that use a same-color pair. For arbitrary balanced profile changes the integer conclusion needs no rank hypothesis.
* For the **full real peak**, we also give an interval condition. The 24-cell example passes with both distance ranks deficient. A separate construction on 20 cells works even when two interval rows vanish on all cells reached by distance one. Both words pass the endpoint test.

The previous successive argument gave a test that could in principle stop with a nonempty set of maxima. The new point is that on such a set the first nearby **pair of color changes** forces the next ordinary column to have the required sign. This works even if that column raises a maximum already removed.

## Setting and the algorithm

On $`L=2n`$ cells numbered from zero let $`a,b`$ be the red and blue indicators of mass $`n`$ each, extended by zero. Write
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad
 m=\max C,\qquad K=\{k:C(k)=m\}.
```
Adding $`v`$ to red changes overlap by $`B_v(k)-A_v(k)`$, where
```math
 B_v(k)=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k.
```
The step profiles interpolate overlaps linearly between integer shifts. A balanced box-valued profile of smaller **real** peak rules out finite attainment at this word by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For signed distances set $`F_s(i)=a_{i+s}-a_i`$ if both indices are on the board and zero otherwise. For $`1\le s\lt L`$ put
```math
 V_s=F_s+F_{-s},\qquad D_s=F_s-F_{-s},\qquad
 M_s=\bigcup_{h=1}^s \{i: V_h(i)\ne0\}.
```
Thus $`M_s`$ consists of cells within distance $`s`$ of the other color. All $`V_s`$ point inward and have sum zero. An ordinary exchange adds a nonnegative combination of the distance directions to the original word and respects the final box. Real distances use the same on-board formula.

**Hypothesis and rule.** Suppose
```math
 B_{V_1}(k)\le0\qquad(k\in K).
 \tag{1}
```
Start with $`K_0=K`$. At round $`s`$ delete from $`K_{s-1}`$ all shifts with strictly negative $`B_{V_s}`$. Also delete every shift $`k`$ for which $`M_s`$ contains two cells of the same color at distance $`|k|`$. Denote the result by $`K_s`$.

**Claim.** The slope $`B_{V_s}`$ is nonpositive everywhere on $`K_{s-1}`$. A shift $`k`$ disappears by its first distance to the complement of $`K`$, namely
```math
 R(k)=\min\{h\ge1:k-h\notin K\ \text{or}\ k+h\notin K\}.
```
In particular $`R(k)\le\min(|k|,L-|k|)`$. The unit test (1) is automatic with opposite end colors and paired maximizing intervals, by the [one-step boundary formula](reflected-end-strips.md#the-first-distance-that-reaches-outside-a-run). Isolated maxima may be unpaired.

## Proof by jump distances

Write $`J_i=a_i-a_{i-1}`$ for $`1\le i\lt L`$ and zero elsewhere. Thus only interior jumps are counted. Set
```math
 T_j=[J,J]_j,\qquad E_s(k)=2m-C(k-s)-C(k+s)\quad(k\in K).
```
For $`s\le \min(|k|,L-|k|)`$ the [forward identity](forward-exchanges.md#a-simultaneous-correction-on-every-word) gives
```math
 B_{V_s}(k)=A_{F_s}(k)-E_s(k).
 \tag{2}
```
The two exterior strips in that identity have zero product at these separations. In particular $`F_1(i)=J_{i+1}`$ on the board, and (1) is exactly
```math
 T_{|k|}\le E_1(k)\qquad (k\in K).
 \tag{3}
```

The first round has the required sign. Whenever a shift survives a round within the range of (2), the slope is zero and every product in $`A_{F_s}(k)`$ is nonpositive. Indeed a positive product would need a same-color pair in $`M_s`$. Thus (2) forces $`E_s(k)=0`$ and both neighbors at distance $`s`$ are contacts. Inductively, for $`k\in K_r`$ all shifts from $`k-r`$ to $`k+r`$ are contacts, and (2) is available at $`s=r+1`$. This also proves the exit bound once the sign at each step is known.

Fix such a survivor with $`r\ge1`$, and put $`j=|k|`$. We prove the following restrictions on two internal jumps at $`t,u`$ with $`t\lt u`$.

1. No pair has $`|u-t-j|\lt r`$.
2. At $`|u-t-j|=r`$ every pair has equal jump signs.

At separation $`j`$ no pair with equal signs is possible. Their two post-jump cells would have the same color in $`M_1`$. Also $`T_j=0`$ by the first round and (2), so no pair of opposite signs occurs either.

Proceed outwards to $`h=1,\ldots,r`$. Assume no jump separation differs from $`j`$ by less than $`h`$. A pair at $`u-t=j+h`$ of opposite signs would give a same-color pair at cells $`t,u-h`$. Indeed no jump occurs from $`u-h`$ through $`u-1`$ by the induction hypothesis, so the second cell has the pre-jump color at $`u`$. Both cells are in $`M_h`$.

For $`u-t=j-h`$ take $`i=\max(0,t-h)`$ and $`i+j`$. They are on the board, with $`t-h\le i\lt t`$ and $`u\le i+j\lt u+h`$. No jump occurs strictly after $`i`$ and before $`t`$, nor strictly after $`u`$ through $`i+j`$, since either jump would give a closer separation. Hence opposite signs again give a same-color pair in $`M_h`$. Both contradictions use $`M_h\subseteq M_r`$.

Thus at this step $`T_{j-h},T_{j+h}`$ count pairs without cancellation. For $`h\lt r`$ the two shifts $`k\pm h`$ are interior contacts. Their unit losses vanish, so (3) excludes all these pairs. This proves both restrictions. At the last step (3) gives
```math
 T_{j-r}+T_{j+r}
 \le E_1(k-r)+E_1(k+r)=E_{r+1}(k).
 \tag{4}
```

Finally $`F_{r+1}(i)`$ is the sum of the jumps from $`i+1`$ through $`i+r+1`$ when that window fits. Expand its autocorrelation at separation $`j`$. All pair separations differ from $`j`$ by at most $`r`$. Only the two extremes are possible, with positive product, and an extreme pair fixes the starting position uniquely. Some windows may be lost at the boundary. Consequently
```math
 0\le A_{F_{r+1}}(k)\le T_{j-r}+T_{j+r}\le E_{r+1}(k).
```
Equation (2) proves the required sign. In particular a positive count at an extreme is harmless when the neighboring shift has enough loss.

The [successive linear tests](successive-moves.md#the-successive-tests) allow any inward combination with weak slopes at the surviving shifts. At round $`s`$ one may sum all columns through $`s`$, since each earlier one has zero slope on $`K_{s-1}`$. This reaches all of $`M_s`$. Optimizing the tests can only remove more shifts, by induction on the rounds. This proves the claim on the whole board.

## When the tests give ordinary exchanges

Write $`S=\mathop{\mathrm{span}}\{V_s\}`$, $`O=\mathop{\mathrm{span}}\{D_s\}`$, and $`\sigma=b-a`$. Products with $`\sigma`$ are coordinatewise. In a round let $`Z_s`$ consist of shifts in $`K_{s-1}`$ with zero slope at that round. The shifts removed by a pair alone form $`P_s=Z_s\setminus K_s`$.

**A linear condition for integer shifts.** In each round with $`P_s\ne\varnothing`$, suppose there is an inward vector
```math
 x\in S,\qquad \sigma x\in O,\qquad
 x_i=0\ (i\notin M_s),\qquad \sigma_i x_i>0\ (i\in M_s).
 \tag{5}
```
No slope constraints are imposed on $`x`$. If $`O`$ has rank $`L-1`$ then $`O=\sigma^\perp`$, as each unlike pair contributes equal values at its two ends to an odd column. Take $`x=\sum_{h\le s}V_h`$ in that case. This choice also works if $`\sigma S\subseteq O`$.

Then ordinary exchanges strictly lower the maximum over the original integer shifts. The changes can be arbitrarily small in height up to complementation. More generally in place of (5) allow finitely many pairs $`(x,y)\in S\times O`$ supported in $`M_s`$ with $`x\pm y`$ inward, such that
```math
 \sum_{(x,y)} \big(A_x(k)+A_y(k)\big)\ge0\quad(k\in Z_s),
 \qquad\text{strictly for }k\in P_s .
 \tag{6}
```
Indeed (5) gives (6) with $`y=\sigma x`$, since unlike colors cancel and like colors contribute twice their product.

**Proof.** Use the [integer alternative (7)](successive-moves.md#an-exact-alternative-at-arbitrary-distance-ranks). If arbitrarily small changes are impossible there is a probability $`\lambda`$ on $`K`$ with
```math
 \sum_k \lambda_k B_x(k)\ge0,\qquad
 \sum_k \lambda_k B_x(k)=0\quad\Longrightarrow\quad
 \sum_k \lambda_k\big(A_x(k)+A_y(k)\big)\le0
```
for every pair in the two spans with $`x\pm y`$ inward. The unit cap is harmless by rescaling.

Inductively suppose the support lies in $`K_{s-1}`$. Testing $`(V_s,0)`$ forces the support into $`Z_s`$ by the sign theorem. Now the linear functional vanishes on every member of $`S`$ supported on $`M_s`$. Indeed $`\sum_{h\le s} V_h`$ is strictly inward there and has zero weighted slope, so it allows small perturbations of either sign. Applying the quadratic inequalities to (6) excludes $`P_s`$ from the support. No probability can survive all rounds.

Even without (5) or (6), one can lower all original integer shifts simultaneously by a balanced change of the profile. Use the mean $`d=\sum_{s=1}^{L-1}t^{3^s}V_s`$ and changes $`d-\sigma d,d+\sigma d`$ on the two half cells. On each half only one color moves. The integer autocorrelations are nonnegative and a same-color pair removed in round $`s`$ gives a positive term of degree at most $`2\cdot3^s`$, before any later slopes. This is the [color separation argument](successive-moves.md#realizing-a-successful-list). With $`\sigma S\subseteq O`$ it also gives ordinary exchanges directly. Controlling intermediate shifts still matters.

### Full real peak

Under (1) and (5) or (6), it now suffices to verify the [interval condition (8)](successive-moves.md#a-sufficient-interval-condition-for-the-same-alternative). Here is one entirely linear version. Take $`d\in S`$ inward with $`\sigma d\in O`$ and $`B_d\le0`$ on $`K`$. Put $`Z=\{k\in K:B_d(k)=0\}`$. Find $`u\in O`$ supported on the nonzero cells of $`d`$ such that $`\sigma u\in S`$ and
```math
 H_k\cdot u\lt0\quad(k,k+1\in Z),\qquad
 H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
 \tag{7}
```
The support condition can be imposed by $`|u_i|\le \sigma_i d_i`$ after scaling. To obtain a single linear program, replace the strict edge constraints by $`B_d(k)+B_d(k+1)+H_k\cdot u\le-1`$ on every maximizing edge. Shrinking $`u`$ first, then scaling both vectors up, gives these inequalities. Conversely they imply (7).

For the interval condition use the two equally likely pairs
```math
 (x,y)=(d\pm\sigma u,\ u\pm\sigma d)
```
with corresponding signs. Their means are $`d,u`$, they have $`y=\pm\sigma x`$, and $`x`$ is inward. Thus each aligned quadratic is nonnegative. A common rescaling fits the unit cap. The cited interval argument uses these means to control the interiors while mixing in the integer improvement. It gives a single ordinary combination lowering the real peak, including when no strictly inward weak mean is known.

For a general balanced change of the profile, the same sufficient test works with $`S`$ replaced throughout by the space of balanced vectors and $`O`$ by $`\sigma^\perp`$. Indeed (5) then holds, and the [construction using separated colors](successive-moves.md#controlling-the-intervals) uses the span conditions only to implement the resulting profile by distances. In this version $`u`$ must still satisfy $`\sigma\cdot u=0`$.

## Examples with every cell covered by a maximizing pair

Both examples have $`\sigma V_1\notin O`$, so the earlier global inclusion fails. All indices here start at zero.

### Three rounds on 24 cells

For `111111110101100100000000` both ranks are 22. The maximum eight occurs at shifts
```math
 7,8,10,11,12,13,14,16 .
```
Round one removes $`7,10,14,16`$ by slope and $`8`$ by a same-color pair. Round two removes $`11,13`$ by slope. Round three removes $`12`$ by slope. Thus (5) is needed just at round one. The following vectors are supported on $`M_1`$, cells 7 through 16, with displayed values in that order.
```math
\begin{aligned}
 d&=(-1,3,-6,5,-1,-1,1,2,-5,3),
 \\ u&=(1,1,-1,0,0,1,1,0,1,0).
\end{aligned}
```
Take $`x=d`$ in (5). The slopes of $`d`$ in order are $`(-8,0,-4,0,0,0,-4,-4)`$. On the two remaining edges $`H_{11}\cdot u=H_{12}\cdot u=-1`$. The [checker](check_jump_distances.py) verifies all four span memberships by rational elimination. It also verifies a direct ordinary combination, by taking the complement after using $`t(d-u),t(d+u)`$ on the two halves and adding $`t^2(4V_2+V_3)`$ on both, with $`t=1/1024`$.

### A cubic decrease through two flat intervals

For `10000001111101111000` the ranks of $`S,O`$ are 17 and 18. The maximum five occurs at $`-10,\ldots,-4`$ and $`3,4`$. Round one removes $`-10,-4,3,4`$ by slope and $`-9,-7,-6,-5`$ by pairs. This leaves $`-8`$, removed by a pair in round two. The slopes of $`V_2`$ are **positive** at $`-7,-6`$.

Here $`H_{-9},H_{-8}`$ vanish on all of $`M_1`$. Thus no odd correction supported there satisfies (7) with $`d=V_1`$. We give a direct path. Take $`u`$ zero off $`M_1`$, with values
```math
\begin{array}{c|rrrrrrrrr}
 i&0&1&6&7&11&12&13&16&17
 \\ u_i&0&1&1&0&0&1&1&1&-1
\end{array}
```
and use the following two halves of the change in each cell, in order.
```math
 t(2V_1-u)+t^2V_2,\qquad t(2V_1+u)+t^2V_2.
 \tag{8}
```
The first terms point inward and $`u\in O`$. On the grid of 40 half cells, counting in half-cell units, the only maximizing lags with zero first coefficient give the following leading changes.

| Lag in original cells | Leading term in half-cell counts |
| ---: | ---: |
| $`-9`$ | $`-12t^2`$ |
| $`-8.5`$ | $`-8t^2`$ |
| $`-8`$ | $`-4t^3`$ |
| $`-7.5`$ | $`-2t^2`$ |
| $`-7`$ | $`-4t^3`$ |
| $`-6`$ | $`-12t^3`$ |
| $`-5`$ | $`-12t^2`$ |

At $`-7,-6`$ the positive linear contribution of the second column cancels against the autocorrelation of the first term. At $`-8`$ both vanish separately. The mixed product gives the strict cubic changes. All other maximizing half-grid lags drop to first order. Interpolation then handles every real shift.

The checker expands the two coefficients of (8) in half-grid distance columns. Subtracting the resulting weights from $`1/20`$ at each positive half-grid distance implements the complement. At $`t=1/512`$ all the ordinary weights are nonnegative and the full peak is exactly $`5-2^{-26}`$ in original units. These examples test the mechanism and lie above known upper bounds for the minimum constant.

## Checks, comparison and scope

From this directory run

```sh
python3 -I -O -B check_jump_distances.py
```

Of 33,098 balanced words through 18 cells keeping one per color swap, 31,542 pass (1). The checker verifies the distance argument at 67,474 visits to a surviving shift. It needs more than one round on 64 words and at most three rounds in this sample. These counts concern the elimination rule. Only the two worked examples are replayed through all the real-peak and ordinary-weight checks here.

The [successive tests](successive-moves.md) and [forward identity](forward-exchanges.md) are earlier work on [the same campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The [half-cell test](half-cell-range.md) also used $`T`$ at adjacent shifts. The present argument uses missing same-color pairs to control the **first possible separation of two jumps**, which certifies the next slope throughout the iteration. The bounded comparison included both permanent branches and open reviews, the sources above, [Fang's fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1), [Ercan's jump repair in section 6](https://hexagonmath.org/pdf/2612.07534v1#page=11) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching theorem there.

The algorithm can fail its initial hypothesis, and the additional span and interval conditions are sufficient only. The existence of improving ordinary exchanges on every word, general finite attainment and the exact constant remain open.
