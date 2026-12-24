# A finite extremizer would need four consecutive maximizing shifts

Let $`L=2n`$, let $`a_i`$ be the red indicator of a balanced binary word on $`0,\ldots,L-1`$, and let $`b_i=1-a_i`$ on the board. Extend both by zero. Write $`c_k=\sum_i a_i b_{i+k}`$, $`m=\max_k c_k`$, and $`K=\{k:c_k=m\}`$. The peak overlap of a grid profile is the maximum at its integer shifts, by affine interpolation. A balanced fractional competitor with peak below $`m`$ excludes finite attainment of the limiting ratio $`\mu`$ by the continuous characterization. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Theorem 1.** If $`K`$ contains no four consecutive integers, the single simultaneous perturbation
```math
a+\tfrac13 V_1+\tfrac1{12}V_{L-1}
```
has peak at most $`m-1/18`$. Thus every finite partition attaining $`\mu`$ would have at least four consecutive maximizing signed differences. With matching end colors $`V_{L-1}=0`$ and the peak is at most $`m-1/9`$. These statements allow any number of runs of one, two or three maximizing shifts, on either side of zero. If the run lengths of the original coloring have a common divisor $`d`$, the theorem on the word with each run divided by $`d`$ requires a maximizing interval of length at least $`3d`$ in original cell units.

**Theorem 2.** Suppose no five consecutive shifts maximize the counts. Explicit exchanges lower the peak unless **all three** of the following conditions hold.

- Four consecutive positive shifts maximize, and four consecutive negative shifts maximize.
- The two ends have opposite colors.
- The first two cells agree in color, and the last two cells agree in color.

**One-sided bound.** With opposite end colors, orient the board from the red end toward the blue end. If there is no triple of consecutive maximizing positive shifts in this orientation, $`\mu\le18m/(18n+1)\lt m/n`$. The maximizing runs on the negative side can be arbitrarily long. All three results await independent mathematical review.

## Proof of the three-shift exclusion

For a positive integer $`s`$ let $`V_s(i)=\sum_{j=i\pm s,\,0\le j\lt L}(a_j-a_i)`$. It preserves red mass by pairing the two ends of each exchange. Put $`g=a+V_1/3`$. Its interior heights are averages of three consecutive bits. At an endpoint the missing neighbor is replaced by the endpoint itself. The additional move at $`L-1`$ exchanges the two endpoint colors. They each retain at least two thirds of their original color in $`g`$, so the stated amplitude preserves the box.

For $`1\le k\le L-2`$, direct expansion gives
```math
\begin{aligned}
9 C_g(k)={}&c_{k-2}+2c_{k-1}+3c_k+2c_{k+1}+c_{k+2}
\\ &+a_0(b_{k+1}-b_{k-2})
+b_{L-1}(a_{L-2-k}-a_{L+1-k}).
\end{aligned}
```
Indeed, $`3g`$ is convolution of the zero-extended red indicator with the three ones at $`-1,0,1`$, plus $`a_0(\delta_0-\delta_{-1})+a_{L-1}(\delta_{L-1}-\delta_L)`$. The complementary profile has the same formula with blue in place of red. At these shifts the two displayed boundary differences come from the left red and the right blue corrections. At $`k=1`$ the possible same-end extra terms vanish because $`a_i b_i=0`$ at the endpoints. The product of the two boundary corrections also vanishes throughout this shift range. Exchanging the colors gives the formula for negative shifts.

The weighted sum of the five counts is at most $`9m-2`$. A deficiency at an inner position costs at least two. If all inner counts equal $`m`$, both outer counts must be deficient. With matching end colors the boundary term is at most one on each side. With opposite ends, orient the word with red on the left and blue on the right. The correction is zero at negative shifts. At a positive shift it is at most
```math
R_k=b_{k+1}+a_{L-2-k}\le2 .
```
The endpoint swap of weight $`e=1/12`$ lowers the positive count by exactly $`e((1-g_k)+g_{L-1-k})`$. Its quadratic term vanishes for these shifts. The two averages in parentheses sum to at least $`R_k/3`$. The net excess over the five-count average divided by nine is therefore at most $`R_k(1/9-e/3)\le1/6`$. On the negative side the swap can increase the count by at most $`2e=1/6`$. The deficit $`2/9`$ in the average gives the asserted $`1/18`$ margin on both sides.

At zero, the only mixed cells of $`g`$ have heights $`1/3`$ or $`2/3`$. Each is incident to a color change, and there are $`J=c_1+c_{-1}\le2m`$ changes. Thus $`C_g(0)\le4J/9\le8m/9`$. At opposite ends the additional increase is at most $`2e-2e^2`$, which leaves a margin greater than $`1/18`$ if $`m\ge2`$. If $`m=1`$ and the end colors differ, $`J`$ is odd and at most two, so $`C_g(0)\le4/9`$. At shifts $`\pm(L-1)`$ there is just one pair. With equal end colors its overlap is at most $`1/3`$. With opposite end colors both endpoint heights and their blue complements are at most $`11/12`$, giving a product at most $`(11/12)^2`$. This also covers the two-cell board, on which the two stated distances coincide. The overlap vanishes outside the board’s difference interval. This proves Theorem 1.

### One-sided bound with an unrestricted opposite side

Orient the word with a red left end and a blue right end, and use $`g=a+V_1/3`$. At positive interior shifts the same five weights now lose at least three units. Either the central count is deficient or the triples ending and starting there each require a deficiency on their own side. In the latter case two outer deficiencies alone would leave the central triple unbroken, so at least one deficiency has weight two. At the smallest positive shift any triple crossing zero already contains the deficient count $`c_0=0`$. The positive boundary correction is at most two. On the negative side it vanishes, so the original bound $`m`$ holds there without a restriction on the run lengths.

The zero-shift estimate above is at most $`m-1/9`$. Each extreme shift has overlap at most one. In the case $`m=1`$, equality at the positive extreme would require both leftmost cells red and both rightmost cells blue, giving two pairs at distance $`L-2`$. On the two-cell board the two averaged endpoints are already fractional. Thus the positive extreme is at most $`2/3`$ when $`m=1`$. Both one-sided bounds interpolate to all real shifts. Substituting $`m/n`$ and $`(m-1/9)/n`$ into the [signed padding inequality](extremal-profiles.md#equal-maxima-on-the-two-sides) proves the stated bound.

## Four-shift runs and the colors at the ends

Read each of the two end strings **from the edge inward**. Reflection or exchange of the color names preserves peak overlap and takes the indicated directions to the corresponding directions on the new word. In the table, add the listed multiples of $`V_{1/2},V_1,V_{3/2},V_2,V_{L-1},V_{L-2}`$ to $`a`$, all divided by $`D`$. The grid has $`d`$ subdivisions per original cell. Zero coefficients can be omitted. The first five rows allow runs of four on both sides. The last two use the indicated upper limits on the lengths of positive and negative maximizing runs in the displayed orientation.

| Left end | Right end | Positive, negative run limits | $`d`$ | $`D`$ | Coefficients at $`1/2,1,3/2,2`$ | Coefficients at $`L-1,L-2`$ |
|---|---|---|---:|---:|---|---|
| `00` | `00` | (4, 4) | 1 | 24 | (0, 7, 0, 2) | (0, 1) |
| `01` | `01` | (4, 4) | 1 | 24 | (0, 7, 0, 2) | (0, 1) |
| `01` | `10` | (4, 4) | 1 | 60 | (0, 15, 0, 8) | (3, 0) |
| `00` | `01` | (4, 4) | 2 | 29 | (3, 3, 6, 0) | (0, 1) |
| `00` | `10` | (4, 4) | 2 | 27 | (3, 3, 5, 0) | (0, 2) |
| `00` | `11` | (3, 4) | 2 | 17 | (2, 2, 3, 0) | (0, 1) |
| `00` | `11` | (4, 3) | 2 | 24 | (4, 3, 4, 0) | (0, 1) |

Each mixture preserves mass. At large board sizes each short distance has at most two neighbors per fine cell, and each listed long distance has at most one. Twice the sum of the short coefficients plus the sum of the long coefficients is at most $`D`$ in every row. This proves box feasibility there. The exact small-board replay also checks feasibility where distances can coincide.

### The loss from nearby deficient counts

Use fine-cell indices. Let $`s_j`$ be the short coefficient for distance $`j/d`$, $`1\le j\le2d`$. Let $`H`$ have entries $`H_{-j}=H_j=s_j`$ and $`H_0=D-2\sum_js_j`$. Put $`W=H*H`$. With zero extension, convolving the two original fine-grid colors with $`H`$ gives their overlap convolved with $`W`$. The coefficients and bounds below use units of $`dD^2`$ times the original cell count.

At lag $`k+\phi/d`$, with $`0\le\phi\lt d`$, convert $`W`$ to integer weights on the native counts $`c_{k-4},\ldots,c_{k+5}`$ by linear interpolation. Explicitly, for each index $`j`$ of $`W`$ write $`j+\phi=dq+r`$ with $`0\le r\lt d`$. Add $`(d-r)W_j`$ at offset $`q`$ and $`rW_j`$ at offset $`q+1`$. Write $`w_i^\phi`$ for these native weights. When no five consecutive counts equal $`m`$, each five-place block has an integer deficit at least one. The minimum contribution to the weighted deficit is bounded below by
```math
A_\phi=\min_{\substack{x\in\{0,1\}^{10}
\\ \sum_{i=j}^{j+4}x_i\ge1\ (0\le j\le5)}}
\ \sum_{i=0}^9 w_{i-4}^\phi x_i .
```

On a sign with run limit three, impose the corresponding four-place constraints when the window lies on that side. Denote this four-place minimum by $`A^{(3)}_\phi`$ and the displayed five-place minimum by $`A^{(4)}_\phi`$. For example, in the first row the nonzero weights are $`4,28,73,112,142,112,73,28,4`$. A deficient central or adjacent count costs at least 112. If all three equal $`m`$, at least one count two steps away is deficient. A single such deficiency forces another three steps out on the opposite side, at total cost $`73+28=101`$. The [exact checker](check_four_shift_condition.py) evaluates the binary masks and the following boundary terms for every row and phase.

### The contribution from the board ends

Write $`A,B`$ for the original fine-grid red and blue vectors, and $`g`$ for the new red profile. The two boundary corrections are $`P=Dg-H*A`$ and $`Q=D(\mathbf1_I-g)-H*B`$ on the full zero-extended line. Each is supported on the fine indices $`[-2d,2d-1]`$ and their reflection at the right edge. Let $`x,y`$ be the left and right end strings with each bit repeated $`d`$ times. For the listed long distances write $`t_j`$ for the coefficient at $`L-j/d`$, taking zero whenever that distance is absent. At the left edge the red correction is
```math
P_i=\begin{cases}
-\sum_{j=-i}^{2d}s_j x_{i+j}, & -2d\le i\lt0,
\\ x_i\sum_{j=i+1}^{2d}s_j+\sum_{j=i+1}^{2d}t_j(y_{j-1-i}-x_i), & 0\le i\lt2d .
\end{cases}
```
The first line removes convolution mass outside the board. The second line keeps the original color at a missing neighbor and adds the long-distance transfers. For the left blue correction complement both strings. At the right edge interchange the strings and read inward.

For $`5\le\lvert t\rvert\le L-5`$ the two corrections cannot meet at displacement $`t`$, so their product term vanishes. At a positive shift only the left red correction and the right blue correction can contribute against the convolved opposite color. Each term has the form of coefficients $`(P*H)_i`$ or $`(Q*H)_i`$ integrated against original bits. At phase $`\phi`$ group the coefficients by $`\lfloor(i+\phi)/d\rfloor`$ before summing their positive parts, since a single original bit multiplies the whole group. The sum bounds that term from above. Reflect the board for a negative shift. Each signed allowance is strictly smaller than the weighted deficit for that sign.

| End strings | Positive and negative weighted deficits by phase, with a single value when equal | Positive and negative boundary allowances by phase | Least certified margin at shifts outside the indicated range, $`L\ge20`$ |
|---|---|---|---:|
| `00`, `00` | 101 | (94, 94) | 15 |
| `01`, `01` | 101 | (97, 97) | 15 |
| `01`, `10` | 689 | (686, 680) | 131 |
| `00`, `01` | 312, 306 | (308, 264), (305, 269) | 16 |
| `00`, `10` | 256, 248 | (246, 249), (245, 242) | 3 |
| `00`, `11` with limits (3, 4) | (140, 100), (144, 98) | (136, 96), (136, 84) | 4 |
| `00`, `11` with limits (4, 3) | (202, 280), (197, 286) | (192, 236), (192, 228) | 5 |

For the remaining shifts, the difference between the exact new overlap in numerator units and the convolved original overlap is affine in all unspecified bits. Its expansion has one fixed end correction times one convolved original color in each cross term, together with a product of fixed corrections. When $`\lvert t\rvert\lt5`$ or $`L-\lvert t\rvert\lt5`$, the terms use only the first and last nine native cells. Indeed the end correction is confined to two original cells inward and two outward, the moving lag is less than five cells from zero or the board length, and convolution reaches at most two more cells. For $`L\ge20`$ the two nine-cell neighborhoods are disjoint. Their relative indices in each boundary term are independent of $`L`$. One reference board of length 24 therefore suffices. Start with every unspecified bit zero, flip each bit separately, and add the positive increments to obtain the exact maximum. The checker also evaluates the maximizing bit assignment directly.

At $`L\ge20`$ we have $`m\ge3`$ because $`n^2=\sum_k c_k\le (4n-2)m`$. The zero-lag deficit is $`m`$, so any native weight on $`c_0`$ contributes at least two additional units of that weight beyond $`A_\phi`$. For the two sign-specific rows, orient the native axis in the direction of the tested shift. At $`\lfloor\lvert t\rvert\rfloor\ge3`$ the ten-knot window starts at $`-1`$ or later, so every four-knot subwindow lies on the indicated side or contains $`c_0`$. Apply the signed deficit there and the five-place bound closer to zero. Subtracting the affine maxima yields the last column. On smaller boards the checker evaluates all 65,352 balanced words covered by the end and plateau conditions, verifies the box and balance, and checks every signed fine-grid count. Affine interpolation gives strict descent at all real shifts in both size ranges.

Up to exchanging colors and reflecting the board, the first five rows exhaust the end strings other than `00`, `11`. For those solid opposite ends, the last two rows apply whenever either side lacks a maximizing run of four. This proves Theorem 2.

The [opposite-end exchange theorem](opposite-end-exchanges.md) excludes the remaining four-shift patterns when both middle shifts of each positive four-member run maximize at their negatives, after orienting the board from red to blue. This condition permits unpaired outer shifts and unpaired shorter runs. For separately placed plateaus it gives an exact short-range first-order test and a finite-amplitude obstruction on a 36-cell word.

## Examples and status

The word `100100011101110111100000` has $`n=12`$, $`m=6`$ and signed maxima at $`-7,2,3,5,6,7`$. All 12 cells of either color occur as endpoints of maximizing pairs, so it passes the [endpoint test](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts). Averaging the nearest neighbors leaves a peak of six at shift five. The endpoint exchange lowers its normalized peak from $`1/2`$ to $`211/432`$, still uniquely at shift five.

The centered word `000111111000` has runs of four maximizing signed shifts. The move in Theorem 1 leaves its peak at $`1/2`$. In fact the [centered-family range theorem](exchange-range.md#a-sharp-exchange-range-for-a-family-of-plateaus) excludes any successful move of range at most one on that word, and its two endpoints have equal color. The first four-shift row lowers its normalized peak to $`137/288`$.

The residual four-shift pattern occurs on the 20-cell word `11000000111101110100`. Its peak is five, attained at shifts 2 through 5 and −8 through −5. Every cell participates in a maximizing pair. On this particular word the exchange $`V_2/3`$ lowers the normalized peak from $`1/2`$ to $`43/90`$, uniquely at shift 3. Whether every word in this class admits an improving nonnegative combination of ordinary distance exchanges remains open.

These are structural restrictions on a potential finite extremizer. Haugland’s construction already excludes the ratios of the examples. The [earlier three-consecutive necessity](extremal-profiles.md#three-consecutive-shifts-in-the-discrete-problem) and the [430,062 short-word certificates](plateau-exchanges.md#exact-replay-and-the-remaining-case) are antecedents. The new three-shift exclusion has an explicit direction at every size. The four-shift exclusions use the two boundary strings and the signed run lengths. The [second-cell transfer](five-consecutive-shifts.md) now excludes finite attainment in the residual four-shift case. Longer plateaus remain open in general. The one-sided bound supplies an additional obstruction even in that longer-run regime. The exact value of the unrestricted constant remains open. The December 9 prior-work check covered the primary papers above, the fixed-parent-mean refinement work, the bounds catalogue, the existing formal statement, the two permanent repository branches and the issue and review history. The exact finite checks here are the authors’ own. [Prior-work audit](extremal-profiles.md#checks-attribution-and-scope) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)

```sh
python3 -I -O -B check_four_shift_condition.py
```
