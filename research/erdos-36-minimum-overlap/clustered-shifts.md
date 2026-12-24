# Six maximizing shifts in a block of eight

For a balanced binary word on $`L=2n`$ cells, let $`a_i`$ be its red indicator, $`b_i=1-a_i`$ its blue indicator on the board, and extend both by zero. Put $`c_k=\sum_i a_i b_{i+k}`$ and $`m=\max_k c_k`$. A maximizing shift is an integer $`k`$ with $`c_k=m`$. Zero is inactive. The original problem asks for the limiting minimum of $`m/n`$. A balanced complementary density with raw peak strictly below $`m`$ excludes attainment of that limit by this word. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Theorem 1.** Every finite partition attaining the limiting minimum would have **at least six maximizing shifts among eight consecutive positive integers or eight consecutive negative integers**. If both signs fail this condition, a nonnegative combination of distance exchanges on the original word strictly lowers its peak. In particular this excludes any arrangement of four- and five-member maximizing runs for which neither sign has six maxima within eight places.

**Theorem 2.** Suppose four is the longest maximizing run. A finite extremizer would have **at least five maximizing shifts among six consecutive integers on each sign**. It would also satisfy the six-in-eight condition on at least one sign. Thus even two separately placed four-member runs, one on each sign, need additional maxima close by. There is no requirement that positive and negative maxima have the same magnitudes.

These are necessary conditions. Configurations with denser clusters and the general existence of a finite extremizer remain open. The earlier [four-consecutive-shift theorem](four-consecutive-shifts.md) requires an actual run of four and excludes every board with longest run three. The original Erdős constant remains unknown. The two theorems here have written arguments and exact author checks. Independent review is pending.

## Explicit exchanges

For $`s>0`$ add the direction $`V_s(x)=\sum_{e=\pm s}\mathbf1_I(x+e)(a(x+e)-a(x))`$ on $`I=[0,L]`$. Each pair exchanges equal amounts, preserving mass. The end strings in the table are read **from their respective edges inward**. In a row with $`d`$ subdivisions per unit cell, the short tuple gives weights at $`1/d,2/d,\ldots,R`$. The long tuple gives weights at $`L-1/d,L-2/d,\ldots,L-R`$. Here $`R`$ is the number of bits in each end string. Divide the entries by $`D`$ and add the directions simultaneously to the original word.

The first eight rows apply when neither sign has six maxima in eight. Reflection and interchange of colors preserve the peak. Up to these two operations the first five rows exhaust the two-cell ends apart from opposite solid ends. For those ends, after orienting red to blue, the third bits either both continue, both change, or one changes. The remaining three rows cover these possibilities. For Theorem 2 the earlier four-shift theorem already treats every case except opposite solid ends with a four-member run on each sign. Orient that residual class red to blue. Use the ninth row if the positive sign lacks five maxima in six, and the tenth if the negative sign lacks them.

| Left | Right | Assumption | $`d`$ | $`D`$ | Short tuple | Long tuple |
|---|---|---|---:|---:|---|---|
| `00` | `00` | Six-in-eight absent on both signs | 1 | 5 | (1,1) | (0,0) |
| `01` | `01` | Same | 1 | 5 | (1,1) | (0,0) |
| `01` | `10` | Same | 1 | 19 | (4,4) | (1,0) |
| `00` | `01` | Same | 1 | 17 | (3,4) | (0,1) |
| `00` | `10` | Same | 1 | 13 | (2,3) | (0,1) |
| `111` | `000` | Same | 1 | 20 | (3,4,1) | (0,0,1) |
| `110` | `000` | Same | 1 | 13 | (2,1,2) | (0,0,1) |
| `110` | `001` | Same | 1 | 8 | (1,1,1) | (0,0,1) |
| `11` | `00` | No five-run, positive five-in-six absent | 1 | 21 | (4,4) | (0,1) |
| `11` | `00` | No five-run, negative five-in-six absent | 2 | 49 | (6,5,8,2) | (0,0,0,3) |

Twice the sum of the short coefficients plus the sum of the long ones is at most $`D`$ in every row. At $`L\ge2R`$ each long distance has at most one neighbor per fine cell, establishing the box constraint. The checker verifies it directly on every shorter board to which a move is applied.

## Weighted deficits and the contribution at the ends

Let $`s_j,t_j`$ be the short and long numerators. On the fine grid form the symmetric kernel $`H`$ with $`H_{\pm j}=s_j`$ and $`H_0=D-2\sum s_j`$. Put $`W=H*H`$. Smoothing both zero-extended colors with $`H`$ convolves their overlap with $`W`$. At a fine lag of magnitude $`k+\phi/d`$, $`0\le\phi\lt d`$, translate this to an integer stencil on the original counts. For each coefficient $`W_j`$ write $`j+\phi=dq+r`$ with $`0\le r\lt d`$. Add $`(d-r)W_j`$ at offset $`q`$ and $`rW_j`$ at offset $`q+1`$. The weights sum to $`dD^2`$. On the negative sign read the offsets in the direction of decreasing signed shift. Each deficit $`m-c_i`$ is a nonnegative integer.

For example, in the ninth row the native stencil is $`(16,32,56,72,89,72,56,32,16)`$. Without a five-run every block of five contains a deficiency. If the positive sign also lacks five in six then every positive six-block contains at least two deficiencies. Minimizing their weighted sum gives respectively 88 and 136. The largest corrections allowed below are 84 and 126, leaving a strict margin on each sign. This argument uses the spacing of all the maximizing shifts, including isolated ones.

For the general calculation write $`A,B`$ for the two original fine-cell vectors and $`g`$ for the new red profile. The red correction $`P=Dg-H*A`$ and blue correction $`Q=D(\mathbf1_I-g)-H*B`$ are supported within $`R`$ native units of the two ends, including the exterior. These vectors depend only on the displayed end bits. Indeed an exterior correction removes the entire convolved color there. An interior correction restores the original color for each missing neighbor and adds the prescribed long transfers. The [explicit edge formula](four-consecutive-shifts.md#the-contribution-from-the-board-ends) works with $`Rd`$ in place of $`2d`$. Expanding the correlation gives two cross terms, one for each correction against a smoothed color, and the correlation of $`P`$ with $`Q`$.

For $`2R+1\le\lvert t\rvert\le L-(2R+1)`$ the corrections cannot meet. At a positive lag only the left red and right blue corrections contribute. For each, convolve the correction with $`H`$ and sum coefficients in the same native cell at phase $`\phi`$. The sum of the positive grouped coefficients bounds its pairing with a binary color. Reflect for the negative lag. The resulting bounds and the minimum stencil losses are below, in units of $`1/(dD^2)`$ of raw overlap. Ordered pairs list positive and negative values. For the last row the phases are 0 and 1, in that order.

| Left, right and denominator | Minimum interior loss | Maximum interior correction | Least boundary margin at $`L\ge22`$ |
|---|---|---|---:|
| `00`, `00`, 5 | (6,6) | (5,5) | 5 |
| `01`, `01`, 5 | (6,6) | (5,5) | 7 |
| `01`, `10`, 19 | (96,96) | (94,80) | 66 |
| `00`, `01`, 17 | (80,80) | (75,76) | 68 |
| `00`, `10`, 13 | (42,42) | (38,40) | 40 |
| `111`, `000`, 20 | (124,124) | (118,120) | 9 |
| `110`, `000`, 13 | (58,58) | (57,57) | 18 |
| `110`, `001`, 8 | (22,22) | (20,20) | 6 |
| `11`, `00`, 21 | (136,88) | (126,84) | 68 |
| `11`, `00`, 49 | (902,1246), (882,1186) | (888,1176), (878,1176) | 24 |

The [integer checker](check_clustered_shifts.py) computes each minimum by considering the native knots from left to right. For a rule allowing at most $`v`$ contacts in $`w`$ places, a new contact may be appended only if the previous $`w-1`$ positions contain fewer than $`v`$ contacts. At zero restart the signed history. An inactive knot costs at least its stencil weight. Take the smaller loss over the possible choices, retaining the last seven positions. This recurrence is exhaustive because the longest rule spans eight positions. At boundary knots include the additional known deficits described next.

At $`L\ge22`$ use $`m\ge5`$, which follows from $`m/n\ge\mu\ge0.379005`$ and $`n\ge11`$. At zero the deficit is $`m`$. At every other integer $`j`$ it is at least $`\max(0,5-\max(0,L-\lvert j\rvert))`$ by pair capacity. A positive forced deficit precludes a contact. These bounds apply even to stencil positions outside the board's difference range. [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2)

For $`\lvert t\rvert\lt2R+1`$ or $`L-\lvert t\rvert\lt2R+1`$, compute the full correction, including the product of $`P,Q`$. It is affine in the unspecified native bits, since both correction vectors are fixed. Evaluate it first with all free bits zero and then with each one alone. Add the positive increments to the baseline to get the maximum. The checker also evaluates a maximizing assignment directly. Only the first and last $`4R+1`$ native cells can enter. Starting within $`R`$ of an edge, the relative translation near zero or near the opposite edge reaches less than $`2R+1`$ farther, and smoothing reaches at most another $`R`$. Once these end neighborhoods are disjoint the relative indices, forced deficits and maximum correction at each such lag are independent of board length. One reference length greater than $`\max(22,8R+2)`$ suffices. The checker also evaluates every even length from 22 below this threshold of disjointness. Subtracting the maximum correction from the stencil loss gives the final column.

On the 250,952 balanced words through 20 cells, direct correlation verifies all 248,074 boards satisfying the first theorem's window condition. It also verifies 17,299 and 17,406 oriented boards for the respective signed rows, including boards with shorter runs. On two and four cells it uses the earlier adjacent and endpoint exchange. All checked profiles preserve the box and mass. Between successive fine-grid knots their overlaps are affine, so the strict knot bounds prove strict descent at **every real shift**. This completes both arguments.

## Examples and limits of a single exchange

The word `001001110111110000` has peak count four at positive shifts 2 through 6 and at negative magnitudes 2, 5, 6 and 9. Every cell is an endpoint of a maximizing pair. The first row lowers its normalized peak from $`4/9`$ to $`98/225`$, uniquely at shift 5. It illustrates the exclusion of a five-member run.

On `110000100101000110111111101000` the positive maxima are at 1 through 4 and 6 through 7. The negative magnitudes are 6 through 9, 11 through 14, and 16. Both window requirements hold and every cell occurs in a maximizing pair. Here $`a+(V_1+2V_2+V_{L-1})/7`$ lowers the normalized peak from $`7/15`$ to $`16/35`$ at shift −10.

The same three-distance formula improves **all 10,940** oriented words through 36 cells with solid opposite ends and longest maximizing run exactly four on both signs at the common global peak. Of these, 7,474 pass the earlier endpoint inequality. The least raw decrease is $`2/49`$. The [C++20 checker](check_four_run_scan.cpp) enumerates every balanced choice between the four fixed end cells. It obtains the original counts by counting set bits and recomputes every signed overlap of the moved heights by direct integer summation.

This particular formula has a finite counterexample. On the 52-cell word `1100000111110101000000000010100111111110111001101100`, the original peak is 12, and the formula still gives 12 at shift −9. The word has four consecutive maxima on each sign and every cell is a maximizing endpoint. The exchange $`a+V_2/3`$ lowers the normalized peak from $`6/13`$ to $`107/234`$. Both calculations are reproduced by the Python checker. The ratios of the examples already exceed Haugland's upper bound. Their role is to distinguish the exchange criteria.

The [previous opposite-end theorem](opposite-end-exchanges.md) uses negative partners of the middle shifts of positive four-member runs. The two results here use local counts of maximizing shifts on each sign independently. The [second-cell transfer](five-consecutive-shifts.md) excludes finite attainment when four is the longest run, including runs embedded in larger clusters. Ordinary exchanges in that case and finite attainment on longer plateaus satisfying the six-in-eight requirement remain open in general. The bounded December 9 prior-work check covered the cited primary papers, the [formal problem](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/), the [bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), the permanent repository branches and the issue and review history. The stencil inequalities and finite certificates here are the authors' deductions. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)

```sh
python3 -I -O -B check_clustered_shifts.py
c++ -O3 -std=c++20 check_four_run_scan.cpp -o /tmp/check_erdos36_four_runs
/tmp/check_erdos36_four_runs
```
