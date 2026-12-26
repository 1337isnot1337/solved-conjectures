# Intermediate distances overcome an end-transfer obstruction in Erdős #36

**Partial theorem, independent mathematical review pending.** A family of end patterns rules out a general strategy of making a short exchange and then transferring between the end strips. The [obstruction](end-windows.md#an-obstruction-for-all-real-distances-in-an-end-strip) even allows signed coefficients at real distances in the long range. We show how to continue a short exchange for **every member of this family**, by including intermediate distances. No bound on the number or width of negative maximizing intervals is required.

The construction has to control signed errors at the ends. Some coefficients in the exact overlap identity can have the unfavorable sign. The proof tests sums over the portions of a native cell that enter at each shift. This also gives a sufficient test on other words. The problem of ordinary descent for all finite partitions remains open.

## Statement

Read a balanced binary word with red at the left end and blue at the right. Positive lags count red followed by blue. For an integer $`q\ge4`$ suppose the length is at least $`4q`$ and the following two strings occur at the ends, read inwards.
```math
 \begin{aligned}
 \text{red indicator from the left}&:\quad 1^q0^{q-2},
 \\ \text{blue indicator from the right}&:\quad 10\,1^{q-1}0^{q-1}.
 \end{aligned}
 \tag{1}
```
The middle is arbitrary subject to balance. The previous obstruction has two additional blue cells specified on the left. We call the original cells native.

Write $`C(k)`$ for the red-blue overlap at lag $`k`$, $`m=\max C`$ and $`F(j)=C(-j)`$ for $`j\ge0`$. A contact attains $`m`$. The following is sufficient for a strict decrease of the full peak by nonnegative ordinary distance exchanges:
```math
 F(i-1)+F(i+1)-2F(i)\lt0
 \quad\text{whenever }i-1,i,i+1\text{ are positive integer contacts}.
 \tag{2}
```
In particular this includes the case without a positive triple. Quarter cells suffice under (2).

**More general starting condition.** Suppose on one fixed subdivision there are arbitrarily small nonnegative combinations of the ordinary distance columns through one native cell lowering the nonnegative-lag peak below $`m`$. Then nonnegative ordinary distance exchanges on this grid lower the peak over **all real lags**. The final distances need not be short.

This excludes attainment by the starting partition via the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704). The [quarter-cell construction (16)](reverse-end-transfer.md#the-two-early-exchanges) supplies the starting condition under (2) using weights $`t,t^3`$ at one half and three quarters. A previous [padding argument](four-consecutive-shifts.md#one-sided-bound-with-an-unrestricted-opposite-side) already excluded attainment without positive triples. The point here is to implement the decrease with the distance columns of the **original** word, including when the proposed long transfers alone cannot work.

## A criterion using sums on blocks

Use a subdivision into $`Q`$ copies of each native cell. In this section count lengths and overlaps in fine units, so both are scaled by $`Q`$. Put $`L=2n`$ for the fine length and $`e=L-1`$. With $`a,b`$ the red and blue indicators the ordinary column $`V_s`$ adds $`a_t-a_i`$ at $`i`$ for each on-board neighbor $`t=i\pm s`$. Columns preserve mass. Overlaps of profiles on this grid interpolate between the integer knots.

Use two rows with depth measured from the indicated end:
```math
 \begin{array}{c|cc}
 &c(i)&f(i)=1-c(i)
 \\ \hline
 l&b_i&a_i
 \\ r&a_{e-i}&b_{e-i}
 \end{array}
```
Continue each $`c`$ by zero at negative depths and one at depths at least $`L`$. Thus $`f_l(v)=c_r(e-v)`$ and conversely, also off the board. For $`j\ge0`$ the full-line convolution $`(c_l*c_r)(e-j)`$ equals $`F(j)`$ because both factors vanish at negative depths. All sums at a fixed argument are finite.

Take $`H`$ a multiple of $`Q`$ with $`H\ge Q`$. Assume every original negative contact magnitude is in $`[2H,L-2H]`$. Let $`K`$ be a symmetric nonnegative kernel of total mass one supported in $`[-H,H]`$, positive at every multiple of $`Q`$ in that interval. A candidate profile is a signed sum of distance columns added to $`a`$, with each coefficient strictly less than $`1/n`$. Require feasibility in the box, strictly positive retention of the original color in every cell and strict slack below $`m`$ at every knot except possibly $`-j`$ for
```math
 2H+2Q\le j\le L-2H-2Q.
 \tag{3}
```

Write its two rows, extended as above, in the form
```math
 c'_l(i)=(K*c_l)(i)-E_l(i)+E_r(e-i)
 \tag{4}
```
and conversely. In each row require $`E`$ supported on an integer interval $`[A,B]`$ with
```math
 -H\le A\le0,\qquad H\le B\le H+Q-1,\qquad E(A),E(B)>0.
```
The endpoints may depend on the row. The criterion is that for every integer $`u`$ such that $`[u,u+Q-1]`$ meets $`[A-H,B+H]`$,
```math
 \sum_{v=u}^{u+Q-1}(K*E)(v)>0 .
 \tag{5}
```
All intervals in this test are integer intervals. The entries of $`E`$ and $`K*E`$ may have either sign.

**Conclusion.** A nonnegative combination of ordinary columns lowers the full real peak.

### Identity at the candidate

If (3) is empty the claim already follows by the complementation step below. Otherwise the overlap at $`-j`$ in (3) is exactly
```math
 (K*K*F)(j)-\sum_{\mathrm{rows}}\sum_v(K*E)(v)f(j+v).
 \tag{6}
```
Indeed in the convolution at $`e-j`$ one may drop the reflected terms in (4). If one reflected term is present its index is at least $`e-(H+Q-1)`$, making the other index at most $`H+Q-1-j\lt-H`$. The remaining two error factors cannot interact because $`e-j\ge2H+2Q-1`$ exceeds the sum of their upper support limits. Expanding gives (6), with the sign of the kernel shift interchangeable by symmetry. The convolution of counts samples only nonnegative arguments.

The first term is at most $`m`$. For each row the factor $`f(j+v)`$ is constant on translated blocks of length $`Q`$. Thus the subtracted sum is nonnegative by (5). Equality requires
```math
 F=m\text{ throughout }[j-2H,j+2H],
 \qquad f(j+v)=0\quad(A-H\le v\le B+H)
 \tag{7}
```
in both rows. For the count assertion all samples at offsets divisible by $`Q`$ through $`2H`$ must equal $`m`$. Between successive samples the original overlap is affine if they are native knots. Otherwise each sample is interior to a native segment and forces the entire segment to be maximal. This explains why the kernel need not be positive on the whole fine grid.

### Continuing through the remaining ties

Test $`V_s`$ at the candidate in order for $`s=H+1,H+2,\ldots`$. Keep ties with zero slopes at every previous test. Before testing $`s`$ we have
```math
 \begin{aligned}
 F&=m\text{ throughout }[j-s-H+1,j+s+H-1],
 \\ f(j+v)&=0\quad(A-s+1\le v\le B+s-1).
 \end{aligned}
 \tag{8}
```
Start with (7). Write $`\Delta_s g(i)=g(i-s)+g(i+s)-2g(i)`$. For the change of a row under the **original** column put
```math
 P_s(i)=
 \begin{cases}
 -c(i+s)&-s\le i\lt0,
 \\ c(i)&0\le i\lt s,
 \\ 0&\text{otherwise}.
 \end{cases}
```
The row change is $`\Delta_s c(i)+P_s(i)-P_s^{\mathrm{other}}(e-i)`$ by removing exterior copies and absent neighbors. Here $`j-s\ge 3H-1`$ by (8) and the original negative contact bound, so $`s\lt j`$. In particular the reflected term cannot see a partner at this lag. For $`i\ge-s`$ the partner $`c'_{\mathrm{other}}(e-j-i)`$ has no reflected correction either, since $`j+i\ge3H-1>H+Q-1\ge B`$.

The slope of the overlap at $`-j`$ is therefore
```math
 \begin{aligned}
 &2(K*\Delta_s F)(j)
 -\sum_{\mathrm{rows}}\sum_i E(i)\Delta_s f(j+i)
 \\ &\qquad+\sum_{\mathrm{rows}}\sum_i P_s(i)c'_{\mathrm{other}}(e-j-i).
 \end{aligned}
 \tag{9}
```
To obtain the middle sum, pair $`\Delta_s c`$ with the other row's error in (4), then change the index to its depth and exchange row names. All shifted counts are defined since $`j-s-H\ge2H-1`$.

The count term is nonpositive and equality extends the constant interval by one on both sides, using the two extreme kernel weights. By (8) only the terms $`-E(A)f(j+A-s)`$ and $`-E(B)f(j+B+s)`$ can remain in the middle sum for each row. They have favorable signs, with equality extending both zero intervals. In the last sum exterior terms are nonpositive by feasibility. For $`0\le i\lt s`$ the partner equals $`(K*f)(j+i)`$, since $`j+i`$ and $`e-j-i`$ exceed the upper error limits by (8). Its samples are zero by (8), because $`[-H,s+H-1]`$ lies in $`[A-s+1,B+s-1]`$. This proves the induction. No tie can last forever.

If the last test was at $`H+d`$, append $`\sum_{i=1}^d u^{d+i} V_{H+i}`$ for sufficiently small $`u>0`$. Each first strict slope precedes every product of appended columns. All slack persists. These columns point inward on the original cells, where the original colors are still present. For the resulting signed weights $`x_s\lt1/n`$, use $`1/n-x_s`$ instead. The identity $`\sum_{s=1}^{L-1}V_s=n(b-a)`$ gives exactly the complementary profile and hence the same peak, with lags reversed.

## Using intermediate distances on the obstructing family

Set $`H=qQ`$. Every original negative contact has magnitude in $`[2H,L-2H]`$. Indeed in native units the difference $`C(j)-C(-j)`$ is the sum of the first $`j`$ entries of the two inward strings added together minus one at each site. This follows by cancellation of the red autocorrelation. Through $`j=q+1`$ the partial sums are positive, reaching $`q-1`$ there. They can decrease by at most one per step afterwards, so stay positive for $`0\lt j\lt2q`$. The difference is invariant under $`j\mapsto L-j`$ by antisymmetry of the entries. Interpolation gives the fine-grid assertion.

Fix a sufficiently small initial exchange as in the starting condition. We may give all distances $`1,\ldots,Q`$ strictly positive weights $`w_i`$ by tiny additions. Require $`2\sum w_i\lt1`$ and $`w_i\lt1/n`$. Keep strict slack at the nonnegative lags and at negative magnitudes through $`Q`$, where there was original slack. In the rows (4) this move is exactly convolution by
```math
 K_0=(1-2\sum_i w_i)\delta_0+\sum_i w_i(\delta_i+\delta_{-i})
```
with zero errors since both end lengths are at least $`Q`$. Thus any equality still left at $`-j`$ requires the original counts to be maximal through radius $`2Q`$. In this assertion for $`Q\lt j\lt2Q`$ the full-line count at negative argument $`-t`$, $`0\le t\le Q`$, equals $`C(t)`$ by the solid ends. Such a sampling interval contains the inactive zero lag. All remaining ties therefore satisfy (3). We can keep the strict inequalities off (3) during the following additions.

### The columns

For small $`\epsilon>0`$ give distance $`sQ`$ weight $`k_s`$, with
```math
 k_q=\epsilon,\qquad k_2=\epsilon^3,\qquad
 k_s=\epsilon^5\quad(3\le s\lt q),\qquad \eta=\epsilon^8 .
 \tag{10}
```
Update $`K_0`$ to $`K`$ by adding these weights at both signs and subtracting twice their sum at zero. Also add the signed long columns
```math
 T=-\sum_{d} y_d V_{L-(d+1)Q},\qquad
 \begin{array}{c|rrrr}
 d&0&q-1&q&q+1
 \\ \hline
 y_d&-\epsilon&\epsilon-\eta&\epsilon+\eta&-\epsilon
 \end{array}
 \tag{11}
```
All other $`y_d`$ vanish. This is a simultaneous construction. The end transfer in (11) needs room supplied by (10).

At native depths let $`D_i`$ denote the unit vector at $`i`$. Native vectors of changes or errors below are repeated $`Q`$ times per entry. The left increases and right decreases in red due to (11) are
```math
 \begin{aligned}
 T_l&=\epsilon\Big(\sum_{i=0}^{q-3} D_i+D_q\Big)
               +\eta(D_{q-2}-D_{q-1}),
 \\ T_r&=\epsilon\sum_{i=1}^{q-1}D_i+\eta(D_q-D_0).
 \end{aligned}
 \tag{12}
```
For example a pair of depths $`i+j=d`$ contributes $`y_d(a_{iQ}+b_{e-jQ}-1)`$ to both amounts. Applying this to the four indices in (11) gives (12). The relevant end strips do not overlap.

On the left the weight at distance $`qQ`$ moves the red cells at depths zero through $`q-3`$ inward by at least $`\epsilon`$, since their partners are blue. At $`q-2`$ the distance $`2Q`$ supplies at least $`\epsilon^3`$. On the right the weight at $`qQ`$ moves all blue cells at depths two through $`q-1`$ inward by at least $`\epsilon`$, since depths $`q+2,\ldots,2q-1`$ are red. The blue at $`q`$ has a red neighbor at $`q+1`$ and hence room from $`w_Q`$. All other changes in (12) point inward. This proves the box condition. Original colors are retained and coefficients stay strictly below $`1/n`$ for small $`\epsilon`$.

### Exact errors and their signs

In (4) the left error is $`E_l=T_l`$. Indeed the solid red run on the left extends through all new distances. The right end has exactly one red native cell among depths zero through $`q-1`$, at depth one. Each weight $`k_s`$ gives an interior correction there and removes its exterior copy at depth $`1-s`$. Using (12) gives
```math
 \begin{aligned}
 E_r={}&\sum_{s=2}^q k_s D_{1-s} -\eta D_0
        -b_* D_1+\epsilon\sum_{i=2}^{q-1}D_i+\eta D_q,
 \\ b_*={}&\epsilon^3+(q-3)\epsilon^5 .
 \end{aligned}
 \tag{13}
```
Equivalently this follows from the formula for $`P_s`$ in the proof of (9). The fine supports have left endpoints $`0,(1-q)Q`$ and common right endpoint $`(q+1)Q-1`$, with strictly positive extreme entries.

We prove (5) for the fixed starting kernel and sufficiently small $`\epsilon`$. Call $`[iQ,(i+1)Q-1]`$ block $`i`$. A shift by an integral multiple of $`Q`$ in $`K`$ contributes to a whole block. The central kernel entry stays bounded below by a positive constant. In particular the kernel entries at $`0,\pm Q`$ are bounded below independently of $`\epsilon`$.

On the left, error amounts $`\epsilon`$ at zero and $`q`$ alone contribute at least $`\epsilon^6`$ at every fine site in blocks $`-q,\ldots,2q`$. The sole negative amount has size $`\eta`$. Thus this convolution is strictly positive on its entire indicated interval.

On the right consider first all blocks other than zero.

* Blocks $`1-2q,\ldots,-q`$ receive at least $`\epsilon^6`$ from $`D_{1-q}`$ with coefficient $`\epsilon`$. The correction from $`-b_*D_1`$ cannot reach them, and the other negative term costs at most $`\eta`$.
* In block $`1-s`$ for $`2\le s\le q`$, the central entry times $`k_s`$ dominates the negative contribution $`-b_*k_s`$ and the possible loss of at most $`\eta`$. In block $`-1`$ there is also the contribution $`\epsilon^2`$ from depth $`q-1`$ via the weight at $`qQ`$.
* Every block from one through $`q`$ receives at least a fixed positive constant times $`\epsilon`$ from depths two through $`q-1`$ via the central or unit-native weights. Both negative terms together cost at most $`b_*+\eta`$.
* In block $`q+1`$ the contribution $`-\epsilon b_*`$ from depth one is canceled exactly by $`\epsilon\sum_{s=2}^{q-1}k_s`$ from depths two through $`q-1`$. Depth $`q`$ adds $`\eta w_Q>0`$ everywhere there.
* Blocks $`q+2,\ldots,2q`$ receive a strictly positive contribution via the weight at $`qQ`$ and no negative terms.

In block zero the sites need not have the desired sign individually. Over the whole block the fractions contributed by the short kernel from adjacent blocks $`-1`$ and one are equal, namely
```math
 \alpha=Q^{-1}\sum_{i=1}^Q i w_i .
```
The net contribution to the block average from those two short-kernel terms is $`\alpha(\epsilon^3-b_*)`$. The intermediate shifts from depths two through $`q-1`$ add $`\epsilon b_*`$. The loss from depth zero is at most $`\eta`$. The sum is strictly positive since its leading term is $`\epsilon^4`$. Any other length-$`Q`$ interval meeting block zero includes at least one site of block $`-1`$ or one. There the positive contribution after losses is at least $`\epsilon^2/2`$ for sufficiently small $`\epsilon`$, while the entire loss in block zero is at most $`Q(b_*+\eta)`$. This proves (5) and hence the theorem.

## Checks and scope

Run `python3 -I -O -B check_intermediate_distances.py` in this directory. The [checker](check_intermediate_distances.py) tests (11)–(13), feasibility and every offset in (5) on 495 boards, taking $`q=4,\ldots,36`$, $`Q=1,2,3,4,7`$ and three continuations of the left strip. In 396 tests $`K*E_r`$ has a negative entry. The interval sums still pass.

The following five words have every cell in a maximizing pair. Use the quarter-cell starting weights $`(t^5,t,t^3,t^5)`$ with $`t=2^{-12}`$ and take $`\epsilon=2^{-120}`$. The checker evaluates (6) independently of the direct overlap and verifies all ordinary weights, heights, mass and signed grid knots. In each case the intermediate and long columns together remove every tie remaining after the initial step.

| Word | Longer end | Ties after the initial step |
| --- | --- | --- |
| `111100000000000001110111100110100111111011100010` | 4 | 13 |
| `11111000000000000000011101111011011000111110111111000010` | 5 | 13 |
| `1111110000001111000000000000000011110111111111111110000010` | 6 | 25 |
| `1111111100000000000000000011011011111111011111111000000010` | 8 | 21 |
| `11111000110000010000100010000111111101111111000010` | 5 | 21 |

The first word has a positive triple at seven through nine and a negative run at magnitudes eight through fifteen. The last word uses only the shorter left strip in (1).

For a nonempty continuation in (9), repeat each cell of `110000011000111110` eight times, then replace the first eight cells by `11110000` and the last eight by `11100010`. Use the resulting 144 cells as native cells with $`Q=1`$, $`w_1=2^{-12}`$ and the same $`\epsilon`$. There are 16 ties after the initial move and four after (10)–(11), at lags $`-35,\ldots,-32`$. Weights $`u^3,u^4`$ at five and six with $`u=2^{-976}`$ before complementation give strict decrease at every knot. This example tests the continuation only and need not have all cells covered.

These are author checks. The [previous comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8091957875) and its linked source review cover both branch catalogues, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal problem](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching construction in that comparison. A suitable initial move and the existence of a combination meeting the block test for unrestricted ends remain unproved. Finite attainment and the exact constant remain open.
