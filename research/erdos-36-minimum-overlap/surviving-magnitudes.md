# Five surviving magnitudes on paired runs in Erdős #36

**Computer-assisted partial theorem, independent mathematical review pending.** Suppose a finite balanced word has opposite ends, and every interval of maximizing shifts also maximizes on its reflection. Isolated maxima need no partner. Let $`p`$ be the number of consecutive reflected pairs of opposite colors read inwards from the ends, stopping at the first match.

**Finite attainment requires at least five distinct positive magnitudes left after deleting the outer $`2p`$ knots at each end of every maximizing run.** Equivalently, if the widths of the positive maximizing runs are $`W_i`$ (last index minus first), then
```math
 \sum_i \max(0,W_i+1-4p)\ge5 .
```
For a single nontrivial run on each sign this requires width at least $`4p+4`$. The [short strip argument](reflected-end-strips.md) required width at least $`4p`$. The [earlier five-consecutive result](five-consecutive-shifts.md) concerned the original runs without these deletions. The present argument does not restrict the color changes on a run or the length of an end strip.

A late change supported just at cells adjacent to color changes suffices for the exclusion. We give a linear test for implementation by **ordinary distance exchanges**, and verify such moves on three words passing the endpoint test. The universal implementation question remains open.

## Counts and the late change

Take $`L=2n`$ cells numbered zero through $`e=L-1`$. The red and blue indicators $`a,b`$ have sum $`n`$ each and are zero off the board. Orient the word with $`a_0=1`$ and $`a_e=0`$. Write
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad
 m=\max_k C(k),\qquad \rho=m/n .
```
For a change $`x`$ in red the exact change at a signed integer lag is $`B_x(k)-[x,x]_k`$, with
```math
 B_x(k)=G_k\cdot x,\qquad G_k(i)=b_{i+k}-a_{i-k}.
```
A contact is a lag with count $`m`$. Its radius is the greatest $`r`$ for which all knots from $`k-r`$ through $`k+r`$ are contacts. Write $`J`$ for the positive contacts of radius at least $`2p`$. If all end pairs differ, use $`p=n`$.

Recall the [short polynomial and its ordering proof](reverse-dilation.md#short-exchanges-and-the-surviving-contacts):
```math
 V_s(i)=\sum_{\substack{h=i\pm s\\0\le h\le e}}(a_h-a_i),\qquad
 W(t)=\sum_{s=1}^p t^{2p+s}V_s .
```
Under the pairing assumption the leading change from $`W`$ is negative at every contact outside $`\pm J`$, and its overlap change on $`\pm J`$ is identically zero. The product terms are essential for the second half of the deletion. Each cell in
```math
 F=\{i:V_1(i)\ne0\}
```
moves strictly inward at the leading degree. Thus any balanced $`x`$ supported on $`F`$ with $`B_x(\pm j)\lt0`$ for all $`j\in J`$ works in
```math
 W(t)+t^{6p+1}x.
 \tag{1}
```
The new term comes after every old product. For small positive $`t`$ the box holds, all contacts decrease and all inactive knots have slack. Linear interpolation controls real lags, so the continuous formulation excludes attainment. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For a hypothetical finite attainer it suffices to take
```math
 \frac{51}{134}\lt\rho\lt\frac8{21},\qquad
 \frac5{21}\lt\delta=1-2\rho\lt\frac{16}{67}.
 \tag{2}
```
Indeed [Samar's finite lower bound](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound.lean#L111-L140) is $`0.38063623`$, and [Haugland's upper bound](https://arxiv.org/abs/1609.08000) is below $`0.38093`$. We use these as external results. The arithmetic argument below applies directly to **every** word in (2), regardless of extremality.

## Pairing the cells that can already move

In the rest of the proof $`J`$ can be any nonempty set of positive magnitudes for which $`j-1,j,j+1`$ are contacts on both signs. We will show that a balanced change on $`F`$ with strictly negative slopes at $`\pm J`$ always exists under (2) when $`|J|\le4`$.

Put $`r_j=\min(j,L-j)`$ and $`H_j=G_{-j}`$. Subtracting the two signed gradients gives
```math
 G_j(i)-G_{-j}(i)=\mathbf1_{i\lt r_j}-\mathbf1_{e-i\lt r_j}.
 \tag{3}
```
Indeed the difference is the board indicator at $`i+j`$ minus the one at $`i-j`$. Also
```math
 C(k)-C(-k)=\sum_{i=0}^{k-1}(a_i-a_{e-i})\quad(0\le k\le L)
```
by cancellation of the red autocorrelation. The right side is unchanged by $`k\mapsto L-k`$. Consequently the two prefixes from opposite ends have equal red counts through length $`r_j`$. At depths $`r_j-1,r_j`$ the individual cells agree with their reflections by the neighboring contact equalities.

Cut the depths at the distinct $`r_j`$, starting at zero. A band between consecutive cuts $`[c,d)`$ consists of the cells at these depths on the left and on the right. The cells of depth at least the last cut form the center. For each band, the left and right strings have equal red counts. **If either side meets $`F`$, so does the other.** Indeed if one side has no internal change, it is solid and equal counts force the other to be solid in the same color. Any change across a cut occurs on both sides by the individual equalities. The first band meets $`F`$ on both sides since the endpoints have opposite colors and the red counts agree.

For each band use every pair $`(i,h)`$ with $`i`$ on its left, $`h`$ on its right, and both in $`F`$. In the center take $`(i,i)`$ for every $`i\in F`$ there. The corresponding vector $`\mathbf e_i+\mathbf e_h`$ gives the same slopes on both signs by (3). Denote its row of slopes by
```math
 X=(H_j(i)+H_j(h))_{j\in J}.
```
The entries are integers of absolute value at most two. Fix one row $`u`$ from the first band. All differences $`X-u`$ come from balanced changes on $`F`$. If their span contains a strictly negative vector we have the required change.

Otherwise the theorem of alternatives gives a probability $`w`$ on $`J`$ satisfying
```math
 (X-u)\cdot w=0\qquad\text{for every row } X .
 \tag{4}
```
We exploit both the common value and the fact that **all** pairs in each band occur.

## Recovering the peak ratio

Let $`2\tau=u\cdot w`$. The weighted gradient $`\sum_j w_j H_j`$ has a constant value $`\tau-\gamma`$ on the left cells in $`F`$ in each occupied band and $`\tau+\gamma`$ on their right counterparts, with a possibly different $`\gamma`$ in each band. This follows by fixing one member of a pair and varying the other in (4). In the center the value on $`F`$ is $`\tau`$.

By (3) choose real numbers $`\alpha_j`$ so that the adjusted gradient
```math
 \sum_{j\in J} \big(\alpha_j G_j+(w_j-\alpha_j)G_{-j}\big)
 \tag{5}
```
is constant $`\tau`$ throughout $`F`$. Indeed the sums of $`\alpha_j`$ over cuts strictly beyond each band’s starting depth must equal its $`\gamma`$. Assign arbitrary values for unoccupied bands and take successive differences, using one index at each distinct cut. This construction does not require the adjusted weights to be positive. Their positive-sign sum is the first band's $`\gamma`$.

Use the balanced [two-sign direction](both-signs.md)
```math
 Y_i=(i+1)(a_{i+1}-a_i)+(L-i)(a_{i-1}-a_i)+L\mathbf1_{i=0}.
```
It is supported on $`F`$ since the exterior colors after the correction are the existing endpoint colors. At the contacts in question $`B_Y(j)=L-2m`$ and $`B_Y(-j)=-2m`$ by the [interior slope calculation](reverse-dilation.md#reversing-the-move). Pairing (5) with $`Y`$ gives zero, so
```math
 \sum_j \alpha_j=2m/L=\rho .
```
For the pair used in $`u`$ write its two rows of $`H`$ values as $`l,r`$, respectively. The left entries belong to $`\{-1,0\}`$ and the right entries to $`\{0,1\}`$ since exactly one sample lies on the board at each end. Therefore
```math
 u=l+r,\qquad h=\mathbf1+l-r,\qquad
 |u_j|+|h_j|=1,\qquad h\cdot w=1-2\rho=\delta.
 \tag{6}
```
In particular every probability satisfying (4) gives the same rational number in (6).

## A bound on denominators

Choose a probability in (4) of smallest support size $`s`$. On its support the differences $`X-u`$ have rank $`s-1`$. Indeed the rank is at most this, and if smaller there would be a nonzero vector in their nullspace of sum zero. Moving the probability along that vector until one entry vanishes would contradict minimality. Thus $`s-1`$ independent differences restricted to the support, preceded by the row of ones, give an invertible integer matrix. Write $`w=N/d`$ on the support for a primitive positive integer vector $`N`$ of sum $`d`$. Cramer's rule shows that $`d`$ divides the determinant, and (6) shows that the reduced denominator of $`\delta`$ divides $`d`$.

Expand the determinant in the lower rows, writing each as $`X+(-u)`$. Terms using $`-u`$ twice vanish. Each $`X`$ has norm at most $`2\sqrt s`$, while the first row and $`u`$ have norm at most $`\sqrt s`$. Hadamard's bound gives
```math
 d\le s^{s/2}2^{s-1}\left(1+\frac{s-1}{2}\right).
 \tag{7}
```
This necessary denominator condition applies even outside (2).

Write $`\delta=b/d`$ using (6), without reducing. Under (2) we have
```math
 d=67(21b-5d)+21(16d-67b)\ge88,
```
since both bracketed terms are positive integers. For $`s\le3`$ the right side of (7) is at most $`24\sqrt3\lt42`$. This proves the assertion for up to three magnitudes without enumeration.

## Four magnitudes

Suppose $`|J|\le4`$. The only remaining case has $`s=|J|=4`$, so **every cut is represented on the support**. Inequality (7) gives $`d\le320`$. Here is the full finite test. The [checker](check_surviving_magnitudes.py) uses integer arithmetic for the exclusion.

1. Enumerate $`1\le d\le320`$ and $`5d\lt21b`$, $`67b\lt16d`$. Sort the four positive primitive weights in $`N`$ in nondecreasing order. Enumerate the coordinate choices in (6) with $`h\cdot N=b`$. We may take the first nonzero entry of $`u`$ positive. Swapping the two sides and negating their values changes $`u,X`$ to $`-u,-X`$ and preserves $`h`$, all the tests and the ranks. In `candidates` the first two weights are free and the last two have known sum. Substitution in the equation for $`h`$ either fixes the third weight or leaves a whole interval to check.
2. Put $`T=u\cdot N`$. Generate every integer $`X\in[-2,2]^4`$ with $`X\cdot N=T`$ by matching the sums of the first and last two terms. Require rank three for the span of $`X-u`$.
3. When $`T`$ is odd, no center row $`2H(i)`$ is possible. All actual rows then have $`|X_j|\le1`$ at a common coordinate, namely one with the last cut. Indeed in that coordinate the two sides still lie in $`\{-1,0\}`$ and $`\{0,1\}`$. Try each choice of this coordinate and require rank three for at least one choice. For even $`T`$ impose no restriction at this step.
4. All candidates still present have odd $`T`$, as checked explicitly. Try each of the 24 orders of the cut depths. In a band after the first $`r`$ cuts, $`0\le r\le3`$, a left row $`l`$ has entries in $`\{-1,0,1\}`$ on the passed coordinates and $`\{-1,0\}`$ elsewhere. A right row lies in the negative of this box. Group left rows by $`v=l\cdot N`$ and match with right rows of value $`T-v`$. All actual pairs from this band belong to **one** such group by (4). Add all differences $`l+r'-u`$ for left and right rows $`l,r'`$ in this group to the span from the preceding bands. Branch over all groups or skip the band. Tied cuts can be ordered arbitrarily, skipping their empty bands. A group that leaves the span unchanged is already covered by skipping.

The final test permits extra rows and even extra bands. Every actual rank-three configuration survives in a span of at least its rank. The function `extend` uses integer row elimination, multiplying by a nonzero pivot before subtraction. The counts, with multiplicity before deduplication, are

| Test | Count left |
| --- | ---: |
| Numerator and total | 27 |
| Sorted weights and patterns | 865,723 |
| Rank in the full box | 64 |
| Common exterior coordinate when needed | 7 |
| Compatible bands with rank three | 0 |

This contradiction proves existence of the strict correction. In particular, on larger sets of paired interior contacts, any nonnegative nonzero combination of **signed** gradients constant on $`F`$ must use at least five distinct magnitudes. Otherwise apply the correction theorem just to those magnitudes and pair the combination with the correction.

## Ordinary distance exchanges

Write $`\mathcal T z=(B_z(k))_{k\in\pm J}`$, now with $`J`$ the full set surviving the early polynomial. Form the matrix with columns
```math
 (V_s|_{F^c},\ \mathcal T V_s),\qquad 1\le s\le e .
 \tag{8}
```
It suffices that adjoining $`(0,\mathcal T x)`$ leave its rank unchanged for one strict correction $`x`$. For a sufficient test before choosing $`x`$, adjoin all the differences $`X-u`$ duplicated on the two signs with zero first block. If the rank stays the same, the strict vector in their span is available whenever the preceding theorem applies. Equivalently in the first test, the distance span supplies some $`z`$ supported on $`F`$ with the desired slopes, so use $`z`$ in (1). No requirement is made on its individual entries within $`F`$.

The coefficients $`c_s(t)`$ obtained in (1) may be signed. Since $`\sum_s V_s=n(b-a)`$, the ordinary weights $`1/n-c_s(t)`$ give the complementary profile. These weights are nonnegative for sufficiently small positive $`t`$, and complementation simply reverses the list of overlaps.

### Three exact examples

The [replay](check_surviving_magnitudes.py) includes these words in full. Every cell is an endpoint of a maximizing pair, $`p=1`$, and the longer solid end has length five. In the table each pair represents a sum of two coordinate vectors, with indices starting at zero. Subtract the second pair from the first.

| Cells | Peak | Surviving positive shifts | First pair | Second pair | Rank in (8) |
| ---: | ---: | --- | --- | --- | ---: |
| 82 | 18 | 9 through 12 | (4, 73) | (49, 49) | 38 |
| 124 | 28 | 13 and 14 | (4, 111) | (4, 122) | 52 |
| 126 | 29 | 9 through 11 | (4, 117) | (17, 56) | 57 |

The last pair in the table averages two repeated center pairs. In the middle example the correction is just a transfer between two cells. Every correction is supported on $`F`$ and gives slope $`-1`$ at every surviving shift of either sign. Even adjoining **all** duplicated coordinate vectors with zero first block leaves (8) at the indicated rank. Solving for the slopes and using $`t=1/4`$ in (1) gives ordinary weights passing the box, balance and strict full-peak checks on all three words.

These are examples outside (2). The reduced denominators of $`\delta`$ for the last two are 31 and 63, so (7) alone also forces a strict correction on $`F`$ in those cases. The first word passed the [earlier simultaneous depth test](reverse-dilation.md#a-limitation-of-the-depth-test), where a different ordinary move already worked. Run the checks from this directory with

```sh
python3 -I -O -B check_surviving_magnitudes.py
```

**Comparison and limits.** The [previous reversal](reverse-dilation.md) used an end transfer at an admissible depth. Here the entire set of cells adjacent to a change gives paired equations and a denominator restriction. The bounded comparison for [the campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) included both branches, open reviews, the primary formulations and bounds above, [Ercan's dilation and jump repair in section 6](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching theorem there. Solvability of (8) in general, larger surviving sets, arbitrary unpaired runs, general finite attainment and the exact constant remain open.
