# Reversing a position-dependent move at tied peaks in Erdős #36

**Partial theorem, independent review pending.** Suppose the two end colors differ and every interval of maximizing shifts also maximizes at its reflection. Isolated maxima may occur independently. Read reflected pairs of cells from the ends inwards, starting at depth zero. Let $`p`$ be the depth of the first pair of the same color and $`q`$ the longer of the two initial solid runs.

**Finite attainment requires $`q\ge3p`$.** This holds with arbitrary colors along the maximizing runs, including changes in both directions. If the ends stay complementary all the way to the center, the [short exchange theorem](reflected-end-strips.md) already gives descent.

There is a further restriction even for $`q\ge3p`$. In the orientation below, let $`d`$ be the first depth where a blue left cell faces a red right cell. Some maximizing magnitude $`j`$ must have at least $`2p`$ more consecutive maxima on **each** side, and another such blue-left, red-right pair must occur at depth $`j+d`$. A simultaneous version for many choices of $`d`$ is given below.

A linear system suffices for **ordinary distance exchanges** in the argument. It can hold when the actual position-dependent move is outside the distance span. We verify this on three examples with every cell covered by maximizing pairs. We have no general proof of solvability of that system.

## Setup

Let $`L=2n`$, $`e=L-1`$, and let $`a,b`$ be the two indicators of mass $`n`$ on cells zero through $`e`$, extended by zero. Name the first matching color red, with indicator $`a`$, and orient the word so $`a_0=1`$ and $`a_e=0`$. These choices just permute the signed overlaps. Use
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max_k C(k).
```
A contact is an integer $`k`$ with $`C(k)=m`$. Its radius $`r(k)`$ is the largest $`r`$ with contacts from $`k-r`$ through $`k+r`$. Write
```math
 v_i=a_i-a_{e-i},\qquad D(j)=C(j)-C(-j)=\sum_{i=0}^{j-1}v_i
 \quad (0\le j\le L).
```
The last equality follows by cancellation of the red autocorrelation. In particular $`D(L-j)=D(j)`$, and $`v_i=0`$ when $`i,i+1`$ are contacts on both signs.

A balanced change $`x`$ in red gives the exact change $`B_x(k)-[x,x]_k`$ at an integer shift, where
```math
 B_x(k)=[x,b]_k-[a,x]_k.
```
It suffices to obtain an inward leading change in every moved cell and a strictly negative leading change at every contact. For a polynomial move a common sufficiently small positive parameter then gives a balanced profile in the unit box. Noncontacts have slack and the overlaps interpolate linearly between integers. By the continuous formulation this rules out finite attainment. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Short exchanges and the surviving contacts

For $`1\le s\le e`$ define the ordinary distance direction
```math
 V_s(i)=\sum_{\substack{\ell=i\pm s\\0\le\ell\le e}} (a_\ell-a_i).
```
It is balanced by cancellation in pairs and points inward wherever nonzero. Use
```math
 W(t)=\sum_{s=1}^p t^{2p+s}V_s,\qquad
 M=\{i: V_s(i)\ne0\ \text{for some }1\le s\le p\},
 \qquad Z=\{k:r(k)\ge2p\}.
 \tag{1}
```
The set $`M`$ consists of cells with an opposite color within distance $`p`$. All later corrections may have either sign there.

The [boundary and quadratic formulas](reflected-end-strips.md#the-first-nonzero-quadratic-coefficient) give strict descent off $`Z`$ among the contacts and **identically zero** overlap change on $`Z`$. Here is the ordering argument. Write $`h=r(k)+1`$ for the first distance to an exit. The slopes of the columns with $`s\lt h`$ vanish and the one at $`h`$ is negative if $`h\le p`$. These terms occur by degree $`3p`$. A singleton has a strictly negative slope at one. Otherwise both signs drop strictly wherever the run exits, since every maximizing interval is paired and an extension on one sign would force an extension on both.

For $`h>p`$ use the product formula in the same reference. The symmetrized products at distances $`i,s\le p`$ vanish for $`i+s\lt h`$. At $`i+s=h`$ they are strictly positive because the coefficients on the two deficits at an exit are nonnegative and have positive sum. Such a pair exists when $`h\le2p`$, and its contribution to the overlap change has a minus sign at degree $`4p+h`$. This proves the assertions through degree $`6p`$, the entire change from (1).

If $`Z`$ is empty, (1) suffices. For $`2m\ge n`$, append $`t^{6p+1}(b-a)`$. On $`Z`$ the uniform slope equals $`L-|k|-4m\lt0`$ by pairing, and the direction is in the ordinary span since $`\sum_s V_s=n(b-a)`$. Hence suppose from now on that $`Z`$ is nonempty and $`2m\lt n`$.

## Reversing the move

Use the [two-sign direction](both-signs.md)
```math
 Y_i=(i+1)(a_{i+1}-a_i)+(L-i)(a_{i-1}-a_i)+L\mathbf1_{i=0}.
```
It is balanced. At zero the extra term replaces the missing left neighbor by red, and the right exterior color is blue. Thus $`Y`$ is supported on cells adjacent to an interior change, all in $`M`$. We may now use the negative of $`Y`$. On $`Z`$ the two-sign formula reads
```math
 B_Y(j)=L-2m,\qquad B_Y(-j)=-2m \quad (j>0,\ j\in Z).
 \tag{2}
```
Indeed both neighboring counts on each sign are $`m`$, and $`v_j=0`$. To see the negative identity directly, collect the coefficients of the red-blue pairs in the neighboring counts in $`B_Y(-j)`$. They give $`(L-j)C(-j+1)+(L+j)C(-j-1)-2(L+1)C(-j)`$. The reflected direction has the same formula on the positive side and differs from $`Y`$ by the endpoint transfer.

Let $`J=\{|k|:k\in Z\}`$. For $`0\le d\lt\min_{j\in J}\min(j,L-j)`$ put $`A_d=\mathbf e_d-\mathbf e_{e-d}`$, using coordinate unit vectors. Its slopes are
```math
 B_{A_d}(j)=1-v_{j+d},\qquad B_{A_d}(-j)=-1-v_{j+d}.
```
Only the two interior samples enter, since the lag exceeds the depth and both samples are on the board. Use the direction
```math
 R_d=-Y+nA_d.
 \tag{3}
```
It gives the **same** first variation on the two signs.
```math
 B_{R_d}(\pm j)=2m-n-n v_{j+d}.
 \tag{4}
```
Call the depth feasible if $`d\in M`$ or $`a_d=0`$, and $`e-d\in M`$ or $`a_{e-d}=1`$, with one condition from each pair required. This is exactly the inward condition for (3) outside $`M`$. If $`v_{j+d}\ge0`$ for all $`j\in J`$, use
```math
 W(t)+t^{6p+1} R_d .
 \tag{5}
```
The new slope is strict by (4), and all products involving the correction occur later. Note that an arbitrary change from blue to red or red to blue **inside** a run does not affect (2).

### The factor three

If $`q\lt p`$, use $`d=0`$. Both endpoints have already moved. If the two solid lengths are unequal, the first match occurs when the shorter one ends, so the long strip is red on the left and the blue strip on the right has length $`p`$. In particular $`q=p`$ cannot occur.

For $`p\lt q\lt3p`$ use $`d=q-p`$. The red cell at depth $`d`$ on the left is within $`p`$ of the blue cell at depth $`q`$. The cell at depth $`d`$ on the right is red or is within $`p`$ of the red cell at depth $`p`$ there. This proves feasibility. In either case $`d\le2p-1`$. For every surviving magnitude $`j`$, both $`j+d`$ and $`j+d+1`$ are contacts on both signs. Hence $`v_{j+d}=0`$ as required. This proves the opening bound. Using only the slopes in (1) would give the shorter guarantee $`d\le p-1`$.

### A simultaneous restriction on all feasible depths

Let $`I`$ be the set of feasible depths in the stated range. It contains the first depth $`d`$ with $`v_d=-1`$, since $`v_0=1`$ and $`D(j)=D(L-j)=0`$ for every $`j\in J`$. Thus the range contains a reversed pair, and that pair allows the transfer even without earlier motion.

In (5) one can use any convex combination of the $`R_d`$ for $`d\in I`$. By finite minimax, a necessary condition for finite attainment is a **single** probability $`\pi`$ on $`J`$ satisfying
```math
 \sum_{j\in J}\pi_j v_{j+d}\le -\delta\quad(d\in I),\qquad
 \delta=1-\frac{2m}{n}>0.
 \tag{6}
```
Otherwise some convex combination has its average of $`v_{j+d}`$ strictly above $`-\delta`$ at each $`j`$, giving strict descent in (4). In particular for each feasible depth, the probability of a blue-left, red-right pair at $`j+d`$ must exceed that of the reverse by at least $`\delta`$. Summing (6) over a consecutive block of feasible depths from $`a'`$ to $`b'-1`$ gives
```math
 \sum_{j\in J}\pi_j\big(D(j+b')-D(j+a')\big)\le-\delta(b'-a').
```
One can require more from the same probability. Write $`I^-`$ for the depths in the same range where $`-A_f`$ points inward or vanishes off $`M`$. Include in the finite game the uniform direction $`b-a`$ and each difference $`A_d-A_f`$ with $`d\in I`$ and $`f\in I^-`$. All are feasible as late corrections. Their respective slopes on the two signs at $`j`$ are $`L-j-4m`$ and $`v_{j+f}-v_{j+d}`$. Applying minimax to this enlarged list gives (6) simultaneously with
```math
 \sum_{j\in J}\pi_j j\le L-4m,\qquad
 \sum_{j\in J}\pi_j(v_{j+d}-v_{j+f})\le0
 \quad (d\in I,\ f\in I^-).
```
These differences also allow signed coefficients on the transfers. For example, in a sum $`\sum c_d A_d`$ of total coefficient one with inward or zero movements off $`M`$, pair every negative coefficient with the same amount of positive coefficients. What remains is a convex combination of the feasible positive transfers. This works because the depth pairs in the range are disjoint.

## Realizing the last change by ordinary exchanges

Let $`S`$ be the real span of the $`V_s`$ on the original word, for $`1\le s\le e`$. Given a successful correction $`R`$ as above, it suffices to solve the following linear equations for $`z\in S`$.
```math
 z_i=R_i\quad(i\notin M),\qquad B_z(k)=B_R(k)\quad(k\in Z).
 \tag{7}
```
Indeed all cells of $`M`$ already moved inward under (1). At every contact outside $`Z`$ the sign is also settled before the last correction, so substituting $`z`$ for $`R`$ in (5) preserves all required signs. This only needs the indicated **values and slopes** of $`R`$ to be reproducible. If the system is solvable for every feasible depth, the same applies by linearity to any mixture of (3), so (6) is necessary even for failure of ordinary descent in this case. To deduce the additional inequalities by the same argument, include the difference directions in the linear test.

Write the resulting change as $`\sum_s w_s(t)V_s`$, with polynomial coefficients vanishing at zero. The ordinary weights $`1/n-w_s(t)`$ are nonnegative for small positive $`t`$ and give the complement of the improved profile by the identity after (1). Complementation preserves the peak by reversing the lag. [Earlier complement construction](exchange-distances.md#all-real-distances-in-the-first-order-test)

The argument also works if $`W`$ is any balanced polynomial in $`S`$ with zero constant term, inward first movements and nonpositive leading overlap change at contacts. In this version require that all contacts with identically zero change are paired and have radius at least one on both signs. Take $`M`$ to be the moved cells, including the support of $`Y`$, and take $`J`$ to be the magnitudes with identically zero change on at least one sign. Use a correction degree greater than twice the degree of $`W`$. Equations (2)–(5) and (7) still apply at the remaining contacts. This version does not by itself give the factor three.

## Exact checks

The following words all have $`p=2`$. Every cell is an endpoint of a maximizing red-blue pair. Each paired run has both kinds of color change and has width at least $`4p`$. Thus exchanges through distance two alone cannot lower the full peak by the [sharp strip obstruction](reflected-end-strips.md). These are examples for the method, with ratios already above [Haugland's bound](https://arxiv.org/abs/1609.08000).

| Cells | Peak | Paired run, magnitudes | Surviving magnitudes | $`q`$ | $`d`$ | Rank of $`S`$ | $`t`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 78 | 19 | 10–19 | 14–15 | 5 | 3 | 77 | $`1/16`$ |
| 86 | 21 | 9–18 | 13–14 | 5 | 3 | 84 | $`1/16`$ |
| 90 | 19 | 12–22 | 16–18 | 5 | 3 | 87 | $`1/16`$ |
| 98 | 21 | 11–26 | 15–22 | 8 | 6 | 96 | $`1/512`$ |

```text
111110101111011111100000000000010111011100000000000000000001111110111111111100
11111001111011111110000000000000100111101110000011000100100000000000111111011111111100
111110011111110111111000000000100001000001010000001100010001100000000111111011111111111100
11111111010111011111110000000000000000001101000001100000110101100001000000001111111011111111111100
```

At all survivors $`v_{j+d}=0`$. The slopes in (4) are respectively $`-1,-1,-7,-7`$. In the last three rows adjoining $`R_d`$ increases the rank by one, but (7) is solvable. The fourth word illustrates the additional depth test beyond $`q\lt3p`$. On the last two words the uniform direction has positive slope at an isolated positive maximum (six and seven, respectively).

Run `python3 -I -O -B check_reverse_dilation.py` in this directory. The [checker](check_reverse_dilation.py) expands the short polynomial, solves (7) exactly, reconstructs the nonnegative weights and tests the box, mass and every signed knot by integer arithmetic at the displayed parameters. The checker also enumerates a family with $`12\le n\le17`$, prefix `110`, suffix `10`, equal red counts on the first and last four cells, and cells four through seven agreeing with their reflections. It keeps words for which magnitudes four through eight are contacts on both signs and every maximizing interval is paired. All 205 such words need a step after (1), with 562 surviving signed contacts in total. Equation (7) works on all 85 with $`2m\lt n`$. The rest admit the uniform correction.

### A limitation of the depth test

The following 82-cell word has peak 18 at the magnitudes seven through fourteen on both signs and at $`-16,1`$. Every cell is an endpoint of a maximizing pair.
```text
1111101110001100101111101011010000001000000000000101011101100100101011000111111110
```
Here $`p=1`$, $`q=5`$, $`J=\{9,10,11,12\}`$, $`I=\{4,5,6,8\}`$ and $`I^-=\{0,1,8\}`$. Use weights $`(4,2,1,0)/7`$ on the four magnitudes in increasing order. The averages of $`v_{j+d}`$ on the listed positive depths are $`(-1,-1,-3,-1)/7`$, all strictly below $`-5/41`$. On the reverse depths the averages are $`(0,0,-1)/7`$. The uniform slope averages to $`3/7`$. Thus every mixture of (3), uniform mixing and the difference directions **using any positive amount of (3) or uniform mixing** has positive slope somewhere on the survivors. This is a restriction on the last step in (5). Ordinary exchanges can still lower this peak. The checker verifies that adding $`(17V_1+V_4)/128`$ gives peak $`294803/16384\lt18`$.

**Comparison and limits.** The [previous propagation argument](propagating-changes.md) tests the direction of color changes. Here (2) is used with the opposite sign after the short quadratic moves, and (3) equalizes the two slopes. The earlier [two-sign argument](both-signs.md) used an inward mixture without that reversal. The bounded comparison for [the campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) included both branches, open reviews, the original and continuous formulations above, [Ercan's dilation and jump repair in section 6](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching theorem there. The proof leaves (6) possible, does not ensure (7) in general, and does not resolve general unpaired intervals, arbitrary finite attainment or the exact constant.
