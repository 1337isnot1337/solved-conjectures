# Reversing a transfer inside the solid ends of Erdős #36

**Partial theorem. Independent mathematical review pending.** Orient a balanced word with red on the left and blue on the right. Positive shifts count red followed by blue. Suppose no three consecutive positive shifts maximize. **If the longer solid end run is at most twice the shorter, nonnegative ordinary distance exchanges lower the entire real peak.** The distances are multiples of a quarter cell. Half-cell distances suffice when the positive maxima are isolated. There is no condition on negative maximizing runs or the rank of the distance columns.

This holds at **any** ratio if the run immediately following the shorter end run, reading inwards, has length at least
```math
 (\lfloor q/h\rfloor-1)h ,
```
where $`q`$ and $`h`$ are the longer and shorter lengths. The proof gives a further sufficient test for words with adjacent maxima on both sides.

The [two-sign argument](both-signs.md) already rules out finite attainment when one sign has only isolated maxima. Its position-dependent moves can lie outside the ordinary exchange space. The [cyclic construction](cyclic-propagation.md) handles isolated **negative** maxima in this orientation. The [first-blue and last-red construction](outer-blue-red.md) handles isolated **positive** maxima subject to a condition on a transfer. Here the short exchanges first free some room inside the solid ends. We use part of that room to reverse a transfer at the **same order** as the short exchanges. This supplies a correction for products of two distances at later orders.

We first prove the half-cell result and a test on positive contacts. The [quarter-cell argument](#allowing-pairs-of-adjacent-positive-maxima) below removes the isolation hypothesis.

## Coordinates and a test on positive maxima

Reverse the word and swap colors together if needed so that the longer solid run is on the left. This preserves every signed overlap and transports each ordinary exchange. Halve every cell, retaining its color on both halves. Below we measure **all** lengths in these new units, including $`q,h`$. This preserves the hypotheses on the end lengths. Interpolation preserves isolation of positive maxima. Write $`L=2n`$ for the new number of cells, $`e=L-1`$ and $`a,b`$ for the red and blue indicators extended by zero. Set
```math
 [x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad
 F(j)=C(-j),\quad m=\max_k C(k).
```
A contact is a knot attaining $`m`$. As in [the earlier proof, (1)](outer-blue-red.md#statement), every negative contact has magnitude
```math
 q\lt j\le D=e-q-h .
 \tag{1}
```
The ordinary column $`V_s`$ adds $`a_t-a_i`$ at cell $`i`$ for each on-board $`t=i\pm s`$. For any change $`x`$ define
```math
 B_x(k)=[x,b]_k-[a,x]_k,\qquad Q(x,y)(k)=[x,y]_k+[y,x]_k .
```
The change in overlap is exactly $`B_x(k)-[x,x]_k`$.

Use
```math
 W=\sum_{p=1}^h w_p V_p,\qquad
 w_1=8Lh,\quad w_p=4\ (1\lt p\lt h),\quad w_h=1,\qquad Z=W+T.
 \tag{2}
```
Here $`h\ge2`$. If there are no negative contacts take $`T=0`$. Otherwise use the construction below. The sufficient test replacing isolated positive contacts is that **every positive contact** satisfies
```math
 B_Z(k)\lt0\quad\text{or}\quad
 \big(B_Z(k)=0\text{ and }[Z,Z]_k>0\big).
 \tag{3}
```
Indeed at an isolated positive contact $`B_{V_1}(k)\le-2`$ by the [boundary identity](outer-blue-red.md#statement). Each other column has slope of magnitude at most $`2L`$, since each entry has magnitude at most two and each gradient entry has magnitude at most one. The transfer has absolute sum at most $`2h`$. Hence (3) holds in the isolated case.

## Signed ordinary columns for the transfer

Assume a negative contact exists. Put $`d=h\lfloor q/h\rfloor-1`$. Since both lengths are even,
```math
 h-1\le d\le q-1,\qquad 1\le q-d\le h-1.
```
Given numbers $`z_0,\ldots,z_d`$, put $`z_{d+1}=0`$ and use
```math
 T=-\lambda\sum_{i=0}^d(z_i-z_{i+1}) V_{e-i}.
 \tag{4}
```
The end strips do not meet by (1). Each left cell involved is red. Thus for $`0\le i\le d`$ the increase on the left and decrease on the right, divided by $`\lambda`$, are respectively
```math
 \sum_{v=0}^{d-i} b_{e-v}(z_{i+v}-z_{i+v+1}),\qquad
 b_{e-i}z_i .
 \tag{5}
```
All other entries vanish.

**One pair.** Suppose $`a_{e-v}=1`$ for $`h\le v\le d`$, including the empty condition when $`q\lt2h`$. Take $`\lambda=2`$ and $`z_i=1`$ when $`h`$ divides $`i+1`$, zero otherwise. The first expression in (5) is $`z_i-z_{i+h}`$, extending by zero. Consequently
```math
 T=2(\mathbf e_d-\mathbf e_{e-h+1}).
```
Here $`\mathbf e_i`$ is a cell basis vector. The affected cells have opposite-color neighbors at distances $`q-d`$ and one respectively. Both distances are strictly below $`h`$. Each contributes at least four units inward in $`W`$, so $`Z`$ is feasible as an infinitesimal move.

**Several pairs at equality.** The remaining case in the theorem is $`q=2h`$ with some blue at right depth $`h,\ldots,2h-1`$. Then $`d=2h-1`$. Take $`\lambda=1`$ and
```math
 z_i=a_{e-d+i}\quad(0\le i\lt h),\qquad z_i=1\quad(h\le i\le d).
```
For $`i\lt h`$ the first expression in (5) is $`z_i-1+b_{e-d+i}=0`$. It is one for $`h\le i\le d`$. Thus the left increases are one on exactly those last $`h`$ depths. On the right, each $`v\in[h,d]`$ contributes one decrease, at depth $`v`$ if blue and at depth $`d-v`$ if red. In particular depth $`h-1`$ is used since depth $`h`$ is red, and some depth $`v\ge h`$ is used. Every affected left cell is within distance $`h`$ of the first blue. Every affected right cell is within distance $`h`$ of the red at depth $`h`$. Thus $`W`$ supplies at least the unit needed at every affected cell.

In both cases $`Z`$ is balanced and points inward wherever nonzero. The reversal by itself would violate the box.

## Negative contacts

Let $`R(j)`$ be the largest $`r`$ for which $`F=m`$ on $`[j-r,j+r]`$. Take $`N`$ to be the maximum of $`h`$ and all $`1+R(j)`$ over the negative contacts. Use
```math
 X(u)=uZ+\sum_{s=h+1}^N u^{E_s}V_s,\qquad E_s=3(s-h)+2 .
 \tag{6}
```
We prove that the first nonzero coefficient of the change at each contact is negative. Say that a contact survives a degree if the change is zero through that degree.

To treat the two ends together, use the following two rows, with $`i`$ always denoting depth from the indicated end.
```math
 \begin{array}{c|cccc}
 &f(v)&c_i&\tau_i&\ell
 \\ \hline
 \text{left}&a_v&b_i&T_i&q
 \\ \text{right}&b_{e-v}&a_{e-i}&-T_{e-i}&h
 \end{array}
```
Use $`\tau_i`$ only at $`0\le i\le d`$ and set it to zero otherwise. Both rows have $`\tau_i\ge0`$, and $`c_i=0`$ for $`i\lt\ell`$. Define
```math
 M(v)=\sum_{\mathrm{rows}}\sum_{i=0}^d\tau_i f(v+i).
```
For each row choose a center offset $`\beta`$ with the following property for every $`t\ge h`$,
```math
 \begin{gathered}
 h-1\le\beta\le\ell,\qquad \tau_\beta=2\text{ if }\beta=h-1,
 \\ M=0\text{ on }[j-t,j+t]\quad\Longrightarrow\quad f=0\text{ on }[j+\beta-t,j+\beta+t].
 \end{gathered}
 \tag{7}
```
For one pair use $`d,h-1`$ on the left and right respectively. For several pairs take $`\beta=h`$ on both sides. Indeed depth $`h`$ is used on the left. On the right depth $`h-1`$ and some depth $`v\in[h,2h-1]`$ are used. The two intervals of zeros for $`f`$ centered at $`j+h-1,j+v`$ overlap and contain the whole interval centered at $`j+h`$ of radius $`t`$.

By (1) the outer translates at distances $`j`$ away from the board are off it, and the inner translates stay on it. Hence
```math
 B_T(-j)=-M(j).
```
When $`M(j)=0`$, every inner translate on the left is blue and every inner translate on the right is red. Evaluating the ordinary differences there gives
```math
 Q(T,V_s)(j)=M(j-s)+M(j+s).
 \tag{8}
```
Missing neighbors count as zero in this formula. Also $`[T,T]_j=0`$ once $`R(j)\ge h`$. Indeed same-end separations are at most $`d\lt j`$. Opposite-end separations are at least $`e-(q-1)-(2h-1)=D-h+2`$, whereas $`j\le D-h`$.

### The first two degrees

Put $`\Delta_s f(v)=f(v-s)+f(v+s)-2f(v)`$. We use [the ordinary identities (7) and (8)](outer-blue-red.md#slopes-and-products). In the two-row notation, for $`s\le j,L-j`$,
```math
 B_{V_s}(-j)=2\Delta_s F(j)
 +\sum_{\mathrm{rows}}\sum_{i=0}^{s-1}c_i\big(f(j+i)-f(j-s+i)\big).
 \tag{9}
```
For $`p+t\le j,L-j`$, the ordered product $`-[V_p,V_t]_j`$ is $`\Delta_p\Delta_t F(j)`$ plus the following expression for the left row and its version interchanging $`p,t`$ for the right row,
```math
 \sum_{i=0}^{p-1}c_i\big(\Delta_t f(j+i)-\Delta_t f(j-p+i)\big).
 \tag{10}
```
Use both orders for mixed products. The total autocorrelation is even.

In (9) at $`s\le h`$ the boundary sums vanish. Thus $`B_Z(-j)\le0`$ and survival forces $`R(j)\ge h`$ and $`M(j)=0`$. This gives $`j-h>q`$ and $`j+h\le D`$ by (1). At degree two all ordered products of the short distances have zero boundary sums in (10). Their count terms are nonpositive, since both single distances in each product already give maxima on both sides of $`j`$. Equality requires both counts at the sum of the distances to be maximal. The mixed terms with $`T`$ have the favorable sign by (8), and the square of $`T`$ vanishes. Since all short weights are positive, survival implies
```math
 R(j)\ge2h,\qquad M=0\text{ on }[j-h,j+h].
 \tag{11}
```

### Each subsequent group of three degrees

For $`s=h+1,\ldots,N`$, the terms at degrees $`E_s,E_s+1,E_s+2`$ are respectively the ordinary slope at $`s`$, the negative mixed product of $`Z`$ with $`V_s`$, and the negative ordered products for $`p,t>h`$ with $`p+t=s+h`$. This follows directly from (6). Before the group the inductive conclusions are
```math
 R(j)\ge s+h-1,\qquad M=0\text{ on }[j-s+1,j+s-1].
 \tag{12}
```
These start with (11). They imply the board restrictions for (9) and (10) throughout the group by (1).

**Slope.** In each row $`f(j+i)=0`$ for $`\ell\le i\le s-1`$. Indeed this range, if nonempty, lies within $`s-1`$ of the center $`\beta`$ in (7), with the two-depth convention on the right. Thus (9) is nonpositive. Survival gives
```math
 f(j-s+i)=0\qquad(0\le i\lt s,\ c_i=1)
 \tag{13}
```
in each row. We retain this assertion for every survived slope.

**Mixed product.** Use (10) for both orders of $`s`$ and $`p\le h`$. Each row has a boundary sum only in the order with the long distance on that end. Its subtracted differences are nonnegative by (13). In an added difference with $`c_i=1`$, the offsets $`i,i\pm p`$ lie between $`\ell-h`$ and $`s+h-1`$, and $`s\ge\ell+1`$. All are within $`s-1`$ of $`\beta`$, except possibly the very last offset when $`\beta=h-1`$. This exception needs $`i=s-1,p=h`$. Thus it costs at most $`w_h f(j+s+h-1)`$, once in this row. But (8) subtracts $`\tau_\beta f(j+s+h-1)`$ as part of $`M(j+s)`$, and $`\tau_\beta=2>w_h=1`$. In the several-pair case the two-depth convention covers this last offset too.

It follows that
```math
 -Q(Z,V_s)(j)\le
 2\sum_{p=1}^h w_p\Delta_p\Delta_s F(j)
 -M(j-s)-\tfrac12 M(j+s)\le0 .
 \tag{14}
```
Every count term is nonpositive by (12). Equality in the term at $`p=h`$ forces $`R(j)\ge s+h`$. Survival also gives $`M(j\pm s)=0`$.

**Two longer columns.** Now $`p+t=s+h`$ with $`p,t>h`$, so both slopes have occurred and the count term vanishes. In the left sum of (10) the added offsets with $`c_i=1`$ are between $`\ell-t`$ and $`p-1+t=s+h-1`$. They lie within $`s`$ of $`\beta`$ since $`\beta\le\ell`$, $`t\le s-1`$ and $`\beta\ge h-1`$. Thus the added differences vanish. The subtracted differences are nonnegative by (13) at $`p`$. The right sum works with $`p,t`$ interchanged. This proves the required sign and preserves (12) for the next group.

No negative contact survives the whole polynomial since its radius would exceed its definition. Positive contacts are handled at degrees one and two by (3). All other knots retain slack for sufficiently small positive $`u`$, and the peak between knots is controlled by affine interpolation.

Finally the entire change is balanced and inward. Write $`X(u)=\sum_s x_s(u)V_s`$ using (4). The weights $`1/n-x_s(u)`$ are nonnegative for sufficiently small $`u`$ because every coefficient tends to zero. Since $`\sum_s V_s=n(b-a)`$, applying these weights to the original word gives the complement of the new profile, reflecting the overlaps and preserving the smaller peak. This proves ordinary exchange descent and excludes attainment at this partition by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Allowing pairs of adjacent positive maxima

**Stronger theorem on the quarter-cell grid.** Keep the end-length assumptions in the opening theorem. Allow arbitrary negative contacts. On the original grid suppose there are no three consecutive positive contacts. Then nonnegative ordinary exchanges at multiples of a quarter cell lower the full real peak.

More generally, put $`P_i=b_i+a_{e-i}`$ on the original grid. It is enough that
```math
 P_i\lt P_{i-1}\quad\text{whenever }i-1,i,i+1\text{ are positive contacts}.
 \tag{15}
```
For a balanced **profile** improvement, (15) suffices at every end-length ratio with no further run hypothesis. In fact at arbitrary lengths we can use $`T=2(\mathbf e_{q-1}-\mathbf e_{e-h+1})`$ on the refined grid when there are negative contacts. The two affected cells have distance-one neighbors of the opposite color. Both depths satisfy (7) with weight two, and the support and separation estimates for (8) hold unchanged. This version needs no representation (4), so does not by itself give ordinary exchanges.

The [one-sided bound](four-consecutive-shifts.md#one-sided-bound-with-an-unrestricted-opposite-side) already excluded attainment in the no-triple case by a change of profile and padding. Here we implement a strict full-peak decrease by ordinary exchanges under the specified end hypotheses. The [half-cell test](half-cell-range.md) can fail at the midpoint of a positive pair. This is why the quarter-cell grid is useful.

### The two early exchanges

First measure distances in original units. Use $`uV_{1/2}+u^3V_{3/4}`$. We show strict decrease by degree three at each positive maximizing knot of the quarter-cell grid.

At positive integer contacts put
```math
 D_i=2m-C(i-1)-C(i+1),\qquad H_i=P_i-P_{i-1}-D_i .
```
Here $`D_i`$ denotes a deficit. In [the half-cell identities (1) and (2)](half-cell-range.md#two-neighboring-jumps-at-a-real-lag), $`H_i`$ is the correlation of the internal jumps. The exact changes for $`uV_{1/2}`$ at a contact $`i`$ and at the midpoint of a pair of consecutive contacts $`i,i+1`$ are respectively
```math
 \tfrac12 u(H_i-D_i)-u^2 H_i,\qquad
 \tfrac12 u^2(H_i+H_{i+1}).
 \tag{16}
```
At an interior contact $`D_i=0`$ and $`H_i\lt0`$ by (15). At any other contact $`D_i\ge1`$ and $`H_i\le 2-D_i`$. Thus the first expression leads strictly downwards, including the equality case $`H_i=D_i=1`$.

In a pair, an interior member has $`H_i\le-1`$ and the other member has jump correlation at most one. If neither is interior, the two deficits sum to at least two and $`P_{i+1}-P_{i-1}\le2`$. Either way the midpoint term is nonpositive. Each intervening quarter point already falls by linear interpolation between an integer and the midpoint for this first exchange.

When the midpoint term vanishes, at least one of the two deficits is positive. At that midpoint the slope of $`V_{3/4}`$ is
```math
 \tfrac14(H_i-D_i+H_{i+1}-D_{i+1})\lt0 .
```
Indeed the slope there is affine in distance between one half and one. In the defining integral the shifted cell boundaries can cross each other or the fixed boundaries only at integer or half-integer distances for this lag, considering each translated term separately. Equivalently use [distance interpolation](exchange-distances.md#all-real-distances-in-the-first-order-test) on the half-cell grid. The slope at distance one half vanishes. At distance one it averages the two integer slopes $`H_i-D_i,H_{i+1}-D_{i+1}`$. This proves the claim.

### Inserting the later distances

Now measure in quarter cells, so $`h\ge4`$. Recompute (2), the transfer and $`N`$ on that grid. Use
```math
 uV_2+u^3 V_3+u^7 Z+\sum_{s=h+1}^N u^{E_s}V_s,\qquad
 E_s=15(s-h)+8 .
 \tag{17}
```
All new terms start after the positive contacts have strictly decreased. For negative contacts, the slopes at distances two and three and their products have zero boundary sums. Here are the board details. At a surviving slope at distance two, $`j-2>q`$ and $`j+2\le D`$. This allows its square as well as the slope at three. Survival at three gives $`j-3>q`$ and $`j+3\le D`$, enough for all remaining products of these two columns. Each product is nonpositive in the change since both single distances have maximal counts. This uses (9) and (10) as before.

At degree seven survival forces radius at least $`h`$ and $`M(j)=0`$. At degrees eight and ten the products of $`Z`$ with the two early distances have nonpositive contributions by (8) and (10), since all distances are at most $`h`$. The square at degree fourteen now gives (11).

For each $`s>h`$ take the same induction (12). The slope is at $`E_s`$. The two extra mixed products at $`E_s+1,E_s+3`$ use $`p=2,3\lt h`$, so the exceptional last offset in the proof of (14) cannot occur. Their contributions are nonpositive. At $`E_s+7`$ apply (14) without change. The products with both distances greater than $`h`$ and sum $`s+h`$ occur at $`E_s+8`$. This follows by adding their exponents. The preceding proof of their signs applies, completing the induction. Feasibility and the ordinary implementation when (4) is available follow as before.

## Exact checks and scope

Run `python3 -I -O -B check_reverse_end_transfer.py` in this directory. The [checker](check_reverse_end_transfer.py) constructs the signed columns, checks the box directions and expands the overlap changes by direct correlation.

Among 66,196 oriented balanced words of lengths four through twenty, 150 have a run of negative maxima of width at least $`4h`$ on the original grid, using the original shorter end length. These are the words on which the short distances alone leave a negative contact unchanged. The transfer applies to 148 of them, and 112 pass (3). These include all 76 with isolated positive maxima, 36 with adjacent positive maxima, 74 with every cell in a maximizing pair and 12 with $`q>2h`$. The first nonzero coefficients were negative at all 1,438 refined contacts of those 112 words. Ten required degrees beyond two.

Here are four examples with every cell in a maximizing pair on both grids. On the half-cell grid the earlier [extreme transfer](outer-blue-red.md#statement) and the [two-sign family](both-signs.md#two-moves-on-the-original-cells) are outside the ordinary span in each example. Adding the extreme transfer or the first two-sign direction separately raises the rank by one. The two-sign directions differ by a multiple of $`V_e`$. For the first three words no single half-cell grid distance has strictly negative slope on every contact. The checker verifies actual nonnegative weights, balance, the box and every signed knot at $`u=2^{-20}`$, omitting columns above the last leading degree needed.

* `101000100000011111111001011010` has thirteen consecutive negative contacts from $`-16`$ through $`-4`$ on the original grid and positive contacts at one and four. On 60 half-cells the rank is 54. At the refined shift $`-21`$ the leading change before complementation is $`-2u^9`$. After complementation the unique maximum is at 21.
* `11010100000011000011111110` has consecutive maxima at three and four, and throughout $`-14`$ through $`-3`$. On 52 half-cells the rank is 48. At refined shifts $`-12,-11`$ the leading changes are $`-u^6,-2u^6`$.
* `111010000000011001101010111110` has end lengths three and one. On 60 half-cells the rank is 56.
* `111100100000000101001111011111100100` has end lengths four and two. It uses the several-pair construction. On 72 half-cells the rank is 68. Here a single distance can also give strict first-order descent.

For (17) the checker starts with the same 150 words. The 130 satisfying (15) include 76 with isolated positive maxima, 48 with a positive pair and no positive triple, and six with a positive triple. All 130 have ordinary implementations. All 3,130 leading coefficients at refined contacts were negative, with fourteen leading degrees above fourteen.

Three further examples have complete endpoint coverage. The checker verifies the actual nonnegative ordinary weights from (17) at $`u=2^{-20}`$ through the last leading degree. In all three cases the midpoint between shifts five and six stays fixed for the half-cell column alone. At the corresponding quarter-grid shift 22 the leading term of (17) before complementation is $`-2u^3`$.

* `11001000000101111101001110` has two positive pairs and a negative run from $`-12`$ through $`-4`$.
* `1000100111110001001111001010` also has three consecutive positive maxima from one through three.
* `11001100000000111110000111101110` has positive contacts at two, three, five and six. At the refined negative shift $`-24`$ the first change is $`-3u^{30}`$. After complementation the unique maximum is at 24.

The [campaign comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8090954487) with both branches, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/) yielded no matching general ordinary exchange construction. The new argument uses (5) for implementation and (14) for the last boundary sample, which can be nonzero. These are author checks. The hypotheses on the end runs and initial positive contacts are sufficient only. The unrestricted exchange question, finite attainment and the exact constant remain open.
