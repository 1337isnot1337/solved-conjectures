# Moving the cuts of a fractional profile in Erdős #36

**Partial theorem. Independent mathematical review pending.** A preliminary transfer can remove peaks at which the one-cell exchange has positive slope. We give a test on the contacts left over. Its conclusion is strict improvement at all real shifts, including the intervals between ties. A second test implements the improvement by ordinary distance exchanges of the **original word**, including some cases with deficient rank.

The first step extends [moving binary cuts](displaced-jumps.md) to fractional heights, with both end heights allowed to change. The second uses cells where a correction to the distance expansion cannot interfere with a late decrease. Neither test bounds the number or lengths of the tied runs. The existence of an improving ordinary exchange for every word, finite attainment and the exact minimum remain open.

[Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2) · [Exact checker](check_fractional_cuts.py)

## A preliminary transfer

On cells $`0,\ldots,e=L-1`$ with $`L=2n`$, let $`a`$ be a binary red indicator of mass $`n`$. For any red profile $`f`$, write $`b^f=1-f`$ on the board and extend both separately by zero. Put
```math
\begin{aligned}
 [x,y]_q&=\sum_i x_i y_{i+q},\qquad C_f(q)=[f,b^f]_q,
\\ B^f_y(q)&=[y,b^f]_q-[f,y]_q,\qquad A_y(q)=[y,y]_q,
\\ J^f_c&=f_c-f_{c-1}\quad (1\le c\le e),\qquad T^f_q=[J^f,J^f]_q .
\end{aligned}
```
The internal jumps $`J^f`$ are zero elsewhere. Write $`m=\max C_a`$ and $`K=\{q:C_a(q)=m\}`$. The overlap interpolates affinely between integer knots. A balanced profile in the box with smaller peak excludes finite attainment by this word via the [continuous formulation](https://arxiv.org/abs/1609.08000).

**Theorem.** Choose a vector $`v`$ of sum zero with $`(1-2a_i)v_i\ge0`$. Zero is allowed. Assume
```math
 \big(B^a_v(q),-A_v(q)\big)\le_{\mathrm{lex}}(0,0)\qquad(q\in K).
 \tag{1}
```
Write $`Z`$ for the equalities. At each $`q\in Z`$ require
```math
 \left(T^a_q,[J^a,J^v]_q+[J^v,J^a]_q,T^v_q\right)
 \le_{\mathrm{lex}}(0,0,0).
 \tag{2}
```
Lexicographic order tests the first nonzero entry, which must be negative if there is one. Then a balanced half-cell profile arbitrarily close to $`a`$ strictly lowers the peak.

Indeed for $`f=a+\epsilon v`$ and all sufficiently small $`\epsilon>0`$, (1) gives $`C_f\le m`$ with equality exactly on $`Z`$ at integer knots, by
```math
 C_f=C_a+\epsilon B^a_v-\epsilon^2 A_v.
```
Condition (2) says $`T^f_q\le0`$ at those knots. If $`Z`$ is empty we are done. Otherwise apply the fractional argument below. Zero is outside $`Z`$ because $`C_a(0)=0`$.

For a transfer from a single red cell to a single blue cell at separation $`d`$, the quadratic cost in (1) vanishes except at $`\pm d`$ among contacts. At those two shifts we need strict slopes if active. More generally fix a support of diameter $`d`$ and a proposed surviving set with every $`\lvert q\rvert>d+1`$ on it. Requiring strictly negative slopes off this set in $`K`$ and zero slopes on it leaves a linear test. Both $`A_v`$ and $`T^v`$ vanish on the proposed set by support, so only the middle entry of (2) can impose a variable inequality there.

Here is a short test with no vector search. Take the one-cell exchange $`v_i=J^a_{i+1}-J^a_i`$ and assume the first two cells match each other and the last two cells match each other. With $`T=T^a`$ and $`\Delta_1`$ the centered second difference on integer indices, one has
```math
 A_v=-\Delta_1 T,\qquad
 T^f=T+2\epsilon\Delta_1 T+\epsilon^2\Delta_1^2 T.
 \tag{3}
```
The first identity follows by differencing the two factors. For the second, $`J^v=\Delta_1 J^a`$ even at the exterior indices because $`J^a_1=J^a_e=0`$. Thus at a zero slope require $`\Delta_1 T\le0`$, and at equality require $`T\lt0`$ or $`T=0,\ \Delta_1^2 T\le0`$. As always, reject any positive slope for this choice of $`v`$. This version can work when $`T`$ is positive at a contact that falls quadratically.

## Why the fractional step works

Use [the cut distributions (2)–(6)](displaced-jumps.md#the-cut-distributions) with $`h=0`$, $`\alpha=B^3`$, large $`B`$ and small $`t>0`$. In fine units the centered distribution at cut $`c`$ is $`F_c`$ translated by $`2c`$. Write $`f^{(2)}`$ for the profile repeating each cell twice and $`f^{(2)}+x(t)`$ for the displaced profile. Use $`f_0`$ and jumps $`J^f`$ in (6). Ordered cuts now select a value among the original heights of $`f`$. Taking expectations still gives the box, and centering gives balance. We have $`x(0)=0`$.

Let $`R(H)=(H-1)/(z+z^{-1}-2)`$ and $`U_q`$ be the pair factor from [the separation identity (7)–(8)](displaced-jumps.md#how-each-separation-contributes). For $`q\ne0`$ put $`j=\lvert q\rvert`$ and set
```math
 \begin{aligned}
 H_q&=\begin{cases}F_j&q>0,\\ F_j^*&q\lt0,\end{cases}
 &
 W_q&=\begin{cases}
 f_0 J^f_j+b^f_e J^f_{L-j}&q>0,
 \\ -b^f_0 J^f_j-f_e J^f_{L-j}&q\lt0 .
 \end{cases}
 \end{aligned}
```
The overlap change in fine counts has contribution at separation $`q`$
```math
 z^{2q}\left(T^f_q R(U_q)+W_q R(H_q)\right).
 \tag{4}
```
Use only the pair term at zero and omit any term with zero multiplier. In fact with $`D=\sum_c J^f_c z^{2c} F_c`$ the two full jump polynomials are
```math
 X=f_0-f_e z^{2L}+D,\qquad Y=b^f_0-b^f_e z^{2L}-D .
```
Expand $`-X^*Y`$, subtract the value at $`t=0`$ and divide by the second difference. Each boundary pair combines exactly since $`F_{L-j}^*=F_j`$. This proves (4), including for nonintegral end heights. At $`q\in Z`$ write $`D_q=2m-C_f(q-1)-C_f(q+1)`$. The original second difference gives $`W_q=-D_q-T^f_q`$.

Mark the fine positions $`2q`$ with $`q\in Z`$ where $`D_q>0`$ or $`T^f_q\ne0`$. The marks include both ends of every run. They are independent of sufficiently small positive $`\epsilon`$, since the expressions are polynomial in it. At a fine contact
```math
 k\in\mathcal K=\{2q:q\in Z\}\cup\{2q+1:q,q+1\in Z\}
```
let $`r(k)`$ be the distance to the nearest mark and put $`d(k)=\lfloor r(k)/2\rfloor`$. Only the nearest marks can contribute at order $`t^{1+d(k)}`$. Indeed the other nonzero terms are at least two fine units farther away, including terms outside the run. At smaller orders every contribution vanishes.

At this order the coefficient from $`R(H_q)`$ is positive, and that from $`R(U_q)`$ when needed is strictly larger. This follows from [the coefficient formula (10) and the exponent bounds](displaced-jumps.md#how-each-separation-contributes). At distance zero the two values are $`\alpha,2\alpha`$, and at distance one they are $`B+O(1),2B+O(1)`$. At larger distances the pair coefficient has one higher degree in $`B`$ with positive leading term. The exponents and the bounds depend just on positions. Thus one choice of large $`B`$ works uniformly in small $`\epsilon`$. The contribution has strictly negative leading coefficient by writing the bracket of (4) as
```math
 T^f_q\big(R(U_q)-R(H_q)\big)-D_qR(H_q).
 \tag{5}
```
If $`T^f_q=0`$ use just the last term. This argument permits arbitrarily small nonzero boundary sums. It proves strict descent at the fine contacts for small $`t`$. All other fine knots have slack at fixed $`\epsilon`$. Interpolation completes the proof.

## Correcting the distance expansion locally

On the doubled word $`a^{(2)}`$ let $`E`$ be the real span of its ordinary distance columns
```math
 V_s(i)=\sum_{\substack{j=i\pm s\\0\le j\lt 2L}}
 (a^{(2)}_j-a^{(2)}_i),\qquad 1\le s\lt 2L.
```
Assume $`v^{(2)}\in E`$. When $`Z`$ is empty this suffices for ordinary exchanges by the complement argument below. Otherwise make the following linear test.

* Define the old marks by $`2q`$ for $`q\in K`$ if either neighbor is absent from $`K`$ or $`T^a_q\ne0`$. Protect every $`k\in\mathcal K`$ with $`d(k)>0`$ or with **no old mark within one fine unit**. This includes a decrease of order one in $`t`$ that could vanish as $`\epsilon`$ tends to zero.
* Let $`M`$ consist of both halves of each native cell beside a nonzero jump of $`a`$ or with $`v_i\ne0`$. For a fine cell $`i`$ on the board put
```math
 \rho(i)=\min_{c:\ (J^a_c,J^v_c)\ne(0,0)}
 \max\{c-\lfloor i/2\rfloor,\ \lfloor i/2\rfloor+1-c\}.
```
Take $`\rho=\infty`$ outside the board. Retain a site $`i\in M`$ only if for every $`k\in\mathcal K`$ with $`d(k)>0`$, both partners $`i\pm k`$ are outside $`M`$ and have $`\rho>d(k)`$.
* Let $`Y`$ be the space of sum-zero vectors $`y`$ supported on the retained sites with, for each protected $`k`$,
```math
 B^{a^{(2)}}_y(k)=0,\qquad
 [v^{(2)},y]_k+[y,v^{(2)}]_k=0 .
 \tag{6}
```

**Ordinary exchange theorem.** Under (1)–(2) and the stated assumption on $`v^{(2)}`$, the test
```math
 E+Y=\mathbf1^\perp
 \tag{7}
```
suffices to lower the entire peak by one nonnegative combination of distance exchanges on the original word. In particular this allows missing directions in both [distance spaces](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) and cancelling boundary jumps.

Here is a quick case of (7). If $`\dim E=2L-2`$, a single pair of retained halves of a native cell suffices whenever their difference lies in $`Y`$. Equation (6) is automatic for this difference at aligned knots. At odd knots it tests only the two partner boundaries. Indeed $`E`$ is then the kernel inside the balanced space of
```math
 u\longmapsto\sum_i(1-2a_i)(u_{2i+1}-u_{2i}).
```
The functional kills the columns by the [odd column identity](displaced-jumps.md#ordinary-exchanges-on-halves) and is nonzero on the indicated difference.

### Proof of the correction

Choose a fixed linear projection $`P`$ of the balanced space onto $`E`$ with kernel in $`Y`$. This exists by extending a basis of $`E`$ by elements of $`Y`$. Use the corrected profile
```math
 f^{(2)}+x(t)+y(t),\qquad y(t)=(P-I)x(t).
```
All the spaces and the projection can be fixed before choosing $`B`$, small $`\epsilon`$ and then small $`t`$, in that order.

**Size at first order.** At $`\epsilon=0`$, let $`D_i`$ denote the transfer from fine cell $`i`$ to $`i-1`$. The derivative of $`x`$ at $`t=0`$ is
```math
 \sum_c J^a_c\big((B+c-1)D_{2c-1}+\alpha D_{2c}
                  +(B+L-1-c)D_{2c+1}\big).
 \tag{8}
```
This is the first-order formula of [the binary calculation](displaced-jumps.md#ordinary-exchanges-on-halves). All terms growing with $`B`$ sum to $`(\alpha-2B)V_1+B V_2`$, by telescoping each two-step transfer across a native cut. In particular $`y'(0)`$ is bounded independently of $`B`$ at $`\epsilon=0`$. For fixed $`B`$ the derivative varies continuously with $`\epsilon`$, so by taking $`\epsilon`$ sufficiently small we keep the same bound enlarged by one.

At a native cell beside an original jump, the distance-two column moves **both** halves inward by at least one. Thus (8) gives inward margin at least $`B-O(1)`$ there. On corrected sites with $`v_{\lfloor i/2\rfloor}=0`$ this survives for small $`\epsilon`$ and then small $`t`$. Where the native change is nonzero, the parent already lies strictly inside the box. Uncorrected sites stay in the box by the cut construction.

At an unprotected fine contact, $`d(k)=0`$ and at least one contributing native neighbor is an old mark. More precisely, it is the aligned contact for even $`k`$, or one of the two flanking contacts for odd $`k`$. Each of these native contacts belongs to $`Z`$ and has $`T^a_q\le0`$ by (2). At an old mark at least one of this inequality and $`D_q\ge0`$ is strict at $`\epsilon=0`$. Formula (5) therefore gives a negative first derivative of magnitude at least $`B-O(1)`$ there, the remaining contributions being nonpositive. This also absorbs the bounded correction, first taking $`B`$ large and then $`\epsilon`$ small.

**Protected knots.** At these knots (6) gives $`B^{f^{(2)}}_{y(t)}(k)=0`$. At depth zero this preserves the linear decrease for every sufficiently small fixed positive $`\epsilon`$. At positive depth the remaining change from the correction is
```math
 -[y(t),y(t)]_k-[x(t),y(t)]_k-[y(t),x(t)]_k .
```
The first term vanishes by the partner condition. At site $`i`$ the uncorrected displacement is $`O(t^{\rho(i)})`$ on the board. Indeed a cut must travel at least $`2\rho(i)-1`$ fine units to affect that site, and a factor of degree one in $`t`$ moves it at most two fine units. Thus the other two terms are $`O(t^{d(k)+2})`$, later than the strict decrease from (5). This proves descent at the remaining fine maxima. Take $`t`$ small enough to keep the initial slack everywhere else.

Finally $`\epsilon v^{(2)}+Px(t)\in E`$. A fixed linear right inverse gives signed coefficients $`w_s`$ as small as desired. Summing all the columns gives $`L(1-2a^{(2)})`$ by counting unlike neighbors. Hence weights $`1/L-w_s`$ are nonnegative and produce the complement of the corrected profile, reflecting the overlap in the lag. This proves the ordinary claim.

## Checks and scope

Run `python3 -I -O -B check_fractional_cuts.py` in this directory. The [checker](check_fractional_cuts.py) uses $`B=128`$, $`\epsilon=2^{-34}`$ and $`t=2^{-100}`$. It tests the two lexicographic conditions and the span assumptions by exact arithmetic. It reconstructs the ordinary exchange, verifies the box, balance and weights above $`1/(2L)`$ and compares every fine overlap against $`2m`$. The peak drops can be very small. All cells are endpoints of maximizing pairs in every example.

The words come from earlier campaign tests linked below. Here they test the new method. Positions are zero based. A pair in the move column transfers a unit from the first position to the second before scaling by $`\epsilon`$. The lag is in **half units** before complementation.

| Word and earlier test | Move | Maximum one-cell slope | Fine rank | Worst lag | Order in $`t`$ |
|---|---|---:|---:|---:|---:|
| [`1011011100000001101101`](five-ties.md) | None | 0 | 36 | 13 | 2 |
| [`111111110101100100000000`](jump-distances.md) | One cell | 0 | 44 | 24 | 2 |
| [`111010010100000000111110111010`](end-windows.md) | None | 0 | 56 | −22 | 4 |
| [`11001100000000111110000111101110`](reverse-end-transfer.md) | None | 0 | 60 | −11 | 3 |
| [`10100000101111110110011000`](mirror-paths.md) | 22 to 7 | 0 | 50 | 12 | 2 |
| [`10100100000111111101001100`](both-signs.md) | 5 to 6 | 2 | 50 | −17 | 2 |
| [`1100010000011111111101100001101000`](moving-cell-means.md) | 5 to 8 | 1 | 66 | −17 | 2 |
| [`1111101000010000001010001111111100`](adjacent-contacts.md) | 4 to 5 | 1 | 66 | −22 | 2 |
| [`111110110000011100010000100000001101110111111101011000`](end-depths.md) | 7 to 51 | 2 | 106 | −30 | 2 |

On the 24-cell word $`T^a_8=1`$, so the original [binary hypothesis](displaced-jumps.md#statement-and-comparison) fails. The one-cell slope there is zero and the decrease is $`4\epsilon^2`$. The parent leaves exactly $`11,12,13`$ tied. All five fine knots on that interval are protected. On the 30-cell word the nine protected knots run from $`-26`$ to $`-18`$. The six retained sites are $`4,5,6,7,48,49`$. They correct the rank defect without affecting the fourth-order term at $`-22`$.

The correction can fail if too few sites survive. For instance, if none survive then (7) fails because the odd functional always annihilates $`E`$. Failure for one preliminary direction says nothing about other directions. We have no proof that a qualifying preliminary move and a usable correction always exist.

## Allowing the correction to interact with moving cells

**Additional partial theorem. Independent review pending.** We now allow the partners of a correcting site to move. The correction only has to preserve the leading term at each contact. A new choice of time scales makes the loss from a pair of correcting sites arrive **after** the first decrease at the ends of each surviving run. This gives ordinary exchanges even on examples where the previous test retained no sites.

Use the same parent $`f=a+\epsilon v`$ satisfying (1)–(2), with $`v^{(2)}\in E`$ and $`Z\ne\varnothing`$. One can take $`f=a`$ whenever $`T^a\le0`$ on $`K`$. For a fractional parent require the tests below for arbitrarily small positive $`\epsilon`$. Throughout, $`E`$ is the space for the **original doubled binary word**.

### Depth from one ordinary move

Let $`V(i)=J^f_{i+1}-J^f_i`$ be the one-cell direction calculated on the parent. Let $`S`$ contain precisely the contacts in $`Z`$ left tied after a sufficiently small positive move in direction $`V`$. Equivalently,
```math
 S=\{q\in Z:D_q=T^f_{q-1}=T^f_q=T^f_{q+1}=0\}.
 \tag{9}
```
Indeed summing the two neighboring differences in the slope gives $`B^f_V=T^f-D`$ on $`Z`$. This also follows from (4) by using only the centered displacement $`1+t(z+z^{-1}-2)`$ on the native grid, where the profile change is exactly $`t V`$. At a zero slope we have two neighboring contacts and $`A_V(q)=2T^f_q-T^f_{q-1}-T^f_{q+1}\ge0`$.

For $`q\in Z`$ let $`p_q`$ be its distance to $`Z\setminus S`$. Thus $`p_q=0`$ off $`S`$, and the first and last members of each run in $`S`$ have depth one. A fine knot $`k\in\mathcal K`$ has depth
```math
 p(k)=\min\{p_{\lfloor k/2\rfloor},p_{\lceil k/2\rceil}\}.
```
In particular, the positive depths are exactly the fine knots in the surviving intervals, including isolated survivors.

### The new test

Write $`\Delta=z+z^{-1}-2`$. For a small positive parameter $`s`$, use the same cut rule with
```math
 P=1+s^3 z\Delta,\quad
 A=1+s\Delta(R+z+z^{-1}),\quad R=4L,\quad
 F_c=A P^{L-1-c}(P^*)^{c-1}.
 \tag{10}
```
The resulting change on the halves is a polynomial
```math
 x(s)=\sum_{j\ge1}(s^{3j-2} z_j+s^{3j}u_j).
 \tag{11}
```
Here $`z_j,u_j`$ are vectors. To calculate them, sum $`J^f_c z^{2c}(F_c-1)/(1-z)`$ over the cuts, taking coefficients in $`z`$ starting at zero. The division accumulates the jump changes. All terms are balanced by centering.

Require $`z_1\in E`$. For $`f=a`$ this is automatic since $`z_1=(R-2)V_1+V_2`$ using the original **fine distance columns**. In this formula the subscripts on the columns denote distances in half units.

Choose a subset $`I`$ of the halves of native cells that are fractional in $`f`$ or beside a nonzero jump of $`f`$. Only forbid differences $`k`$ with $`p(k)\ge2`$ between members of $`I`$. Thus if there are no three consecutive survivors in $`S`$, use the whole set. Put $`Q_k(w,y)=[w,y]_k+[y,w]_k`$.

Let $`Y`$ consist of balanced vectors supported on $`I`$ satisfying the following linear equations at each fine contact of positive depth $`p=p(k)`$.
```math
 B^{f^{(2)}}_y(k)=0,\quad
 Q_k(z_j,y)=0\quad(1\le j\le p),\quad
 Q_k(u_j,y)=0\quad(1\le j\lt p).
 \tag{12}
```
**If $`E+Y=\mathbf1^\perp`$, ordinary exchanges strictly lower the full peak.** A weaker test suffices. It is enough that every coefficient of (11) through degree $`3\max p(k)+2`$ belongs to $`E+Y`$, with the same requirement $`z_1\in E`$. All tests for a given choice of sites and fixed parent use linear algebra. The argument allows cancellations between different sites in (12).

For $`f=a`$ this includes every success of (7) with the earlier site rule. Indeed $`p(k)\le d(k)`$ by (13) below. Keep the same sites. The earlier rule already forbids pairs at positive depth. The coefficients $`z_j,u_j`$ vanish wherever $`\rho>j`$, since a term involving $`j`$ nonconstant factors moves a cut at most $`2j`$ fine units. Thus both mixed equations in (12) hold term by term on those sites, and the first equation follows from (6).

### The order of the decrease

For a fine contact $`k`$ let $`r=r(k)`$ be the distance to the nearest mark as in (4)–(5), and $`d=\lfloor r/2\rfloor`$. Define
```math
 h(k)=\begin{cases}
 1 & d=0,
 \\ 3d-1 & d\ge1\text{ and some nearest mark has }T^f_q\lt0,
 \\ 3d+1 & \text{otherwise}.
 \end{cases}
 \tag{13}
```
Then $`\lfloor h(k)/3\rfloor=p(k)`$. At an aligned contact the distance to $`Z\setminus S`$ is the smaller of the distance to a run end and the distance to a negative correlation **minus one**, floored at zero. This follows from (9) since a negative correlation removes its neighbors too. Use the nearest marks within the run, ignoring an absent kind. At an odd knot take the smaller distance at its two endpoints. A mark one native step farther away can tie this minimum if it has negative correlation, but cannot reduce it further.

We check that the uncorrected displacement first decreases the overlap at precisely degree $`h(k)`$ in $`s`$. The coefficient calculations [for displaced jumps](displaced-jumps.md#the-cut-distributions) apply algebraically with $`t=s^3`$, $`B=s^{-2}`$, $`\alpha=R B`$ and zero skew. The old proof took $`B`$ fixed, so we must also check the higher orders.

* In a single cut, for displacements $`2l,2l-1`$ on either side, the first possible degree is $`3l-2`$. The two coefficients at that degree are $`\binom{u}{l-1}`$ and $`(R-2l)\binom{u}{l-1}`$, where $`u`$ is the available exponent of the outward factor. They are positive throughout the support. Terms of higher $`t`$ degree have at most one factor $`B`$. The central coefficient tends to one. Thus the cuts have positive probabilities on their supports and are ordered by the previous tail comparison, since the nearer tail starts three degrees earlier. Balance and the box follow as before.
* At $`r=0,1`$ the single-factor and pair coefficients of the overlap kernels in (5) at degree one are respectively $`R,2R`$ for zero and $`1,2`$ for one. At a marked position the combination is strictly negative.
* For $`d\ge1`$ put $`l=d+1`$. Use [the coefficient formula (10) for the overlap kernels](displaced-jumps.md#how-each-separation-contributes). At the first possible $`t`$ degree $`l`$, the pair term has top power $`B^2`$, with coefficient $`\binom{u}{l-2}`$ at odd $`r`$ and $`(2R-2l+2)\binom{u}{l-2}`$ at even $`r`$. The boundary term has top power $`B`$, with coefficient $`\binom{u}{l-1}`$ at odd $`r`$ and $`(R-2l+2)\binom{u}{l-1}`$ at even $`r`$. Use the exponent of the respective term. The same support bounds give positive binomials when needed. Hence a negative pair multiplier $`T^f_q`$ gives strict decrease at degree $`3l-4`$ in $`s`$. If all nearest pair multipliers vanish, the boundary sums are negative and give decrease at degree $`3l-2`$.

Terms at the next or higher $`t`$ degree, including all contributions from more distant marks, enter no earlier than $`3(l+1)-4=3l-1`$ since there are at most two factors $`B`$. This proves (13) without an interchange of limits.

### Why the correction preserves that order

Truncate (11) after degree $`\max h(k)`$. For every retained coefficient choose a decomposition into an element of $`E`$ and an element of $`Y`$. At degree one use the coefficient itself in $`E`$. Denote the negative of the sum of the $`Y`$ parts with their powers of $`s`$ by $`y(s)`$. Then $`y(s)=O(s^3)`$. At sites where the correction acts, either the parent is fractional or the leading move from an integral height beside a jump is strictly inward. For the latter observe that on any doubled parent $`z_1`$ is the same positive combination of the distance-one and distance-two fine columns evaluated at the parent. Elsewhere truncation keeps the first inward term or changes nothing. Thus the corrected profile is in the box for small $`s`$.

At depth zero the correction is later than the decrease. At positive depth $`p`$ its linear variation on the parent vanishes by (12). The first possible mixed term with the uncorrected displacement is of order at least $`s^{3p+3}`$. Indeed the earliest untested $`u_j`$ has degree $`3p`$, and the earliest untested $`z_j`$ has degree $`3p+1`$. The self-product of the correction is of order at least six, later than either possible order four or five at depth one. At greater depths it vanishes by the forbidden differences. Thus the first decrease at each fine maximum survives. Interpolation and the complement argument after (8) now give ordinary exchanges on the original word.

### Exact comparisons

Run `python3 -I -O -B check_timed_cuts.py`. The [checker](check_timed_cuts.py) directly expands the overlap through (13) at 1,470 active fine knots on all 571 balanced words starting red through twelve cells with $`T^a\le0`$ at contacts. This checks the order calculation before projection. The following separate examples use $`f=a`$ and $`s=2^{-24}`$. Every cell occurs in a maximizing pair. The checker processes eligible sites in increasing order, retaining each unless it makes a forbidden difference with an earlier retained site.

Deficiency means the codimension in the balanced space. The first two columns after the word give the deficiency of $`E`$ alone and of $`E+Y`$ using the **earlier** site test (6). With (12) the deficiency is zero in every row. The checker reconstructs nonnegative ordinary weights, verifies box and balance, and checks the peak at every fine knot. The lag is before complementation in half units. Links give earlier uses of these examples. The 48-cell word interchanges colors.

| Word | Initial deficiency | Earlier test | Retained sites | Worst lag | Order |
|---|---:|---:|---:|---:|---:|
| [`1100001000111110`](cyclic-slopes.md) | 3 | 3 | 14 | −12 | 8 |
| [`100011111010010001`](jump-layers.md) | 5 | 5 | 18 | 14 | 7 |
| [`110011111100000000111001`](two-long-exchanges.md) | 8 | 3 | 24 | 16 | 5 |
| [`1010010111111110000000101001`](paired-transfers.md) | 7 | 3 | 30 | 20 | 8 |
| [`100001001111101111110000000101`](jump-intervals.md) | 3 | 3 | 28 | 22 | 7 |
| [`111100100000000101001111011111100100`](reverse-end-transfer.md) | 3 | 3 | 28 | −26 | 11 |
| [`101000111111101101010100000000000101111110011010`](monotone-runs.md) | 6 | 5 | 40 | 22 | 8 |
| [`11111000110000010000100010000111111101111111000010`](intermediate-distances.md) | 1 | 1 | 34 | −33 | 11 |

The earlier rule leaves no sites at all in the rows of sizes 16, 18, 30, 36 and 50. Small numerical decreases here certify strict inequality only. These examples neither improve a record upper bound nor establish that the linear tests succeed for every partition.

### A limitation of the coefficient test

The test can also fail. On `111110010000` take $`f=a`$. The contacts are 4 through 8 and $`S=\{5,6,7\}`$. Even allowing the whole set of sites 8 through 17 and ignoring the mixed equations, the coefficient $`z_2`$ of degree four cannot belong to $`E+Y`$.

Indeed let $`w`$ repeat each entry of $`(0,1,0,1,0,2,-1,1,1,0,1,0)`$ twice. Direct substitution gives zero against all 23 fine columns. On the allowed sites alone the two slope rows give
```math
 2 w\cdot y=\sum_i y_i-4B^{a^{(2)}}_y(10)+3B^{a^{(2)}}_y(12).
```
Thus $`w`$ kills all permitted corrections. But expanding (10)–(11) gives $`w\cdot z_2=7(R-2)=322`$. This obstruction concerns preserving these coefficients. The ordinary exchange of distance four in native units with weight one half already lowers the peak from four to three on this word.
