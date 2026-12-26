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
