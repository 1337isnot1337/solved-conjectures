# Monotone colors along maximizing runs in Erdős #36

**Partial theorem, independent mathematical review pending.** Suppose every interval of maximizing shifts also maximizes on its reflection. Isolated maxima need no reflection condition. Read pairs of cells from the two ends inwards. Call the color of the first agreeing pair red. If on each maximizing run the cells specified below never change from red to blue, a nonnegative combination of integer distance exchanges strictly lowers the full peak.

For a positive run from $`l`$ through $`u`$ read cells $`l,\ldots,u-1`$ counting from zero on the left. For a negative run use the magnitudes and count from zero on the right. The theorem allows arbitrary run lengths, different end colors and complete endpoint coverage. It has no rank or end strip width hypothesis.

**For a palindrome this works whenever the one-cell exchange has nonpositive slope at every maximum.** A palindrome can have a positive slope inside a run. The [52-cell example](geometric-exchanges.md#an-upward-bend-and-a-first-order-obstruction) has slope one at six. We do not settle unrestricted descent, finite attainment or the minimum-overlap constant.

## Statement including unpaired intervals

Take $`L=2n`$ cells from zero through $`e=L-1`$. Read reflected pairs inwards. Name the color of the first matching pair red. If no such pair exists choose either color. All signs and runs refer to this coloring. Let $`a`$ be the indicator of the $`n`$ red cells, and $`b`$ that of the other $`n`$ cells. Extend both by zero. Write
```math
[u,v]_k=\sum_i u_i v_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max C.
```
A contact is a signed integer shift with count $`m`$. For a change $`u`$ in the red profile the exact change at lag $`k`$ is $`B_u(k)-[u,u]_k`$, where
```math
B_u(k)=[u,b]_k-[a,u]_k,\qquad
V_s(i)=\sum_{\substack{t=i\pm s\\0\le t\le e}}(a_t-a_i).
```
Use $`1\le s\le e`$ and extend each column by zero off the board. Negative contacts can be studied at positive magnitudes by reversing the board. In the next conditions and all calculations at a particular contact use this reversal for the negative side. For the resulting positive maximizing run $`[l,u]`$, put
```math
P_i=b_i,\qquad R_i=a_{e-i},\qquad H_i=P_i+R_i.
```

**Theorem.** On each run with $`l\lt u`$ assume the following.

1. The symbols $`P_l,\ldots,P_{u-1}`$ are nonincreasing and the opposite counts $`C(-i)`$ are affine on $`l\le i\le u`$.
2. Exclude the simultaneous equalities $`H_{u-1}=0`$, $`H_u=2`$, $`C(u+1)=m-1`$. If the ends differ, also exclude the simultaneous equalities $`H_{l-1}=0`$, $`H_l=2`$, $`C(l-1)=m-1`$.

Then adding a nonnegative combination of the original columns to the word gives a balanced profile in the unit box with strictly smaller peak. The profile or its complement can be taken arbitrarily close to the word. If all maximizing intervals are paired, the second condition is automatic since $`H_i=1`$ on their edges. Indeed,
```math
C(j)-C(-j)=D(j)=\sum_{i=0}^{j-1}(a_i-a_{e-i}),\qquad D(i+1)-D(i)=1-H_i
```
by cancellation of the red autocorrelation. Hence on the edges $`l,\ldots,u-1`$ of any run in the theorem, $`H`$ is constant. Write its value as $`H`$. When $`H=0`$ or $`2`$ both symbols are constant.

All changes preserve mass by pairing the endpoints of each exchange. The overlaps interpolate linearly, so a strict decrease at all contacts for a sufficiently small polynomial change controls every real shift. The continuous formulation then excludes attainment of the limiting ratio by this partition. [Erdős, `18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Two boundary formulas

Define
```math
U_s=V_s+V_{L-s},\qquad w_i=a_i-b_{e-i},\qquad
d=\min\big(\{i:a_i\ne a_{e-i}\}\cup\{n\}\big).
```
Here $`w_i=1,0,-1`$ according as the reflected pair is red, mixed or blue. Write $`\Delta_s C(j)=C(j-s)+C(j+s)-2C(j)`$. For $`1\le s\le\min(j,L-j)`$ the [ordinary](reflected-end-strips.md#the-first-distance-that-reaches-outside-a-run) and [cyclic](cyclic-propagation.md#circular-differences-and-the-first-move) boundary identities give
```math
\begin{aligned}
B_{V_s}(j)&=2\Delta_s C(j)
+\sum_{i=0}^{s-1}\left(a_i(P_{j+i}-P_{j-s+i})+
 b_{e-i}(R_{j+i}-R_{j-s+i})\right),
\end{aligned}
\tag{1}
```
```math
\begin{aligned}
B_{U_s}(j)&=2\Delta_s C(j)+E_s(j),
\\ E_s(j)&=\sum_{r=0}^{s-1}
 \big(a_{e-r}P_{j+s-1-r}+b_r R_{j+s-1-r}
\\ &\qquad{}-a_r P_{j-s+r}-b_{e-r}R_{j-s+r}\big).
\end{aligned}
\tag{2}
```
For (1) take the full-line second difference in each color. Each endpoint cell missing a neighbor restores its own color instead, and the exterior translated copies are removed. For (2) the restored colors come from the opposite end in cyclic order. At $`s=n`$ both copies of $`V_n`$ count.

## Matching end colors

Suppose for now that $`a_0=a_e=1`$. At an interior contact (1) with $`s=1`$ gives $`P_j-P_{j-1}`$. At either end of a run that slope is strictly negative by the integer loss and $`|P_j-P_{j-1}|\le1`$. Thus the weak one-cell hypothesis says exactly that $`P`$ is nonincreasing on the edges of each run. Equivalently the red symbols are nondecreasing there. In particular $`P`$ has at most one drop per run.

We examine increasing distances $`s=1,\ldots,n`$. A contact survives when all coefficients examined so far vanish. A **flat window through $`s`$** means that $`j-s,\ldots,j+s`$ are contacts and both symbols are constant on $`j-s,\ldots,j+s-1`$. The empty edge window at zero is allowed. An exit at stage $`s`$ means that at least one of $`j\pm s`$ fails to be a contact when all intermediate knots are contacts. The boundaries in (1) and (2) apply up to and including that stage. There must be an exit by $`n`$ since zero and $`L`$ are inactive.

### Extending a flat window

When the window is flat through $`s-1`$ and $`s\ge2`$, set
```math
 g_\pm=m-C(j\pm s),\qquad
 F_s=-2(g_-+g_+)+P_{j+s-1}-P_{j-s}.
```
Then $`B_{U_s}=F_s-D(s)H`$. In (2), replacing both symbols throughout by their central values gives $`-D(s)H`$. Only the two outer terms with $`r=0`$ can differ. Their coefficients on $`P`$ are one and minus one, and both coefficients on $`R`$ vanish. The value $`F_s`$ is negative at an exit. Otherwise it is nonpositive by monotonicity and vanishes exactly when the window stays flat. At stage one $`U_1=V_1`$ since the ends agree.

Consequently $`U_s`$ alone works successively through $`s=d`$. This proves the palindrome case at first order, including when the end runs are only one cell wide.

For $`d\lt n`$ put $`T=V_{L-d-1}`$. Once the window is flat through $`d+1`$, (1) and (2) at that scale give $`B_T=-D(d+1)H`$. Hence at every later stage, while flatness persists through the preceding stage, use
```math
 Z_s=U_s-\frac{D(s)}{D(d+1)}T.
\tag{3}
```
This gives exactly $`F_s`$. The denominator is $`\pm1`$. Reversal changes the signs of both prefix sums, so **the same columns and coefficients work on both sides**. For matching ends the remaining problem is to cross the first mismatch and make the subtraction feasible.

### Equal end run lengths

Suppose $`d\lt n`$ and there is a blue pair at depth less than $`d`$. Then the two initial red strips have the same length and $`d\ge2`$. Use $`U_1,\ldots,U_d`$, then $`V_{d+1}`$, then (3). At a contact flat through $`d`$, put $`s=d+1`$. Before using the slope of $`V_s`$ we use the product
```math
 Q(U_1,U_d)(j)=2(g_-+g_+)+2(P_{j-s}-P_{j+s-1}),
 \qquad Q(x,y)=[x,y]+[y,x].
 \tag{4}
```
Here and below the bracket without a subscript denotes the function of the lag. To prove (4), let $`\Delta=\Delta_1`$ on the entire integer line. As blue vanishes at both ends, $`U_1=-\Delta b`$. For every board vector $`v`$,
```math
 Q(U_1,v)(j)=-\Delta B_v(j)+v_j-v_{j-1}
```
since $`B_v=[v,b]+[b,v]-[\mathbf1_I,v]`$ on the board $`I`$, with $`[\mathbf1_I,v]_j=\sum_{i\ge j}v_i`$ for $`j\ge0`$. At $`j-1,j+1`$ formula (2) for $`U_d`$ sees just one possibly changed outer symbol on each side. Its two slopes are
```math
 -2g_-+P_j-P_{j-s},\qquad -2g_++P_{j+s-1}-P_j .
```
The middle slope is zero. The cyclic second difference satisfies $`(U_d)_j-(U_d)_{j-1}=P_{j-s}-P_{j+s-1}`$ by flatness. These give (4).

Thus (4) is nonnegative. Without an exit it is strictly positive at any new drop. At an exit the slope of $`V_s`$ is strictly negative. Indeed, in (1) the two outer symbols are the only possible changes from the central pair. The inner exit costs at most one as its weights are $`(1,0)`$. At the outer exit, each departing count loses at least one with multiplier two. The boundary increase can reach two only when both weights are one, the old pair is $`(0,0)`$ and the new pair is $`(1,1)`$. Condition 2 of the theorem then gives a loss of at least two in the count. When the window stays flat the slope is zero. Hence after these two tests all survivors are flat through $`d+1`$.

For the order of the terms use the following cancellation. If the window is flat through $`p+q`$, with $`1\le p,q\le d`$, then
```math
 Q(U_p,U_q)(j)=0.
 \tag{5}
```
Indeed (2) gives $`B_{U_q}=0`$ at $`j,j\pm p`$ because $`D(q)=0`$ and the sampled symbols are constant. Taking $`\Delta_p B_{U_q}`$ there replaces $`b,a`$ by their full-line second differences. Replacing those by $`-U_p,U_p`$ instead changes only the strips $`[-p,p-1]`$ and $`[L-p,L+p-1]`$. At this lag their on-board partners lie in $`[j-p,j+p-1]`$ or its reflection. On both sets $`U_q`$ vanishes by flatness. The resulting value is $`-Q(U_p,U_q)(j)`$.

Weight stage $`s`$ by $`t^{e_s}`$ for small positive $`t`$, where
```math
 e_1=4n,\qquad e_s=6n+s\ (2\le s\le d),\qquad
 e_s=11n+s\ (d+1\le s\le n).
```
The slopes through $`d`$ come before all products. Next come the square of $`U_1`$ and the cross terms of $`U_1`$ with $`U_q`$ through $`q=d`$. On survivors all but the last vanish by (5). The last enters with a minus sign in the peak change, so (4) applies. The remaining slopes through $`n`$ come before all other products, since $`2e_2>12n`$ and $`e_1+e_{d+1}>12n`$.

### Unequal end run lengths

Now the first mismatch $`d`$ is the length of the shorter end run. Let $`f`$ be the first depth below $`n`$ with $`w_f=-1`$, or $`n`$ if there is none. Use $`V_1,\ldots,V_f`$. If $`f\lt n`$ put $`s=f+1`$ and use
```math
 W_s=4L V_s+(4L+1)(V_{L-s}-V_{L-s+1}).
 \tag{6}
```
For the later stages use (3). The powers $`e_s=2n+s`$ place all slopes before any product. The same powers work in the palindrome case.

Here the window need not remain flat after every step. Until stage $`f`$ inclusive, an internal summand in (1) equals
```math
 w_i(P_{j+i}-P_{j-s+i})\le0
```
at stage $`s`$, provided both symbols are within the run. At an exit one may first continue the last pair of symbols constantly past that end of the run. The new boundary increase is at most one per exit except for the two-unit possibility handled by condition 2 above. Stage one handles singleton runs directly. Thus all surviving windows through $`f`$ consist of contacts. Moreover $`P`$ is constant from $`j-f`$ through $`j`$ since the summand at zero has weight one. If $`f=n`$ nothing survives.

At $`s=f+1`$ write $`A=B_{U_s}-B_{U_{s-1}}`$ at a surviving contact. Then
```math
 B_{W_s}=(4L+1)A-B_{V_s}
 \tag{7}
```
since $`B_{V_{s-1}}=0`$. We claim $`A\le0`$, strictly at exits. In the difference $`E_s-E_{s-1}`$ of (2), each old index $`0\le r\le s-2`$ contributes
```math
\begin{aligned}
 &a_{e-r}(P_{j+s-1-r}-P_{j+s-2-r})
 + b_r(R_{j+s-1-r}-R_{j+s-2-r})
\\ &{}+a_r(P_{j-s+1+r}-P_{j-s+r})
 + b_{e-r}(R_{j-s+1+r}-R_{j-s+r}).
\end{aligned}
```
Each internal pair of terms equals $`w_r`$ times a forward difference of $`P`$, hence is nonpositive. At exits only $`r=0`$ sees an exterior symbol, at cost at most one per exit. The new index $`r=s-1`$ contributes $`R_j-R_{j-1}=0`$ since both end cells at depth $`f`$ are blue and the left part is constant. This proves the claim by the loss in the count terms.

If $`A\lt0`$ then (7) is negative by integrality and $`|B_{V_s}|\le2L`$. If $`A=0`$ the new inner symbol still equals the old one, by the term at $`r=0`$. Hence the first $`s-1`$ summands of (1) are unchanged from stage $`s-1`$. The last is $`R_{j+s-1}-R_{j-1}=P_{j-1}-P_{j+s-1}`$. This is positive for any remaining drop, and appears with a **minus** sign in (7). Thus survivors are flat through $`s`$, as needed to start (3).

## Feasibility and ordinary weights

For matching ends and equal initial lengths with $`d\lt n`$, all cells at depths zero through $`d`$ have an opposite color in the same end strip at distance at most $`d`$. Thus each has already moved strictly inward under some $`U_i`$, $`i\le d`$, before (3) is used. These strips contain the entire support of $`T`$. For matching ends and unequal lengths both strips through $`f`$ contain both colors when (6) is needed. All those cells have moved inward under some $`V_i`$ through $`f`$. They include the support of $`V_{L-s+1}`$ in (6) and of $`T`$ later. All other contributions are inward or zero. Consequently the first nonzero coefficient at each changed cell is inward. The exact polynomial move is feasible for small positive $`t`$.

Finally write the move as $`\sum_{s=1}^{L-1}c_s(t)V_s`$, adding coincident coefficients. Each polynomial has zero constant term. Since $`\sum_s V_s=n(b-a)`$, the ordinary weights $`1/n-c_s(t)`$ are nonnegative for small $`t`$ and give the **complement** of the improved profile, with exactly the same peak. This uses only the original binary word. [Complement construction](exchange-distances.md#all-real-distances-in-the-first-order-test)

## Opposite end colors

Here $`w_0=0`$. Put $`p=\min\{i:w_i\ne0\}`$, or $`p=n`$ if there is no such pair. If $`p\lt n`$ we have $`w_p=1`$ by our color convention. Let $`q`$ be the larger of the two initial monochromatic lengths read from the ends. Then $`w_i\ge0`$ for $`0\le i\lt q`$. Indeed, if these lengths are equal then all these pairs are mixed. Otherwise the first matching pair is at the shorter length and the longer strip is red.

Use $`V_s`$ for $`s\le q`$. For $`q\lt s\le n`$ use
```math
 Y_s=U_s-\frac{D(s)}{D(1)}V_{L-1}.
 \tag{8}
```
Take powers $`e_s=2n+s`$. Both endpoints have moved inward under the first $`q`$ columns by the first change of color from their respective ends, so the signed correction is feasible. Reversal again preserves the ratio.

At each stage continue the two symbols constantly past an exit for the internal calculation. By (1) the early stages give a sum of nonpositive differences weighted by $`w_i`$ as above. A singleton is strict already at stage one by losses on both sides. On a longer run each exit costs at most one in the boundary sum unless both weights are one and the two symbols change together. At an outer exit this requires $`H_{u-1}=0,H_u=2`$ for a two-unit increase. At an inner exit it requires $`H_{l-1}=0,H_l=2`$. In either case condition 2 forces a count loss of at least two. Thus all exits give strict descent.

For a surviving contact and $`s>q`$, the two adjacent knots are contacts. The slope of $`V_{L-1}`$ is $`-D(1)H`$ by (1) and (2) at one. Substituting $`R_i=H-P_i`$ on the continued window, (8) cancels the constant part of (2). The remaining boundary sum is
```math
 \sum_{r=0}^{s-1} w_r(P_{j+s-1-r}-P_{j-s+r}).
 \tag{9}
```
The same strict exit estimates apply before continuation. The terms with $`r\lt q`$ in (9) are nonpositive. If $`s=q+1`$, the only other term has $`r=q`$. When $`p=q`$ it has positive weight, and when $`p>q`$ it vanishes. When $`p\lt q`$, survival of stage $`q`$ in (1) forces $`P`$ constant from $`j-q+p`$ through $`j+p`$ by the weight $`w_p=1`$. Hence $`P_{j-1}=P_j`$ and this last term vanishes too.

At later stages all negative weights have $`r>p`$. Whenever a stage $`s>q`$ with $`s>p`$ is survived, the term at $`p`$ forces constancy from $`j-s+p`$ through $`j+s-1-p`$. At the next stage every term with $`r>p`$ samples only this interval. If $`s\le p`$, all weights used so far vanish and the first nonzero one will be positive. This proves the induction for (9). Every contact eventually exits, which proves the opposite-end case.

## Examples, checks and scope

The following four words all have ties on both signs and every cell is an endpoint of a maximizing pair. They illustrate different terms of the construction. The ratios already exceed [Haugland's published upper bound](https://arxiv.org/abs/1609.08000).

* On `101000000110110010100101111111111000001001` the peak is ten at exactly the magnitudes four through ten on both signs. We have $`d=2`$. At magnitudes six and seven the first two slopes vanish and the product in (4) is six and two respectively on each sign. At seven the slope of $`V_3`$ is also zero.
* On `101110111111000000010001100000000100111111111001` the count is eleven at magnitudes six through twelve on both signs. The product in (4) treats eight and ten. At the two shifts of magnitude nine, (3) at stage four uses $`V_4+V_{44}-V_{45}`$ and gives slopes $`-6`$ at nine and $`-7`$ at minus nine.
* On `110100000000111111011111110110000000011001` the peak is ten. The two runs have magnitudes six through twelve. Here $`f=2`$ and (6) works at eight and ten on each sign. In (3) the direction $`V_4+V_{38}-V_{40}`$ treats the two contacts of magnitude nine.
* On `010111000000010010101011111111111010000001100101` the peak is eleven. The opposite ends give $`q=1`$. On both signs at magnitudes eight through fourteen the first step treats the ends of the runs. Formula (8) handles all five interiors per sign.

Run `python3 -I -O -B check_monotone_runs.py` in this folder. The [checker](check_monotone_runs.py) enumerates 33,098 balanced words through 18 cells up to complementation. The hypotheses hold for 29,605 representatives, with 13,729 having matching ends and 15,876 opposite ends. For all 58,969 contacts in these cases it computes the leading nonzero coefficient of the exact overlap change directly from the columns, including the products. It also checks the first movement of every changed cell. On the larger examples it constructs the ordinary weights at $`t=1/16`$ and checks all signed knots, mass and the box by integer arithmetic. Repeating every cell by a common factor and scaling the exchange distances transports each strict improvement to arbitrarily long runs.

**Comparison.** The [earlier convexity argument](exchange-distances.md) required solid end strips through the first exit distances. The [reflected strip theorem](reflected-end-strips.md) treats short ranges and also treats equal reflected symbols constant on each run. Here the common color may change along a run, the end strips can be arbitrarily short and the first matching reflected pair sets the direction of the allowed change. We use the earlier boundary formulas, the [idea of ordering products of cyclic differences](cyclic-propagation.md) and the complement construction. The corrections at the first mismatch and (8) with its growing interval of constancy are the new steps proposed for review.

The bounded check for [the campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) included the two repository branches, current reviews, the cited original and continuous formulations, [Ercan's variations at jumps](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal problem](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching theorem there. These are author checks. In particular this argument does not exclude a partition with a red-to-blue change on a paired run or with a nonaffine opposite count.
