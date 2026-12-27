# Exchanging the first blue and the last red in Erdős #36

**Partial theorem. Independent mathematical review pending.** Orient a balanced word with a red left end and a blue right end. Positive shifts count red followed by blue. Let $`D`$ be the distance from the first blue to the last red, assuming a blue occurs before a red.

**If all positive maxima are isolated and there is no red followed by blue at distance $`D`$, nonnegative integer distance exchanges strictly lower the full real peak.** The negative maxima may form arbitrarily long intervals, with no color or curvature conditions along them. The hypothesis at $`D`$ only involves the ends. The result also covers some words with long ties on both signs.

The [two-sign construction](both-signs.md) already excludes finite attainment when one sign has only isolated maxima. Its implementation by ordinary exchanges uses a span condition. The [cyclic construction](cyclic-propagation.md) gives ordinary exchanges when the **negative** maxima are isolated in this orientation. Reversing the word and interchanging colors together preserves the orientation and the sign of the counts. Here we address the other sign. The opening result needs no rank test.

## Statement

Number $`L=2n`$ cells from zero through $`e=L-1`$. Write $`a,b`$ for the red and blue indicators of mass $`n`$ each, extended by zero. Define
```math
 [x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad
 F(j)=C(-j)=[b,a]_j,\quad m=\max C.
```
A contact is a knot where the count is $`m`$. Let
```math
 l=\min\{i:b_i=1\},\qquad r=\min\{i:a_{e-i}=1\},\qquad
 h=\min(l,r),\qquad D=e-l-r .
```
We assume $`h\ge1`$. Any negative contact $`-j`$ has
```math
 \max(l,r)\lt j\le D .
 \tag{1}
```
Indeed $`C(j)-F(j)=\sum_{i=0}^{j-1}(a_i-a_{e-i})`$ by cancellation of the red autocorrelation. This is positive through the longer solid run. The upper bound follows from the extreme blue and red positions.

Let $`V_s`$ add $`a_t-a_i`$ at cell $`i`$ for each on-board neighbor $`t=i\pm s`$. Each column uses the original coloring, preserves mass and is inward wherever nonzero. Write
```math
 B_x(k)=[x,b]_k-[a,x]_k,\qquad
 Q(x,y)(k)=[x,y]_k+[y,x]_k .
```
The exact overlap change for red increment $`x`$ is $`B_x(k)-[x,x]_k`$. Overlaps interpolate affinely between grid knots, so strict descent at contacts for sufficiently small positive parameters suffices, by slack at the other knots. The continuous formulation then rules out attainment at this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Theorem.** Suppose some $`W=\sum_{i=1}^h w_i V_i`$ with **all** $`w_i>0`$ satisfies, at each positive contact $`k`$,
```math
 B_W(k)\lt0\quad\text{or}\quad
 \big(B_W(k)=0\text{ and }[W,W]_k>0\big).
 \tag{2}
```
Then there is a balanced profile in the box with smaller peak. For **ordinary distance exchanges** it suffices that the transfer
```math
 T_*=\mathbf e_l-\mathbf e_{e-r}
 \tag{3}
```
belong to the real span of $`V_1,\ldots,V_e`$, where $`\mathbf e_i`$ is a cell basis vector. No transfer is needed if no negative run has width at least $`4h`$, with width measured from first to last knot.

For isolated positive contacts $`V_1`$ has strictly negative slope. In fact by the [ordinary boundary identity](monotone-runs.md#two-boundary-formulas) it is
```math
 2\big(C(k-1)+C(k+1)-2m\big)
 +b_k+a_{e-k}-b_{k-1}-a_{e-k+1}\le-2 .
```
Thus one can take $`w_1=1`$ and the other weights sufficiently small. For $`D>0`$ and $`C(D)=0`$, we have $`V_D=T_*`$ since the sole blue followed by red at that distance uses the two extreme cells. Equivalently, the first blue run has length at least $`r+1`$ and the last red run has length at least $`l+1`$. Indeed a pair at distance $`D`$ starts at some $`i\le l+r`$. For $`i\lt l`$ its destination must be red to avoid a positive count, and for $`i>l`$ its source must be blue.

## More choices for the transfer

For negative contacts use positive magnitudes and let $`R(j)`$ be the largest integer $`v`$ with $`F=m`$ on $`[j-v,j+v]`$. Set
```math
 J=\{j:F(j)=m,\ R(j)\ge2h\}.
```
For nonempty $`J`$, choose a nonnegative integer $`d`$ with
```math
 d\lt j-R(j),\qquad d+\max(l,r)+j\le e
 \qquad(j\in J).
 \tag{4}
```
Zero works by (1). We may use any finite sum
```math
 T=\sum_{x,y} c_{xy}(\mathbf e_x-\mathbf e_y),\qquad c_{xy}>0,
```
where $`x`$ is blue in $`[l,l+d]`$ and $`y`$ is red in $`[e-r-d,e-r]`$. Put
```math
 M_T(u)=\sum_{x,y}c_{xy}(a_{x+u}+b_{y-u}) .
```
Require for every $`j\in J`$ and $`0\le v\le R(j)-h`$ that
```math
 M_T=0\text{ on }[j-v,j+v]\quad\Longrightarrow\quad
 M_{T_*}=0\text{ there}.
 \tag{5}
```
This is automatic if $`l`$ occurs among the blue cells used and $`e-r`$ among the reds, even in different pairs. It also holds if $`M_T(j)>0`$ for every $`j\in J`$. Use the span condition on $`T`$ in place of (3) for ordinary exchanges.

**Direct implementation.** For any $`D-d\le s\le D`$ with $`C(s)=0`$, all unlike pairs at distance $`s`$ are blue followed by red. They have the required supports since $`e-r-l=D`$. Thus any sum of those columns passing (5) gives ordinary exchanges with nonnegative weights directly.

## The polynomial move

Take $`u>0`$ small. For $`J`$ empty just use $`uW`$. Otherwise let $`N=1+\max_{j\in J} R(j)`$ and use
```math
 X(u)=uW+u^3 T+\sum_{s=h+1}^N u^{7(s-h)}V_s .
 \tag{6}
```
All movements are inward and balanced, so the box holds. If a signed representation in the ordinary columns is needed, write $`X(u)=\sum_s z_s(u)V_s`$. All coefficients tend to zero. Since $`\sum_s V_s=n(b-a)`$, the nonnegative weights $`1/n-z_s(u)`$ give the complement with the same peak. [Complement construction](exchange-distances.md#all-real-distances-in-the-first-order-test)

We prove that the first nonzero change at each contact has negative coefficient. Condition (2) handles all positive contacts at degrees one and two. For the negative ones call a degree survived if all changes through it are zero.

### Slopes and products

Write $`\Delta_s f(j)=f(j-s)+f(j+s)-2f(j)`$. For $`s\le j,L-j`$ the ordinary identity at a negative contact becomes
```math
 \begin{aligned}
 B_{V_s}(-j)={}&2\Delta_s F(j)
 +\sum_{i=0}^{s-1} b_i(a_{j+i}-a_{j-s+i})
 \\ &+\sum_{i=0}^{s-1} a_{e-i}(b_{e-j-i}-b_{e-j+s-i}).
 \end{aligned}
 \tag{7}
```
For $`p+q\le j,L-j`$ a corresponding ordered product is
```math
 \begin{aligned}
 -[V_p,V_q]_j={}&\Delta_p\Delta_q F(j)
 \\ &+\sum_{i=0}^{p-1} b_i
 (\Delta_q a_{j+i}-\Delta_q a_{j-p+i})
 \\ &+\sum_{i=0}^{q-1} a_{e-i}
 (\Delta_p b_{e-j-i}-\Delta_p b_{e-j+q-i}).
 \end{aligned}
 \tag{8}
```
Use both orders in mixed products, since the autocorrelation of the move has the same value on the two signs. To see (8), apply the ordinary difference operator at distance $`p`$ to blue, obtaining $`-V_p`$, and at distance $`q`$ to red, obtaining $`V_q`$. Compared with the full-line differences, the first has corrections $`b_i,-b_i`$ at $`i,i-p`$ on the left. The second has corrections $`a_{e-i},-a_{e-i}`$ at right depths $`i,i-q`$. These are the only ends that can contribute. Corrections cannot meet, since on the same end their separation is at most $`p+q-1`$ and on opposite ends at least $`L-p-q+1`$. This gives (8).

For $`s\le h`$ both sums in (7) vanish. Thus the first degree is nonpositive, and survival forces radius at least $`h`$. In that case $`j-h`$ is a negative contact magnitude greater than $`h`$ by (1), and $`j+h\le D`$. Hence (8) applies for $`p,q\le h`$. Both sums vanish and the first term is nonpositive since the single-step samples at distances $`p,q`$ all have count $`m`$. Equality requires both new samples at distance $`p+q`$ to have count $`m`$. As all weights are positive, the survivors at degree two are exactly $`J`$. This also proves the claim when $`J`$ is empty.

### What a transfer detects

Fix $`j\in J`$ and put $`R=R(j)`$. By (4), $`x-j\lt l`$ and $`y+j>e-r`$ for each transfer pair. This gives
```math
 B_T(-j)=-M_T(j)\le0 .
```
On survival, $`a_{x+j}=b_{y-j}=0`$. In particular $`[T,T]_j=0`$. Indeed an opposite-sign product between entries of $`T`$ at distance $`j`$ would require a blue followed by a red there, or the reverse. The first possibility contradicts these zeros. The second would need $`x-y=j`$, impossible since $`x-y\le2d-D\lt j`$. Entries of the same sign are within $`d\lt j`$ of one another.

For $`1\le t\le R`$ we now have
```math
 Q(T,V_t)(j)=M_T(j-t)+M_T(j+t).
 \tag{9}
```
In fact $`x+j,y-j`$ are on the board by (4), blue and red respectively. Their differences $`V_t(x+j),-V_t(y-j)`$ count the red and blue neighbors, with missing neighbors contributing zero. The terms at $`x-j,y+j`$ vanish even if on the board, since $`x-j+t\lt l`$ and $`y+j-t>e-r`$. Thus all the mixed contributions in the change have favorable signs. At degree four, (9) with $`W`$ forces $`M_T=0`$ through distance $`h`$ from $`j`$ on survival. The square of $`T`$ at degree six was handled above.

### All later degrees

For a constituent ordinary column set
```math
 E(s)=1\quad(s\le h),\qquad E(s)=7(s-h)\quad(s>h).
```
When $`s\le h`$ keep its positive multiplier $`w_s`$. We induct in increasing degree. At each surviving contact the terms considered at that degree will all be nonpositive. Thus a zero coefficient forces equality separately for each term, even when degrees coincide.

* Survival of an ordinary slope at $`s`$ will force radius at least $`s`$ and vanishing of each contributing boundary sample in (7).
* Survival of an ordered product at $`p,q`$ will force radius at least $`p+q`$.
* Survival of the transfer products through $`t`$ will force $`M_T=0`$ on $`[j-t,j+t]`$ by (9). These products occur at $`3+E(t)`$, after the corresponding slopes. Thus $`t\le R`$ when the term is reached.

Here is the timing needed for the first two claims. For a slope take $`s>h`$ and for a product put $`s=p+q`$ with at least one distance exceeding $`h`$. Before the term we already have radius at least $`s-1`$. For slopes this follows from the preceding slope. For products decrease a distance exceeding $`h`$ by one, giving a product of strictly lower degree. The short cases were proved at degrees one and two.

Before either term we also have
```math
 a_{j+l+v}=b_{e-r-j-v}=0\qquad (|v|\le s-h-1).
 \tag{10}
```
For $`s=h+1`$ the transfer slope already gives this by (5). Otherwise the transfer product at $`t=s-h-1`$ has occurred earlier. For slopes $`3+E(t)\lt E(s)`$. For products $`3+E(t)\lt E(p)+E(q)`$. Indeed if both distances exceed $`h`$ the difference between $`E(p)+E(q)`$ and $`E(t)`$ is seven. If only $`q>h`$, then $`t\le q-1`$ and $`E(q)-E(t)\ge6`$, and likewise with the roles reversed. Now use (5) with $`s-h-1\le R-h`$.

In (7) every positive sample in the first sum with $`b_i=1`$ vanishes by (10), since $`l\le i\le s-1`$. The second sum works the same way starting at $`r`$. Thus the slope is nonpositive. Equality forces the two counts at distance $`s`$ to be maximal and all subtracted samples with nonzero multipliers to vanish as well.

For (8) the two single slopes have been survived. The leading term in (8) is therefore nonpositive and equality forces both counts at distance $`s`$ to be maximal. In the first sum a nonzero multiplier requires $`l\le i\le p-1`$. Then $`q\le s-l-1`$, so all three samples in $`\Delta_q a_{j+i}`$ are zero by (10). In the subtracted difference the center $`a_{j-p+i}`$ is zero by (7) at $`p`$, making that difference nonnegative. The second sum has exactly the same signs with $`r`$ in place of $`l`$ and the center $`b_{e-j+q-i}`$ zero by (7) at $`q`$.

This proves the induction. A contact of radius $`R`$ cannot survive the slope at $`R+1\le N`$. The proof handles both a loss of count and a nonzero boundary sample, without any affine hypothesis on the counts of the other sign.

## Exact checks and scope

Run `python3 -I -O -B check_outer_blue_red.py` here. The [checker](check_outer_blue_red.py) uses $`w_s=16^{1-s}`$ and expands the polynomial by direct correlation. Among 66,196 oriented balanced words through 20 cells there are 150 with $`J`$ nonempty. Of these 142 pass (2), including 76 without adjacent positive maxima. For those 142 words the checker verifies the cell move (3) at 1,102 contacts. In 48 instances the first decrease comes **after** the slope of the transfer.

On 96 words $`V_D=T_*`$. On a further 20 words the sum of available zero-count columns as in the direct implementation uses both extreme cells. Another 14 pass (5) without using both. These 130 ordinary constructions include 92 words with every cell covered by maximizing pairs and 58 with adjacent positive maxima. On the remaining twelve of the 142 we make only the profile claim in this count.

The following four words have complete endpoint coverage. No single distance has strictly negative slope at every contact. The [two-sign directions](both-signs.md) are outside the ordinary span on each. Their difference is a multiple of $`V_e`$, so the rank check for one handles every affine combination. The checker verifies actual nonnegative weights, balance, the box and every signed knot at $`u=1/16`$, omitting directions above the last degree needed for leading decreases.

* `1100100100000000111111111001001110` has peak eight, negative magnitudes five through eighteen and positive contacts at two, five, six, eight and nine. The ordinary rank is 32. With $`T=V_{30}`$ the leading change at $`-12`$ is $`-u^{10}`$ from a transfer product. At $`-11`$ it is $`-u^{14}`$. The latter remains the unique maximizing knot at the tested parameter.
* `1100000100000011111110011010111100` has ordinary rank 31 and positive contacts at two through four. With $`T=V_{29}`$ the product with $`W`$ gives $`-17u^4/8`$ at $`-11`$.
* `11000001001101111010` has rank 18. Here $`C(D)>0`$ and the sum $`V_{13}+V_{14}+V_{15}`$ works.
* `100100010000011111111010010110` has rank 28 and isolated positive maxima at one and four. At $`-10`$ a product of ordinary columns gives $`-u^8`$.

**Comparison.** The [short-range theorem](opposite-end-exchanges.md) gives the radius $`2h`$ obstruction to those distances alone. The [end transfers](end-depths.md) and [unequal red ends](two-long-exchanges.md) use the other extreme displacement. The new steps here use (9) to force the zeros for the inner blue and red boundaries, then schedule the longer columns so that their products cannot reverse the sign. The [campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) comparison covered both branches, open reviews, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching ordinary exchange result there. These are author checks. The existence of a suitable initial move and transfer in general, unrestricted exchange descent, finite attainment and the exact constant remain open.
