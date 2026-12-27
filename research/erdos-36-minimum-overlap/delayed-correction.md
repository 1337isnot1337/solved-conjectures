# Delaying the correction on tied runs in Erdős #36

**Partial theorem. Independent mathematical review pending.** With matching end colors, suppose the one-cell exchange has nonpositive slope at every maximizing shift. Let $`p`$ be the shorter end run length. Read inwards from each end to its **second** color change, measuring distances from the edge of the board. Take $`q`$ to be the least of these two distances and $`2p+1`$.

**Finite attainment requires at least six signed shifts left after removing the first and last $`q-1`$ shifts from each run of zero slopes among the maxima.** If both end runs have length at most $`q`$, there must be survivors on both signs, hence a run of at least $`2q+1`$ consecutive maxima on **each** sign and at least $`4q+6`$ maxima in total.

There is a stronger necessary condition on the average of the surviving slope rows. It must be constant on all cells within distance $`q`$ of the other color, with positive probability near a cancelling pair of jumps. We give a linear test for implementing the improvement by **ordinary distance exchanges**. It is automatic at full rank. The examples include seven words where the [jump weights](jump-layers.md) cannot work. Every cell in each word occurs in a maximizing pair.

The argument allows arbitrarily many unpaired ties. It also works with opposite ends under the two local hypotheses below. The universal exchange question, finite attainment and the constant remain open.

## The test

Use the [jump notation and identities (3)–(4)](jump-layers.md#slope-and-first-distance-to-an-interaction). The red and blue indicators $`a,b`$ on cells $`0,\ldots,e=L-1`$ each have mass $`n=L/2`$ and are zero elsewhere. Name the first color red. Put
```math
 [v,w]_k=\sum_i v_iw_{i+k},\qquad C(k)=[a,b]_k,\qquad
 m=\max C,\quad K=\{k:C(k)=m\}.
```
Adding $`x`$ to red changes the overlap by $`B_x(k)-[x,x]_k`$ where
```math
 G_k(i)=b_{i+k}-a_{i-k},\qquad B_x(k)=G_k\cdot x.
```
Let $`J_i=a_i-a_{i-1}`$ at internal cuts $`1\le i\lt L`$, zero elsewhere. Write $`I`$ for its support, $`l=\min I`$, $`h=\max I`$ and $`T_j=[J,J]_j`$. Let $`D_c=\mathbf e_{c-1}-\mathbf e_c`$ for internal cuts, and $`V_1=\sum_{i\in I}J_iD_i`$.

A contact means a member of $`K`$. In calculations at a negative contact reverse the board and all vectors, keeping color names, to work at $`j=|k|`$. In this orientation
```math
 \begin{aligned}
 B_{D_c}(j)&=J_{c+j}+J_{c-j}+a_0\mathbf1_{c=j}+b_e\mathbf1_{c=L-j},
 \\ B_{V_1}(j)&=2T_j+a_0J_j+b_eJ_{L-j}=T_j-\ell_j,
 \\ \ell_j&=2m-C(j-1)-C(j+1).
 \end{aligned}
 \tag{1}
```
Assume $`T_j\le0`$ at every contact, and whenever $`T_j=\ell_j=0`$ assume $`a_0J_j=b_eJ_{L-j}=0`$. With matching ends these are exactly the stated one-cell condition by (1). With opposite ends they are the two hypotheses used in [the jump theorem](jump-layers.md#which-distances-must-balance).

Let $`Z=\{k\in K:B_{V_1}(k)=0\}`$. Each of its members is interior to a run of contacts. Mark any contact with a pair of jumps at distance $`j`$, or with either boundary term $`a_0J_j,b_eJ_{L-j}`$ nonzero. Every member of $`K\setminus Z`$ is marked. A mark in $`Z`$ needs pairs of both product signs. Put
```math
 d(k)=\min_{u\in K\setminus Z}|k-u|,\qquad
 r(k)=\min_{u\text{ marked}}|k-u|.
```
Thus $`0\le r(k)\le d(k)\lt\min(j,L-j)`$. Through distance $`d(k)`$ in both directions we stay in the same run of contacts, since its endpoints lie outside $`Z`$.

Choose **any** integer depth $`2\le c\le q`$, ignoring a missing second cut when defining $`q`$. Put
```math
 H=\{k\in K:d(k)\ge c\},\qquad
 F_s=\bigcup_{i\in I}[i-s,i+s-1]\cap\{0,\ldots,e\},\quad F_0=\varnothing .
```
The set $`H`$ consists of the surviving shifts after the stated deletions at depth $`c`$. The set $`F_s`$ consists of the cells within distance $`s`$ of the opposite color.

**Theorem.** Suppose a balanced vector $`z`$ supported on $`F_c`$ satisfies
```math
 B_z(k)\le0\quad(k\in H),\qquad
 B_z(k)\lt0\quad(k\in H,\ r(k)\lt c).
 \tag{2}
```
Then there is a balanced profile in the box with strictly smaller maximum over all real lags. There is no sign restriction on individual entries of $`z`$. The [span condition](#ordinary-exchanges) suffices for implementation on the original word.

Equivalently, to resist this test there must be a probability $`\lambda`$ on $`H`$ with
```math
 \sum_{k\in H}\lambda_k G_k(i)=\gamma\quad(i\in F_c),\qquad
 \sum_{k\in H:\ r(k)\lt c}\lambda_k>0 .
 \tag{3}
```
Indeed the strict inequalities can be replaced by upper bounds of minus one by scaling. The alternative for that linear system on balanced changes is exactly (3).

### Counting the survivors

Take an extreme probability in (3) by maximizing the second sum on the polytope given by the first condition. On its support the row differences have rank one less than the support size by extremality. The [five-tie determinant and dilation argument](five-ties.md#a-denominator-bound-for-two-kinds-of-rows) applies without change. Its dilation vector is supported on $`F_1\subseteq F_c`$ and every shift used is interior. Thus the denominator of $`m/n`$ divides the sum of the primitive integer weights. At finite attainment the [ratio interval used there](five-ties.md#notation-and-precise-statements) forces denominator at least 155. Through five columns the absolute determinant is at most 160, and the only possible denominator in that range, 155, is ruled out by the parity and squared length calculation there. This proves the count and in fact requires at least six distinct rows on balanced changes.

If $`0,e\in F_c`$, both [balanced dilation moves](both-signs.md#two-moves-on-the-original-cells) are supported there together with $`F_1`$. Their average slopes under (3) vanish. By equation (2) of that argument at interior contacts,
```math
 \sum_{k>0}\lambda_k(1-a_k+a_{e-k})
 =\sum_{j>0}\lambda_{-j}(1+a_j-a_{e-j})=m/n ,
```
using zero weights off $`H`$ and summing only over board magnitudes. Both signs therefore occur. Each survivor has $`c`$ contacts on either side. On each sign count the $`c`$ contacts before the first survivor and the $`c`$ after the last, as well as all survivors. This gives the opening bounds.

## Construction

For a pair of weights $`f,g`$ on the jumps write
```math
 L_s(f,g)=\sum_{i\in I}J_i(f(i)D_{i-s+1}+g(i)D_{i+s-1}).
```
Omit a cut if it lies outside $`1,\ldots,L-1`$. Define $`Y_1=V_1`$ and for $`s\ge2`$ put
```math
 Y_s=\begin{cases}
 L_s(1,1)&s\le p,
 \\ L_s(i-\alpha_s,\beta_s-i)&s>p,
 \end{cases}
 \quad
 \alpha_s=l\mathbf1_{l\lt s},\quad
 \beta_s=L-(L-h)\mathbf1_{L-h\lt s}.
 \tag{4}
```
The notation in the second line specifies functions of $`i`$. For $`s\le p`$ no cuts are missing. Through $`s=c`$ the only possible missing cuts are the left one at $`l`$ and the right one at $`h`$, by the second-change bound. Their weights are zero.

Let $`W_s=0`$ through $`s=c-1`$, and $`W_c=z`$. For $`s>c`$ put
```math
 u_i=J_i z_{i-c},\qquad v_i=-J_i z_{i+c-1},\qquad
 W_s=L_s(u_i-u_l,v_i-v_h),
 \tag{5}
```
extending $`z`$ by zero. Only the outer cell values at depth $`c`$ are used in (5). Under reversal the jump at $`i`$ becomes $`-J_i`$ at $`L-i`$, the two functions interchange, and the basis transfers reverse sign. The construction is therefore valid in both orientations.

Take
```math
 X_1=V_1,\quad X_s=\epsilon\delta^{s-2}(Y_s+\theta W_s)\quad(s\ge2),
 \qquad x(t)=\sum_{s=1}^{N}t^s X_s .
 \tag{6}
```
Choose small positive $`\delta,\theta,\epsilon,t`$ in that order. We will show that the first nonzero overlap change at a contact is negative at the degree
```math
 n(k)=\begin{cases}
 d(k)+1&d(k)\lt c,
 \\ c&k\in H,\ B_z(k)\lt0,
 \\ r(k)+1&k\in H,\ B_z(k)=0 .
 \end{cases}
 \tag{7}
```
Take $`N=\max_{k\in K}n(k)`$. In the last case $`r(k)\ge c`$ by (2).

Every layer is balanced and supported on $`F_s`$. On $`F_s\setminus F_{s-1}`$ the vector $`Y_s`$ is strictly inward. Each contributing jump is a nearest jump with no intervening change, and each retained weight in (4) is positive. This holds also for $`V_1`$. The first change of each moving cell therefore points inward for sufficiently small $`\theta`$. This gives the box condition for small $`t`$.

## Why the earlier changes vanish

At degree $`\nu`$ the overlap change is
```math
 B_{X_{\nu}}(k)-\sum_{s+t'=\nu}[X_s,X_{t'}]_k .
 \tag{8}
```
First take $`\nu\le c`$, leaving aside the term involving $`z`$ at equality. Suppose $`\nu\le d(k)+1`$. Every lag at distance strictly less than $`\nu-1`$ belongs to $`Z`$. In particular all the corresponding $`T`$ and boundary terms vanish.

For $`\nu=1`$ use (1) directly. For the slope of $`Y_\nu`$ at larger degrees, (1) groups the pair terms at the outer distances $`j\pm(\nu-1)`$. The multiplier of a pair $`i,w`$ with $`w-i=j+(\nu-1)`$ is $`g(i)+f(w)`$, and at $`w-i=j-(\nu-1)`$ it is $`f(i)+g(w)`$, times $`J_iJ_w`$ in either case. In (4) these sums depend only on $`w-i`$. They equal 2 with constant weights and $`\beta_\nu-\alpha_\nu\pm(w-i)`$ respectively with affine weights. Omitted cuts have zero weight here. Thus the slope vanishes when both outer contacts are also in $`Z`$.

**Products through degree $`c`$.** At least one factor is from a layer of index at most $`p`$, because $`c\le2p+1`$. It is a sum of translates of $`V_1`$ on the whole integer line. For the other factor we may include omitted cuts with their zero weights. For two constant-weight layers, expansion with the two entries of each $`D_i`$ yields only linear combinations of $`T_{j+v}`$ for $`|v|\le \nu-1`$. For one affine layer we must group the two orders of the product.

To see the cancellation, write the affine layer as a sum over offsets $`\eta=\pm(s-1)`$ of $`J_i w_\eta(i)D_{i+\eta}`$, with $`w_- = f`$ and $`w_+ = g`$. The constant layer uses offsets $`\xi=\pm(t'-1)`$, with zero used just once for index one. Fix a jump pair $`i,w`$, $`w>i`$. Pair the placement of offsets $`\eta,\xi`$ at $`i,w`$ with the placement $`-\xi,-\eta`$ in the reverse product. Their shifted cut separations agree, so the two products of basis transfers agree. The weight sum $`w_\eta(i)+w_{-\eta}(w)`$ depends only on $`w-i`$. Every contributing pair has $`|w-i-j|\le \nu-1`$, as the two entries at each cut add at most one to the offset difference. Since $`j>\nu-1`$, there is no diagonal or reversed pair. This proves that the product sum vanishes whenever the outer contacts are in $`Z`$ as well.

It follows that (8) vanishes before (7) through degree $`c`$, and if $`k\in H`$ its value at $`c`$ is just $`\epsilon\delta^{c-2}\theta B_z(k)`$. This proves the middle case of (7).

For a contact still tied after degree $`c`$, put $`r=r(k)\ge c`$. No jump separation or effective boundary hit occurs at any magnitude strictly between $`j-r`$ and $`j+r`$. Through degree $`r`$ all products vanish by support alone, since cells of $`F_s,F_{t'}`$ at lag $`j`$ require a jump separation differing from $`j`$ by at most $`s+t'-1`$. All subsequent slopes through degree $`r`$ vanish by (1), (4) and (5).

## The leading coefficient

In either remaining case write $`\nu=n(k)`$ and $`R=\nu-1`$. For $`\nu=1`$ the claim is immediate from the definition of $`d(k)`$. For $`\nu\ge2`$, the inner lags through distance $`R-1`$ belong to $`Z`$. Write $`d_\pm=j\pm R`$.

For $`\nu\ge3`$, divide (8) by $`\epsilon\delta^{\nu-3}`$ and take $`\epsilon`$ down to zero. With $`Q(x,y)=[x,y]_j+[y,x]_j`$ the limit is
```math
 -Q(V_1,Y_R+\theta W_R)+\delta B_{Y_{\nu}+\theta W_{\nu}}(j).
 \tag{9}
```
For $`\nu=2`$ the square instead gives $`-[V_1,V_1]_j=T_{d_-}+T_{d_+}`$ by $`T_j=0`$. If this vanishes we use the slope of $`Y_2+\theta W_2`$.

First set $`\theta=0`$. For $`\nu>c`$ the two outer pair formulas for the slope and mixed product in [the jump proof, (7)–(9)](jump-layers.md#the-weights-on-the-first-pairs) apply directly. A missing outward transfer of a closer pair would have to start at the first jump or finish at the last. Indeed if $`i\le R`$ for its left jump, any earlier jump would give a separation strictly between $`d_-`$ and $`j`$. The right argument is reflected. For $`\nu\le c`$ we have already justified the missing cuts and grouped the inner terms to zero. Thus in both ranges the outer pair sums for $`B_{Y_\nu}`$ and $`-Q(V_1,Y_R)`$ use the multipliers above, at layers $`\nu`$ and $`R`$ respectively. In the product only the outermost entries can realize these two separations. The minus sign on the product gives the same signs as in the slope.

For the mixed product the affine multiplier of $`T_{d_-}`$ is strictly positive if there are any such pairs. Equality would force $`d_-=h-l`$, $`l\lt R`$ and $`L-h\lt R`$. If $`a_0=1`$ the boundary hit at $`h=d_-+l`$ contradicts the inner zero window. If $`b_e=1`$ use $`L-l=d_-+(L-h)`$. Otherwise the board starts blue and ends red so $`j\le h-l-1`$, impossible. All other product multipliers are positive.

Consequently if either outer $`T`$ is negative we have strict decrease, choosing $`\delta`$ small before $`\theta`$ in (9). If both vanish but either outer contact lies outside $`Z`$, the slope of $`Y_\nu`$ is strictly negative. Indeed at that contact the two boundary terms in (1) sum to $`-\ell\lt0`$. Each is zero or minus one. Each nonzero term is multiplied by a positive weight, since the target cut $`j`$ or $`L-j`$ is present. The other outer contact supplies no positive boundary terms. This proves the first case of (7), and handles the same alternatives in the last case.

### How a delayed correction reaches the rest of a run

The remaining case has $`R=r(k)\ge c`$, $`B_z(k)=0`$, and both outer contacts in $`Z`$. At least one is marked. Put $`D=R-c+1`$. Then $`k-D,k+D`$ are in $`H`$ because each has a window of radius $`c-1`$ inside the zero window of radius $`R`$. At least one is within distance $`c-1`$ of a mark. Hence
```math
 P=B_z(k-D)+B_z(k+D)-2B_z(k)\lt0 .
 \tag{10}
```
We claim that in the oriented calculation
```math
 -Q(V_1,W_R)=B_{W_{R+1}}(j)=P.
 \tag{11}
```
In (9) the terms independent of $`\theta`$ vanish, leaving $`\theta(1+\delta)P`$.

For the proof use $`G_j`$ also at exterior indices. By the two symmetric shifts in (10),
```math
 P=\sum_x z_x\big(G_j(x-D)+G_j(x+D)-2G_j(x)\big).
```
Telescope the left difference into $`G_j(y-1)-G_j(y)`$ for $`x-D+1\le y\le x`$ and the right difference into the negatives for $`x+1\le y\le x+D`$. For a jump $`i`$ with $`i-c\le x\le i+c-1`$, every cut $`y`$ here lies between $`i-R`$ and $`i+R`$. Formula (1) for the difference still holds in this range. The two other exterior cuts $`-j,L+j`$ are out of reach. Boundary terms at $`j,L-j`$ cannot contribute, since the effective hits are absent at every magnitude from $`j-R`$ through $`j+R`$.

The jump terms also vanish for $`|y-i|\lt R`$ by the definition of $`r(k)`$. Thus the only possible terms are
```math
 \begin{aligned}
 &z_{i-c}(J_{i-R+j}+J_{i-R-j}),
 \\ &-z_{i+c-1}(J_{i+R+j}+J_{i+R-j}).
 \end{aligned}
 \tag{12}
```
Sum over $`i\in I`$. This counts each nonzero contribution once even for intersecting neighborhoods. A left extreme fixes $`i=x+c`$, and a right extreme fixes $`i=x-c+1`$. If another jump puts the same cut strictly inside its range, the contribution vanishes.

Using $`J_i^2=1`$, (12) is exactly the outer pair formula with weights $`u_i,v_i`$ from (5), before omitting cuts. Subtracting $`u_l,v_h`$ changes the sum by $`-(u_l+v_h)(T_{d_-}+T_{d_+})=0`$. The missing outward terms now have weight zero as above. This proves the slope identity and also the product identity for $`R>c`$ by the outermost-entry calculation. For $`R=c`$, $`D=1`$ and direct expansion gives
```math
 -Q(V_1,z)=\sum_x z_x(J_{x+j}+J_{x-j}-J_{x+1+j}-J_{x+1-j}).
```
These are precisely the two telescoped differences with no boundary terms. This finishes (11).

There are finitely many contacts, so the successive small parameter choices work simultaneously. All inactive integer knots have slack, and overlaps interpolate linearly between knots. The resulting strict decrease on the real line excludes finite attainment by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Ordinary exchanges

Let $`V_s(i)`$ be the sum of $`a_u-a_i`$ over on-board neighbors at distance $`s`$, and $`S`$ the span of the $`L-1`$ distance columns. Test just the layers used in (6).

* For $`s\lt c`$ require $`Y_s\in S`$. Through $`p`$ this holds automatically. For $`2\le s\le p`$, $`Y_s=V_s-2V_{s-1}+V_{s-2}`$ with $`V_0=0`$, by taking the second difference of the neighbors. The end runs are constant through the required distances, so a missing neighbor can equivalently repeat the end color.
* For $`s\ge c`$ take $`Y_s,W_s`$ separately. Require representatives in $`S`$ agreeing outside $`F_{s-1}`$ and in slopes at all $`k`$ with $`n(k)\ge s`$.

Use the representatives in (6). The first nonzero change of each cell is unchanged. Products through degree $`c`$ involve only unaltered layers. At a contact with $`n(k)>c`$ any product correction through degree $`n(k)`$ vanishes because one factor is now supported a layer earlier. It would require a jump separation differing from $`j`$ by at most $`n(k)-2\lt r(k)`$. The required slopes are also preserved.

Write $`x(t)=\sum_j c_j(t)V_j`$ with coefficients tending to zero. Since $`\sum V_j=n(b-a)`$, the ordinary weights $`1/n-c_j(t)`$ are nonnegative for small $`t`$ and implement the complementary profile. This reflects all lags and preserves the peak. [Complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test)

## Checks and limitations

Run `python3 -I -O -B check_delayed_correction.py` here. The [exact checker](check_delayed_correction.py) chooses slopes minus one in (2) where strictness is required and zero elsewhere, by elimination in increasing cell order with free variables zero. Representatives are found in increasing distance order by the same rule. It checks the first nonzero coefficient at every contact and moving cell. For the nine words below it also checks the entire exchange at $`\epsilon=1/64`$, $`\delta=1/4`$, $`\theta=1/16`$, including the nonnegative coefficients, complementary heights, mass, box and exact peak. The lag is before complementation.

| Word | Rank | Depth | $`t`$ | Peak lag | Leading change there |
|---|---:|---:|---:|---:|---:|
| `111000111110100000000111` | 20 | 3 | $`2^{-4}`$ | 9 | $`-11t^3/256`$ |
| `11000000110011111010` | 19 | 2 | $`2^{-8}`$ | −8 | $`-t^2/1024`$ |
| `11000000011110101110` | 18 | 2 | $`2^{-4}`$ | −7 | $`-t^2/1024`$ |
| `11000000011101011110` | 18 | 2 | $`2^{-4}`$ | −6 | $`-t^2/1024`$ |
| `10100000110011111100` | 19 | 2 | $`2^{-8}`$ | −8 | $`-t^2/1024`$ |
| `10001010000111111100` | 18 | 2 | $`2^{-4}`$ | −7 | $`-t^2/1024`$ |
| `10000101000111111100` | 18 | 2 | $`2^{-4}`$ | −6 | $`-t^2/1024`$ |
| `10000001111011111000` | 18 | 2 | $`2^{-4}`$ | −8 | $`-5t^3/2048`$ |
| `100000011111111011110010000001` | 27 | 2 | $`2^{-4}`$ | 9 | $`-t^2/1024`$ |

On the first word even arbitrary balanced changes on $`F_1`$ cannot decrease every marked zero slope while keeping the other zero slopes nonpositive. The five rows at $`-4,4,8,9,10`$ sum to zero on $`F_1`$ with weights $`2,2,1,2,1`$. At depth three $`H`$ is empty and the unadjusted layers are translates of the first move. The normalized peak falls from $`1/2`$ to $`2199019458475/4398046511104`$. Rows two through seven are the six failures of the earlier [jump screen through twenty cells](jump-layers.md#checks-and-scope). All examples have ratios above the known upper bound.

Repeating each cell of the first word twice or three times gives an obstruction (3) at depth two or three respectively, with the same weights on the scaled lags. Thus a fixed shallow test can fail even when an ordinary improvement exists. For a longer propagation check, repeat each cell of the last word $`f=2,3,4,6,9`$ times. The checker verifies profile changes through degree $`2f+1`$ at depths $`2,f+1,2f+1`$, using $`\delta=2^{-12}`$, $`\theta=2^{-24}`$, $`\epsilon=2^{-65}`$.

The [earlier five-tie test](five-ties.md) counted zero slopes before these deletions. The [paired-run result](surviving-magnitudes.md) can count magnitudes under different hypotheses. The [jump proof](jump-layers.md) required strict inequalities at the original marked zeros using only weights on individual jumps. Here the correction can redistribute mass across separate jump neighborhoods after earlier products have been accounted for. See the [source comparison](review.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278). Independent review of the argument and checks is pending.
