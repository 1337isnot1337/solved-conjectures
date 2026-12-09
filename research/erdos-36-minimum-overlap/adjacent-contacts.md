# Lowering the overlap between consecutive tied shifts

Let $`a`$ be a balanced binary word of length $`L=2n`$, with red heights $`a_i`$ and blue heights $`b_i=1-a_i`$ on the board. Extend both by zero. In unit-cell coordinates write $`C(k)=\sum_i a_i b_{i+k}`$, $`m=\max_k C(k)`$ and $`K=\{k:C(k)=m\}`$. The real overlap is affine between integer shifts. A balanced fractional competitor with peak below $`m`$ excludes the original partition from attaining the limiting ratio. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Partial theorem, independent review pending.** Suppose a distance direction moves every cell strictly inward and has nonpositive first variation at all maximizing shifts. Suppose also that the forward-minus-backward distance columns defined below have rank $`2n-1`$. If pairs of consecutive zero-slope contacts occur on at most one sign, ordinary distance exchanges lower the full peak. The same conclusion holds on both signs when $`m/n\lt1/2`$ and the opposite count never drops as either member of such a pair moves one unit farther from zero. The runs of maximizing shifts can have arbitrary length. A criterion below also applies when some cells stay fixed or the rank is smaller.

## What a distance exchange can do on the two halves of a cell

At integer distance $`j`$, let $`F_j(i)`$ equal $`a_{i+j}-a_i`$ if the neighbor is on the board, and zero otherwise. Define $`B_j(i)`$ using $`i-j`$. Put
```math
V_j=F_j+B_j,\qquad D_j=F_j-B_j,\qquad
S=\mathop{\mathrm{span}}\{V_j\},\qquad O=\mathop{\mathrm{span}}\{D_j\}.
```
The real-distance direction $`V_s`$ has the same two on-board contributions at position $`i+x`$ for $`0\lt x\lt1`$. A signed combination is admissible at small positive scale if its values point inward, meaning nonpositive on red and nonnegative on blue. Every signed distance exchange has total mass zero on the full board. On a rational subdivision with $`N`$ small cells of each color, the sum of the positive integer-grid distance directions is $`N(1-2a)`$. Consequently a signed expansion with coefficients $`\beta_s`$ gives the complement of the perturbed profile using ordinary coefficients $`1/N-\epsilon\beta_s\ge0`$ for sufficiently small $`\epsilon>0`$. Taking the complement reflects the overlaps and preserves their maximum. [Complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test)

Write $`w_x`$ for the vector of directions across the native cells at coordinate $`x`$. Its even part under $`x\mapsto1-x`$ takes values in $`S`$ and its odd part in $`O`$. Conversely, **every** such step function with a common finite subdivision is a signed distance combination. Rational cuts use distances on the same rational grid.

Indeed, starting from $`V_j`$, the forward contribution to $`V_{j+t}`$ changes by $`F_{j+1}-F_j`$ when $`x>1-t`$, and the backward contribution changes by $`B_{j+1}-B_j`$ when $`x\lt t`$. Reflection swaps the indicators, proving the inclusions. For $`0\lt t\le1/2`$ one also gets
```math
V_{j+t}+V_{j+1-t}-V_j-V_{j+1}
=(\mathbf{1}_{x>1-t}-\mathbf{1}_{x\lt t})(D_{j+1}-D_j).
```
Summing in $`j`$ from zero realizes each $`D_j`$ with this odd mask. Differences of the masks realize all reflected pairs of intervals. The [even-mask identity](cell-transfers.md#applying-exchanges-on-part-of-every-cell) realizes the even part in the same way. Board edges are included in the on-board definitions of $`F_j,B_j`$.

For a native vector $`v`$ put
```math
L_v(k)=\sum_i v_i(b_{i+k}-a_{i-k}),\qquad A_v(k)=\sum_i v_i v_{i+k}.
```
For within-cell directions these denote the corresponding integrals. The exact change is $`\epsilon L_w-\epsilon^2 A_w`$. Write $`v=\int_0^1 w_x\,dx`$ and $`u=\int_{1/2}^1 w_x\,dx-\int_0^{1/2}w_x\,dx`$. Thus $`v\in S`$, $`u\in O`$ and the two half-cell averages are $`v-u,v+u`$. Define the row
```math
H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
```
Replacing $`w`$ by its two half-cell averages preserves the first variation at **every integer and half-integer**. At these shifts the factors multiplying the direction are constant on each half cell. On the resulting half-step profile the whole formula is
```math
L_w(k+h)=(1-h)L_v(k)+hL_v(k+1)+\min(h,1-h)\,H_k\mathbin{\cdot}u,\qquad 0\le h\le1.
```
The forward shifted color sees the terminal portion of length $`h`$ of the source cell and the backward shifted color sees its initial portion. This gives the indicated plus sign between the two color differences. The row is the earlier [midpoint-odd functional for fractional parents](README.md#a-test-on-the-parent-grid). Here the mean of each binary cell changes, and the attainable odd vector is constrained to $`O`$.

## Exact test at a prescribed weak mean direction

Fix an inward $`v\in S`$ such that $`L_v\le0`$ on $`K`$. Let $`M=\{i:v_i\ne0\}`$, $`Z=\{k\in K:L_v(k)=0\}`$ and $`E=\{k:k,k+1\in Z\}`$. There is a single inward distance direction with this mean, strictly negative first variation in every open unit interval of old maximizers, and positive $`A_w(k)`$ at all $`k\in Z`$, **if and only if** the following two conditions hold.

1. Some $`u\in O`$ supported on $`M`$ satisfies $`H_k\cdot u\lt0`$ for every $`k\in E`$.
2. There are finitely many pairs $`s_j\in S,o_j\in O`$, supported on $`M`$, for which both $`s_j-o_j`$ and $`s_j+o_j`$ point inward, and
```math
\sum_j \big(A_{s_j}(k)+A_{o_j}(k)\big)>0\qquad(k\in Z).
```

At most $`\lvert Z\rvert`$ pairs suffice. The theorem gives a rational subdivision for the direction and strictly lowers the full peak at every sufficiently small positive amplitude. A shape whose midpoint first variation vanishes can sometimes descend there at second order. Such a move can still be possible when this test fails. The [moving-mean calculation](moving-cell-means.md) gives an exact half-cell test for second-order descent across forced-flat intervals and an example where the peak falls on two such intervals at once.

For necessity, an unchanged binary cell forces the whole inward direction there to vanish. The half-cell averages give condition 1 by evaluating at the midpoints. At each native shift the two points in the autocorrelation have the same within-cell coordinate. Pairing reflected pieces with values $`s_j-o_j,s_j+o_j`$ gives condition 2 after absorbing the square roots of their total widths into the directions. A conic combination in $`\mathbb R^{\lvert Z\rvert}`$ needs at most $`\lvert Z\rvert`$ generators. To see this, take a linear dependence among more generators and subtract the largest multiple that keeps all coefficients nonnegative and removes one. Repeat until the remaining generators are independent.

For sufficiency, if $`Z`$ is empty take $`w=v`$. Otherwise let $`p`$ be the number of pairs. Choose $`\tau>0`$ small enough that $`v-\tau\sum_j s_j`$ is inward. This uses the strict inward signs of $`v`$ on $`M`$. Take a small positive rational $`\delta\lt1/p`$. In the interior construction below, use each scaled pair $`(\tau s_j/\delta,\pm\tau o_j/\delta)`$ with fraction $`\delta/2`$ for each orientation. Use the constant pair $`((v-\tau\sum_j s_j)/(1-p\delta),0)`$ for the rest. The two halves separately have mean $`v`$ under these proportions, since the odd parts average to zero. The mean of their native autocorrelations includes
```math
\frac{\tau^2}{\delta}\sum_j\big(A_{s_j}(k)+A_{o_j}(k)\big)
```
and a remainder bounded as $`\delta`$ tends to zero.

Use $`v-\eta u`$ on the first quarter of each cell and $`v+\eta u`$ on the last quarter. A sufficiently small $`\eta>0`$ preserves the box signs. Divide the second quarter into equal short periods. Use the stated proportions in each period on that quarter and use the partner of each piece at its reflected position in the third quarter. The full-cell mean is exactly $`v`$. At native shifts the correlations from the outer quarters are bounded. The interior contribution diverges positively on $`Z`$ as $`\delta`$ tends to zero, so fix one $`\delta`$ making each total positive.

If the two middle quarters carried the constant $`v`$, the first variation at $`k+h`$ would be the interpolation of the endpoint slopes plus
```math
\eta\min(h,1-h,1/4)\,H_k\cdot u .
```
On old maximizing intervals with both endpoints in $`Z`$ this is strictly negative for $`0\lt h\lt1`$. On the others the interpolation is at most $`-c\min(h,1-h)`$ for a common $`c>0`$, whenever such intervals exist. Choose $`\eta`$ small enough to retain strict negativity there. Restoring the actual middle quarters gives no error on the outer quarters in $`h`$. In the middle the error is uniformly bounded by a constant times the period length, since each full period has mean $`v`$ on either side. Choose the periods short enough for the strictly negative maximum on the compact middle interval at all old maximizing intervals. If there are no such intervals this choice is unnecessary. The even and odd identities realize the resulting step direction. Every knot on its finite grid now has either original slack, strictly negative first variation, or zero slope and strictly positive autocorrelation. A common small amplitude and affine interpolation prove full-peak descent.

There is a simpler version of condition 2 whenever the coordinatewise absolute value $`\lvert v\rvert`$ belongs to $`O`$. It then suffices and is necessary that at each $`k\in Z`$ two moved cells of the **same color** lie at distance $`\lvert k\rvert`$. Take $`s=v,o=\lvert v\rvert`$. Their two half profiles change only one color each, and
```math
A_v(k)+A_{\lvert v\rvert}(k)=2\sum_{i:\,a_i=a_{i+k}}\lvert v_iv_{i+k}\rvert ,
```
where both indices are on the board. Without such a pair each product at that shift is nonpositive for every inward shape with these means. If every cell moves strictly inward, the pair is automatic at a zero-slope contact. Indeed each red-to-blue pair at that shift contributes strictly negatively to the first variation, a blue-to-red pair contributes zero, and only a same-color pair can offset the loss.

The midpoint obstruction also identifies whole intervals that a weak first variation must leave flat. If condition 1 fails, there is a probability $`\lambda`$ on $`E`$ such that $`\sum_k\lambda_k H_k`$ vanishes on all members of $`O`$ supported on $`M`$. This is the finite alternative for strict linear inequalities on a subspace. For any inward distance shape with mean $`v`$ put $`U(h)=\int_{1-h}^1 w_x\,dx-\int_0^h w_x\,dx`$. This vector lies in that subspace by reflection. The same comparison of initial and terminal integrals gives
```math
L_w(k+h)+L_w(k+1-h)=L_v(k)+L_v(k+1)+H_k\cdot U(h).
```
On the support of $`\lambda`$ the two native slopes vanish. If $`L_w`$ is nonpositive on all the old maximizing intervals, the weighted sum of the left sides is zero at every $`h`$. Consequently $`L_w`$ vanishes identically on every interval carrying positive weight. A successful fixed direction with these means must have strictly positive quadratic autocorrelation on each of those entire intervals. Fang’s Proposition 2 uses the same cancellation at reflected offsets for refinements that preserve the means of fractional parent cells. Here orthogonality is imposed only on the attainable odd distance changes on the moved cells. The two endpoint slopes account for the change of native means. [Fang, Proposition 2](https://hexagonmath.org/pdf/2612.00872v1#page=2)

## Finding the forced contacts without prescribing the means

The two conditions can be tested at one mean direction per word. Take the cone of all $`v\in S`$ with $`\sigma_i v_i\ge0`$ and $`L_v(k)\le0`$ on $`K`$, with $`\sigma_i=1-2a_i`$. Solve the linear program
```math
\max\ \sum_i x_i+\sum_{k\in K}y_k,\qquad
0\le x_i,y_k\le1,\qquad \sigma_i v_i\ge x_i,\qquad -L_v(k)\ge y_k\quad(k\in K),\qquad v\in S .
```
Here the coordinate inequalities on $`i`$ apply to every board cell. Every inequality of the cone that can be strict can be made strict simultaneously. Sum one witness per such inequality, then scale up until each positive margin is at least one. Consequently at any optimum the cells $`M_*`$ with $`x_i=1`$ are exactly those that can move, and the contacts $`Z_*`$ with $`y_k=0`$ have zero slope for **every** weak native direction. The optimizing $`v_*`$ moves all of $`M_*`$ and has exactly these zero contacts. This also handles a cone consisting only of zero.

Compared with any other choice of means, the test at $`v_*`$ allows all its supported vectors and requires inequalities at a subset of its contacts. Thus some weak mean passes both conditions if and only if $`v_*`$ does. At full odd rank, $`\lvert v_*\rvert\in O`$ as shown below. The aligned check then only asks for a same-color pair in $`M_*`$ at each forced contact. The remaining test is another linear feasibility problem, with $`u\in O`$ supported on $`M_*`$ and $`H_k\cdot u\le-1`$ at each adjacent pair in $`Z_*`$. An empty list of pairs imposes no inequalities.

Failure of the midpoint test at $`v_*`$ forces the intervals carrying the separating probability to stay flat to first order for **every** inward distance direction with nonpositive first variation on all the old real contacts. In the reflection identity above its mean is supported on $`M_*`$ and its native slopes vanish on $`Z_*`$. If the aligned test fails instead, separation of the cone generated by the correlation vectors from the open positive orthant gives a probability $`\nu`$ on $`Z_*`$ satisfying
```math
\sum_{k\in Z_*}\nu_k\big(A_s(k)+A_o(k)\big)\le0
```
for every admissible pair $`s,o`$ supported on $`M_*`$. Any inward distance shape whose native first variations are nonpositive then has nonpositive weighted native autocorrelation on $`Z_*`$, by pairing its reflected pieces. Its weighted overlap on those maximizing knots is at least $`m`$ at every admissible amplitude. Shapes with a positive native first variation, and paths with higher-order changes to the means, require separate analysis.

## An explicit direction for one sign and a necessary condition on both signs

Let $`\sigma_i=1-2a_i`$. Each opposite-color pair at distance $`j`$ contributes the same signed entry at both endpoints to $`D_j`$, so $`O\subseteq\sigma^\perp`$. At rank $`L-1`$ this is equality. It then contains both $`\mathbf1`$ by balance and $`\lvert v\rvert`$ since $`\sigma\cdot\lvert v\rvert=\sum_i v_i=0`$.

Let $`p_i`$ count the red-before-blue pairs on the whole board having endpoint $`i`$, and $`q_i=n-p_i`$ the blue-before-red pairs. Counting each forward and backward neighbor gives
```math
D=\sum_{j=1}^{L-1}D_j=q-p,\qquad p=(n\mathbf1-D)/2,\qquad q=(n\mathbf1+D)/2 .
```
For $`k\ge0`$ there is an exact signed identity
```math
H_k\cdot p=kC(k+1)-(k+1)C(k).
```
To verify it, write $`P_i=\sum_{t\lt i}a_t`$ with the sum over board cells, and use $`p_i=P_i+(n-i)a_i`$ on the board. Extend both summands by zero. Write $`A(k)=\sum_i a_i a_{i+k}`$, $`R=L-1-k`$ and take $`0\le k\lt L`$. Shifting the two differences in $`H_k`$ onto the prefix gives $`H_k\cdot P=A(k)-C(k+1)-n a_R`$. The right boundary term comes from extending the prefix by zero. For $`y_i=(n-i)a_i`$ the quantity $`\sum_i(y_i b_{i+k}+a_i y_{i+k})`$ equals $`\sum_{i=0}^R(n-i)a_i-kA(k)`$. Its forward difference is $`H_k\cdot y`$. Add the two formulas and use $`A(k+1)-A(k)=-a_R-C(k+1)+C(k)`$. This proves the identity, including the last on-board step. Outside the board both correlations vanish. Spatial reflection gives the corresponding identity for $`-q`$ at negative intervals.

In particular $`H_k\cdot p=-m`$ at **every** consecutive positive pair of maximizing knots. At every consecutive negative pair $`H_k\cdot(-q)=-m`$. When $`\mathbf1\in O`$ and every cell moves, condition 1 follows at once if all pairs in $`E`$ have the same sign. There can still be arbitrarily many maximizing shifts on the other sign.

For an interval between outward magnitudes $`j,j+1`$ on either sign define $`h_k=b_j+a_{L-1-j}`$ for $`k=j\ge0`$ and $`h_k=a_j+b_{L-1-j}`$ for $`k=-j-1`$. Directly $`H_k\cdot\mathbf1=-h_k`$ on the positive sign and $`+h_k`$ on the negative sign. Together with the incidence identity this gives, on either maximizing interval,
```math
H_k\cdot D=2m-nh_k .
```
At such an interval $`h_k`$ is also one plus the outward change of the **opposite** count. This follows by differencing $`C(j)-C(-j)=\sum_{i\lt j}a_i-\sum_{i\ge L-j}a_i`$ over board cells. Thus if all $`h_k\ge1`$ on $`E`$ and $`2m\lt n`$, the single vector $`D\in O`$ gives strict negativity on both signs. This proves the partial theorem at the start. Its first-order assertion in this last case does not require $`\mathbf1\in O`$.

More precisely, suppose all cells move, $`\mathbf1\in O`$ and condition 1 fails. Finite separation gives a probability $`\lambda`$ on $`E`$ with $`\sum_k\lambda_k H_k`$ orthogonal to $`O`$. Testing against $`\mathbf1`$ and $`D`$ yields
```math
\sum_{k>0}\lambda_k h_k=\sum_{k\lt0}\lambda_k h_k=m/n .
```
Both signs must occur, and at least $`1-2m/n`$ of the probability lies on intervals where the opposite count drops. These restrictions apply to a potential finite extremizer satisfying the rank and strict-inward weak-mean hypotheses. Existence of a suitable weak mean direction and the exclusion of every remaining two-sided configuration are open.

## Four consecutive zero-slope knots on a 34-cell word

Use the word `1111101000010000001010001111111100` with indices starting at zero. Its positive contacts are $`3,4,5,6,8`$ and its negative contacts are $`-8,-10,-11,-12,-13,-15`$. All 34 cells occur as endpoints of maximizing pairs. The peak is eight. Both $`S`$ and $`O`$ have rank 33. Choose the mean direction $`v`$ taking minus one on red cells $`0,1,11,24,26,27`$, plus one on blue cells $`8,14,15,16,17,21`$, and zero elsewhere.

In the contact order just given its native slopes are $`(0,0,0,0,-1,-1,-6,-4,-6,-4,-4)`$. At $`3,4,5,6`$ the native autocorrelations are $`(-1,0,-1,0)`$. Every profile symmetric inside each cell with means $`a+\epsilon v`$ therefore has average overlap **exactly** $`8+\epsilon^2/2`$ on each of $`[3,4],[4,5],[5,6]`$. This uses the [triangle area identity](cell-transfers.md#applying-exchanges-on-part-of-every-cell). At these means symmetric profiles fail on all three intervals at every positive admissible amplitude.

Take $`u=-\lvert v\rvert`$ and use $`v-u`$ on the left halves, $`v+u`$ on the right. The midpoint first variation on each of the three intervals is minus one. The autocorrelations at their four native knots are $`(4,2,2,4)`$. At $`\epsilon=1/8`$ the full normalized peak drops from $`8/17`$ to $`15/32`$, attained at $`7/2,4,5`$. At $`\epsilon=1/32768`$ the same direction also has an explicit nonnegative half-grid distance implementation of the complementary profile. The normalized decrease is $`1/9126805504`$. The verifier checks every half-grid height and every signed knot in exact arithmetic. These example ratios are above Haugland's published upper bound. [Exact verifier](check_adjacent_contacts.py) · [Haugland](https://arxiv.org/abs/1609.08000)

For the dilated word, repeat **each** unit-cell mean $`e`$ times and perform the left/right split inside each new unit cell. The signed step $`D_{ej}`$ repeats the entries of $`D_j`$, and the same holds for $`V_{ej}`$, so the dilated mean and odd vector remain available. At shift $`ek+t`$ with $`0\le t\lt e`$, every aligned slope or autocorrelation of a repeated vector is $`e-t`$ times its old value at $`k`$ plus $`t`$ times its old value at $`k+1`$. The midpoint row on a repeated vector has value $`H_k\cdot u`$, since each change of neighbor occurs at exactly one of the $`e`$ copies. The four zero-slope knots become $`3e+1`$ consecutive native zero-slope knots. Their split autocorrelations stay positive and all their intermediate half-knots have negative slope. Elsewhere on the old maximizing intervals the two adjacent dilated slopes have sum at most the corresponding old sum, so their midpoints also have negative slope. Thus a small amplitude works for every $`e`$ with the means prescribed on every unit cell. Each of the $`3e`$ intervening unit intervals retains the symmetric area obstruction.

The uniform inward direction has slope plus one at shift three, so the earlier uniform criterion does not apply. There is also a strictly inward mean meeting the one-sign theorem on this word. Start with $`\sigma`$ and multiply its entries at cells $`6,8,18,30`$ by two and at cell $`15`$ by three. The only zero-slope contacts are $`3,4,5,6`$ and the largest slope on the other contacts is minus five. Thus the theorem applies even though both signs have original four-member runs.

**Attribution and status.** The continuous formulation and the earlier midpoint functional are used as stated. Fang’s Theorem 1 treats fixed means with no active unit interval or one active unit interval, and Proposition 2 gives a weighted pointwise obstruction for several such intervals. The reflected-offset cancellation used here is already present there. The [earlier binary exchange note](cell-transfers.md) treats isolated zero-slope knots using symmetric shapes. The forward-minus-backward span, the two conditions on a weak mean, and the signed incidence formula are the deductions submitted here for independent review. The bounded comparison included the two permanent branches, both #36 review PRs, the primary papers, the formal statement and the switching-potential discussion. Neither the exact constant nor general finite nonattainment is resolved. [Fang](https://hexagonmath.org/pdf/2612.00872v1) · [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/) · [Switching potential](https://az9713.github.io/proof-foundry/) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
