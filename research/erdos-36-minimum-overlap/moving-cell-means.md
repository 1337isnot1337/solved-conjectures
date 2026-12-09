# Second-order descent on first-order-flat overlap intervals

On a balanced 34-cell partition, four consecutive shifts tie for the maximum in each of three runs. Every cell is an endpoint of a maximizing pair. For the changes of cell means specified below, every inward perturbation that is nonincreasing to first order must be exactly flat to first order on **both** $`[8,9]`$ and $`[-9,-8]`$. One combination of distance exchanges lowers the peak throughout both intervals at second order and lowers the full peak. The construction extends to arbitrarily long runs on both signs, with a prescribed mean in each dilated unit cell.

**Partial theorem, independent review pending.** There is an exact test for a native change of means that leaves the peak at its old value, followed by a midpoint-odd distance correction at those means. A polynomial rank condition below gives a sufficient test at arbitrarily small amplitudes, including cases where the initial midpoint rows vanish. For a full-support change one corollary handles runs of any length on both signs under a reciprocal-polynomial hypothesis and a condition on which edges survive on opposite signs. Existence of such a change for every finite partition remains open. [Previous first-order test](adjacent-contacts.md) · [Exact verifier](check_moving_means.py) · [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11)

## An exact test after the cell means move

Let $`a_i\in\{0,1\}`$ be the balanced word on $`L=2n`$ cells. For any native profile $`f`$ extend both $`f`$ and its on-board complement $`b^f=1-f`$ by zero. Write $`C_f(k)=\sum_i f_i b^f_{i+k}`$, $`m=\max C_a`$ and $`K=\{k:C_a(k)=m\}`$ for the **integer** maximizers. The overlap at a real shift is affine between successive grid knots. A balanced box-valued competitor with peak below $`m`$ excludes attainment at the word $`a`$. [Haugland and the Swinnerton-Dyer reduction](https://arxiv.org/abs/1609.08000)

Use the spaces $`S`$ of native distance directions and $`O`$ of forward-minus-backward columns of the **original word**. An even within-cell step function taking values in $`S`$, plus an odd one taking values in $`O`$, has a signed distance expansion on the same rational subdivision. Each such expansion is balanced over the board. [Distance-span identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell)

Take a nonzero inward $`v\in S`$, set $`M=\{i:v_i\ne0\}`$ and write $`O_M=\{u\in O:u_i=0\text{ off }M\}`$. Assume
```math
L_v(k)=\sum_i v_i(b^a_{i+k}-a_{i-k})\le0\quad(k\in K),\qquad
A_v(k)=\sum_i v_i v_{i+k}\ge0\quad(k\in K,\ L_v(k)=0).
```
At every sufficiently small $`\epsilon>0`$ the native profile $`f=a+\epsilon v`$ has peak at most $`m`$. Its exact contacts at height $`m`$ are the knots
```math
T=\{k\in K:L_v(k)=A_v(k)=0\}
```
and the intervals with left endpoint in $`E=\{k:k,k+1\in T\}`$. This follows from $`C_f=C_a+\epsilon L_v-\epsilon^2 A_v`$ at the finitely many native knots. The cells in $`M`$ are strictly fractional. If $`T`$ is empty the native change already suffices.

For nonempty $`T`$ and fixed such $`\epsilon`$, a midpoint-odd correction with values in $`O_M`$ strictly lowers the full peak from $`m`$ **if and only if** both conditions hold.

1. Some $`u\in O_M`$ satisfies $`H_k(f)\cdot u\lt0`$ for every $`k\in E`$, where
```math
H_k(f)_i=b^f_{i+k+1}-b^f_{i+k}+f_{i-k-1}-f_{i-k}.
```
2. There are finitely many $`z_\ell\in O_M`$ with $`\sum_\ell A_{z_\ell}(k)>0`$ for every $`k\in T`$.

For necessity, denote the correction across cells at internal coordinate $`x`$ by $`h_x`$. At a native knot the overlap drops by the sum of the products of the corrections in the two cells, integrated in $`x`$. The matrix $`Q=\int_0^1 h_x h_x^{\mathsf T}\,dx`$ is positive semidefinite with range in $`O_M`$. Write it as $`\sum_\ell z_\ell z_\ell^{\mathsf T}`$ by spectral decomposition. The sum of its entries on the $`k`$th diagonal gives condition 2. On an entire tied unit interval the integrated change is $`H_k(f)\cdot\int_0^1 xh_x\,dx`$. Indeed the quadratic term integrates to zero by midpoint reflection on the two triangles of the cell square. Strict descent throughout the interval gives condition 1. [Plateau area formula](README.md#necessity)

For sufficiency use $`p(x)=-1`$ on the first half of each cell and $`p(x)=1`$ on the second. Add to $`p(x)u`$ the sum of $`q_\ell(x)z_\ell`$ with midpoint-odd dyadic step functions on disjoint supports in the middle half. For a large power of two $`r`$, place two adjacent pulses $`+r^3,-r^3`$ of width $`1/(2r^4)`$ for each $`\ell`$ in the second quarter and reflect with opposite signs in the third. The functions have zero integral on each half, squared norm $`2r^2`$, and primitives bounded by $`1/(2r)`$. Native autocorrelations of the resulting direction are $`A_u+2r^2\sum_\ell A_{z_\ell}`$, positive on $`T`$ for large $`r`$. At $`k+s`$ with $`k\in E`$, the first variation is $`\min(s,1-s)H_k(f)\cdot u`$ plus a sum of the small primitives multiplied by $`-H_k(f)\cdot z_\ell`$. The error vanishes outside the middle half. Within it the tent is at least $`1/4`$, so a common large $`r`$ gives strict negativity for all $`0\lt s\lt1`$. If $`E`$ is empty use $`u=0`$. The original slack, the strict linear decrease or the positive native autocorrelation now gives strict improvement at each fine knot for a sufficiently small positive correction amplitude $`\eta`$. The box holds because all changed cells are fractional. Affine interpolation treats the intervals between fine knots. This adapts the existing fixed-parent waveform construction to the distance subspace of the binary word. [Fixed-parent proof](README.md#sufficiency) · [Fang, §2](https://hexagonmath.org/pdf/2612.00872v1#page=2)

Both changes can be realized together by **ordinary nonnegative** distance coefficients on the original partition, with the final two colors interchanged. To see the order of choices, write $`v=\sum_j\beta_j V_j`$ in native columns. Reserve coefficients $`1/(2n)`$ at every nonzero native distance and $`1/(2nd)`$ at every positive grid distance less than $`L`$ on a subdivision of factor $`d`$, adding the coefficients wherever they coincide. Each allocation contributes half the complement direction $`1-2a`$. Choose $`\epsilon`$ small enough to subtract $`\epsilon\beta_j`$ using the native reserve, independently of $`d`$. After choosing $`d`$ and the signed expansion of the odd correction, the grid reserve permits its subtraction at every sufficiently small $`\eta`$. The resulting profile is the complement of $`f+\eta h`$, whose overlap has the same peak by reflection. [Complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test)

## How the midpoint inequalities change with the means

Differencing the row at $`f=a+\epsilon v`$ gives
```math
H_k(f)=H_k(a)+\epsilon J_k(v),\qquad
J_k(v)_i=v_{i+k}-v_{i+k+1}+v_{i-k-1}-v_{i-k}.
```
For $`j\ge0`$ the opposite interval has left endpoint $`-j-1`$. For $`0\le j\lt L`$, direct substitution gives
```math
J_{-j-1}(v)=J_j(v),\qquad H_j(f)-H_{-j-1}(f)=-e_j-e_{L-1-j},
```
where $`e_i`$ is the coordinate vector. The boundary terms come from extending the board indicator by zero.

Group the members of $`E`$ by their outward magnitudes $`j`$, corresponding to intervals from magnitude $`j`$ to $`j+1`$. Let $`U`$ be the subspace of $`O_M`$ satisfying $`u_j+u_{L-1-j}=0`$ at every magnitude represented on both signs. On $`U`$ choose one representative row per magnitude. If a square minor using **all** the representative rows of $`H(a)+\epsilon J(v)`$ on $`U`$ is a nonzero polynomial, then condition 1 holds for every sufficiently small positive $`\epsilon`$. Indeed that minor has only finitely many roots and the row map is then onto. Assign value minus one to each representative. Its partner has the same value. In particular it suffices that the rows $`J_j(v)`$ are independent on $`U`$, by the leading coefficient of such a minor. Condition 2 still concerns the fixed space $`O_M`$ and the fixed contact set $`T`$.

### A fixed direction on the half grid

The same calculation gives a short exact test for a single direction $`w=v+tpu`$, with $`t>0`$ the relative size of the odd part. Write $`Z=\{k\in K:L_v(k)=0\}`$. There exist $`u\in O_M`$ and $`t>0`$ such that an inward $`w`$ of this form lowers the full peak at every sufficiently small positive amplitude **if and only if** there is a vector $`u\in O_M`$ with all three properties.

- $`A_u(k)>0`$ for $`k\in T`$.
- $`H_k(a)\cdot u\le0`$ whenever $`k,k+1\in Z`$.
- $`J_k(v)\cdot u\lt0`$ whenever $`k,k+1\in T`$ and $`H_k(a)\cdot u=0`$.

Indeed the half-grid first variation is the interpolation of the native slopes plus $`t\min(s,1-s)H_k(a)\cdot u`$. Expanding once about $`a`$ and once about $`a+\epsilon v`$ gives the exact autocorrelations
```math
\begin{aligned}
A_w(k)&=A_v(k)+t^2 A_u(k),
\\ 2A_w(k+1/2)&=A_v(k)+A_v(k+1)-tJ_k(v)\cdot u
              -t^2[A_u(k)+A_u(k+1)] .
\end{aligned}
```
At a half-shift the product of the two odd signs is minus one on both halves. At a maximizing knot with zero first variation a strict infinitesimal improvement requires positive autocorrelation. The first formula therefore forces the first property, and the half-grid slopes force the second. At an edge in the third property both endpoint autocorrelations of $`v`$ vanish, while both of $`u`$ are positive. The second formula forces the strict sign of $`J_k(v)\cdot u`$. Conversely these signs suffice for all small positive $`t`$. The first variation stays strictly negative at the midpoints where the native slope sum is negative. At a zero-sum midpoint with vanishing odd first variation, the first nonzero term in the second formula is either the positive native sum or the strictly positive linear term in $`t`$. All remaining zero-slope native knots have positive autocorrelation for small $`t`$. The strict inward signs of $`v`$ on $`M`$ give the box signs, and the finite half grid gives a common amplitude. Complementing gives ordinary distance coefficients as above.

## A reciprocal-polynomial criterion for two signs

Suppose $`M`$ consists of consecutive sites $`s,\ldots,s+d`$ and $`O_M`$ contains all vectors there perpendicular to $`\sigma_i=1-2a_i`$. Global odd rank $`L-1`$ suffices since $`O\subseteq\sigma^\perp`$. Assume $`\lvert k\rvert\le d`$ for all $`k\in T`$ and that **no** outward magnitude in $`E`$ occurs on both signs. Different magnitudes can occur on either sign. Put
```math
P(z)=\sum_{i=0}^d v_{s+i}z^i,\qquad P^*(z)=z^dP(1/z).
```
If the monic greatest common divisor of $`P,P^*`$ is $`z-1`$ or $`z^2-1`$, then ordinary distance exchanges strictly lower the peak. This covers such runs of arbitrary length, whatever the opposite counts do outside the residual set.

For the proof, encode a vector on the same interval as $`W(z)=\sum_{i=0}^d u_{s+i}z^i`$. Put $`B_j=\sum_i(v_i u_{i+j}-u_i v_{i+j})`$. The coefficient of $`z^{d+j}`$ in $`P^*W-W^*P`$ is $`B_j`$. We have $`B_0=0`$, $`B_{-j}=-B_j`$ and $`J_j(v)\cdot u=B_{j+1}-B_j`$. Hence the kernels for the $`d`$ rows $`J_0,\ldots,J_{d-1}`$ and for the polynomial equation $`P^*W=W^*P`$ coincide.

In fact the rank is determined for any such real $`P`$. Let $`G`$ be the monic greatest common divisor, $`g=\deg G`$, $`P=GR`$ and $`G^*=\xi G`$ with $`\xi\in\{1,-1\}`$. Here reversal of $`G`$ and $`R`$ uses their respective degrees. Both endpoints of $`P`$ are nonzero, so reciprocal reversal preserves the common factors with multiplicity and the displayed symmetry of $`G`$ follows by reversing twice. As $`R`$ and $`R^*`$ are coprime, the equation forces $`W=RQ`$ with $`\deg Q\le g`$. Substitution gives $`z^gQ(1/z)=\xi Q(z)`$, and every such $`Q`$ works. The dimension of this kernel is $`\lfloor g/2\rfloor+1`$ for $`\xi=1`$ and $`\lfloor(g+1)/2\rfloor`$ for $`\xi=-1`$. Since $`v`$ is balanced, $`z-1`$ divides $`G`$. The kernel is one-dimensional exactly for the two monic factors specified above. In either case it is spanned by $`v`$.

The map onto the $`d`$ unsigned rows is thus surjective even after restriction to $`\sigma^\perp`$. Subtract a multiple of the kernel vector $`v`$ from any preimage, using $`\sigma\cdot v=\sum_i\lvert v_i\rvert>0`$. The rows present in $`E`$ come from distinct members of this independent list because their two magnitudes are at most $`d`$. This proves condition 1 by the polynomial-minor argument. For condition 2 take $`z_1=\lvert v\rvert`$, coordinatewise. It belongs to $`O_M`$ since $`\sigma\cdot\lvert v\rvert=\sum_i v_i=0`$, and its autocorrelation is positive at every distance up to $`d`$. The use of polynomial reversal and common factors for aperiodic correlations is classical. [Jaganathan and Hassibi](https://arxiv.org/abs/1610.02620)

## Two forced intervals in a 34-cell word

Use `1100010000011111111101100001101000`, indexed from zero. The maximum eight occurs at positive shifts $`2,3,4,5,7,8,9,10`$ and negative shifts $`-7,-8,-9,-10`$. All 34 cells occur as maximizing endpoints. Take $`v=\sigma`$ on $`M=\{0,5,6,7,16,24,27,30,32,33\}`$ and zero elsewhere. In the indicated order the native slopes are
```math
(-2,-1,-2,-2,-3,0,0,-3,-2,0,0,-2).
```
The native autocorrelations vanish at the four zero-slope knots, giving $`T=\{-9,-8,8,9\}`$. The rows $`H_8(a)`$ and $`H_{-9}(a)`$ vanish on **all** of $`M`$. An inward change with mean $`v`$ is supported on $`M`$. Its first variations at reflected offsets in either of these intervals sum to zero by the two zero endpoint slopes and the vanishing row. If the change is weakly decreasing there, both variations are zero at every offset. This obstruction holds for general inward shapes with these means. [Reflected-offset identity](adjacent-contacts.md#exact-test-at-a-prescribed-weak-mean-direction)

Take $`u=-1`$ at $`16,24,30,33`$ and zero elsewhere. Both distance ranks are 33 and $`v\in S`$, $`u\in O_M`$. At the two edges $`J_k(v)\cdot u=-4`$, so each row at the moved means evaluates to $`-4\epsilon`$. At all four native contacts $`A_u=1`$. A **single fixed direction** suffices here. Take $`w=v-u/2`$ on the first half of each cell and $`v+u/2`$ on the second. On the two forced intervals $`L_w`$ vanishes throughout. The autocorrelation $`A_w`$ is $`1/4`$ at their endpoints and $`3/4`$ at their midpoints, positive throughout by interpolation. At every other maximizing half-grid knot the first variation is strictly negative.

At amplitude $`1/2`$ the full normalized peak of $`a+w/2`$ is $`127/272`$, down from $`8/17`$, with maximizers exactly $`\pm8,\pm9`$. At amplitude $`1/2048`$ an exact nonnegative half-grid distance expansion gives the complementary profile and a normalized decrease of $`1/285212672`$. The verifier checks every coefficient, cell height and signed grid knot. These example peaks exceed Haugland's published upper bound. [Exact checks](check_moving_means.py) · [Haugland](https://arxiv.org/abs/1609.08000)

For any integer $`e\ge1`$ repeat each cell $`e`$ times, along with $`v,u`$, writing the repeated vectors as $`v',u'`$. The columns at distances $`ej`$ repeat the original native and odd columns. Inside each **new** cell use $`w'=v'\pm u'/(2e)`$ with the minus sign on the first half. Its new unit-cell means are precisely $`v'`$. For an integer shift $`ek+t`$, $`0\le t\lt e`$, any native slope or autocorrelation of repeated vectors is $`e-t`$ times its old value at $`k`$ plus $`t`$ times its old value at $`k+1`$. Both $`H_{ek+t}(a')\cdot u'`$ and $`J_{ek+t}(v')\cdot u'`$ equal their respective old row values at $`k`$, since each neighbor changes exactly once per block. Here $`a'`$ denotes the repeated word.

On the scaled forced intervals, $`A_{v'}=0`$ and $`A_{u'}=e`$ at each native knot. At the intervening half-knots the mixed term in $`A_{w'}`$ is $`-J_{ek+t}(v')\cdot u'/(4e)=1/e`$. The purely odd term there is $`-1/(4e)`$ since the two halves have opposite signs. Thus the autocorrelation alternates between $`1/(4e)`$ and $`3/(4e)`$ and remains strictly positive everywhere. Outside those intervals every old maximizing edge has a strictly negative sum of endpoint slopes. The sum at a dilated adjacent pair is at most the old sum, because each old nonpositive slope has coefficient at least one. A positive midpoint correction is at most its old size, and a nonpositive correction preserves strict negativity. The native knots outside the forced intervals also have strictly negative slopes wherever the old peak is attained. A small amplitude therefore lowers the whole peak. Conversely, rescaling any weakly decreasing inward shape with the prescribed new means gives the original coarse means $`v`$. Its first variation must vanish throughout both scaled forced intervals. Each original four-knot run now has $`3e+1`$ consecutive maximizing knots, including on both signs, and each forced interval contains $`e+1`$ consecutive zero-slope native knots.

**Attribution and scope.** Fang's fixed-mean fractional refinement theorem and weighted reflection obstruction, and the earlier research proofs of the plateau area, distance spans and first-order-flat intervals, supply the ingredients cited above. The moving-mean test, its unsigned-rank criterion and the second-order exchange across the two forced intervals are submitted for independent review. The bounded comparison covered the two permanent branches, both #36 review PRs and the cited primary literature. The statement that every finite partition admits an improving exchange and the exact value of Erdős's constant remain open. [Fang](https://hexagonmath.org/pdf/2612.00872v1) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
