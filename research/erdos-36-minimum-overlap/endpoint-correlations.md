# Endpoint exchanges at tied peaks in Erdős's minimum-overlap problem

**Partial theorem, independent review pending.** Consider a balanced binary partition whose first and last cells have opposite colors. Suppose a linear combination of native distance exchanges moves all cell means strictly inward without increasing any maximizing overlap to first order. If the shifts with zero first variation form one run of paired magnitudes, ordinary distance exchanges lower the full peak. The run can have any length. The first construction below also covers several runs and allows the cell-constant move to raise an old peak at second order. A second construction covers other configurations when strictly fractional means with nonincreasing peak have already been reached. [Exact checks](check_endpoint_correlations.py) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)

## A strictly inward weak direction

Use $`L=2n`$ cells, numbered from zero to $`e=L-1`$. Exchange the names of the colors if necessary so that $`a_0=1`$ and $`a_e=0`$. For board profiles extend the red and blue densities separately by zero. Put $`C_f(k)=\sum_i f_i(1-f_{i+k})`$ with both indices on the board, $`A_z(k)=\sum_i z_i z_{i+k}`$, $`m=\max C_a`$ and $`K=\{k:C_a(k)=m\}`$. A common subdivision has affine overlap between successive grid knots. Any balanced profile of peak below $`m`$ on this board gives a limiting ratio strictly below $`m/n`$ by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Let $`F_j(f)_i=f_{i+j}-f_i`$ if the neighbor is on the board and zero otherwise. Define $`B_j`$ with the neighbor at $`i-j`$. The native distance exchange and its orientation difference are $`V_j=F_j(a)+B_j(a)`$ and $`D_j=F_j(a)-B_j(a)`$, with spans $`S,O`$ respectively. Write $`L_d(k)`$ for the linear coefficient in
```math
 C_{a+\epsilon d}(k)-C_a(k)=\epsilon L_d(k)-\epsilon^2 A_d(k).
```
Assume $`d\in S`$, $`(1-2a_i)d_i>0`$ at every cell, and $`L_d(k)\le0`$ for all $`k\in K`$. Let $`Z`$ be the contacts with zero slope, and $`J=\{\lvert k\rvert:k\in Z\}`$. The following conditions suffice.

1. On every unit edge $`[k,k+1]`$ with both knots in $`Z`$ there is a **common** $`u\in O`$ with $`H_k\cdot u\lt0`$. Here $`H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}`$, with $`b`$ the extended blue profile. This condition is automatic for $`2m\lt n`$ if every such edge has its reflected edge at height $`m`$. The vector $`u=\sum_jD_j`$ then gives $`H_k\cdot u=2m-n`$ throughout this list. [Signed incidence identity](reflection-rates.md#a-refinement-for-paired-maximizing-intervals)
2. At every $`j\in J`$ except possibly its largest member, $`(a_j,a_{e-j})\ne(0,1)`$.

**Conclusion.** A single nonnegative combination of distance exchanges on a subdivision of the original word lowers the peak over all real shifts. For $`2m\ge n`$ a native mixture with the complement already suffices. An empty $`Z`$ gives ordinary native descent directly. [Complement mixture](reflection-rates.md#choosing-the-cell-means)

For the one-run assertion in the introduction suppose $`J`$ consists of consecutive integers and $`C_a(j)=C_a(-j)=m`$ throughout $`J`$. For $`P(j)=\sum_{i\lt j}(a_i-a_{e-i})`$ the cancellation of the two red autocorrelations gives $`C_a(j)-C_a(-j)=P(j)`$. At every member except the last, $`P(j)=P(j+1)=0`$, so $`a_j=a_{e-j}`$. Both conditions follow. This only requires the *zero-slope* magnitudes to form that run. Other original maximizing shifts can have strictly negative slope.

There is also a version that checks the initial move directly from the binary word. Suppose all maximizing magnitudes are paired. Let $`h`$ be the shorter of the monochromatic runs at the two ends. Suppose every cell has an opposite-colored neighbor within distance $`h`$. This last condition means that both end runs have length $`h`$ and each interior monochromatic run has length at most $`2h`$. Then ordinary distance exchanges lower the peak, with no restriction on the number or lengths of the maximizing runs.

Indeed take $`d=\sum_{s=1}^h V_s`$. Its signs are strictly inward by coverage. Write $`c_k=C_a(k)`$, $`U_k=c_k+c_{-k}`$ and $`\Delta_s^2 c_k=c_{k-s}+c_{k+s}-2c_k`$. At a paired magnitude $`k`$ the short-distance slopes are $`L_{V_s}(k)=\Delta_s^2 U_k`$ and $`L_{V_s}(-k)=2\Delta_s^2 c_{-k}`$. All these slopes are nonpositive. A zero slope of their sum forces the distance-one slope to vanish, so $`k+1`$ also maximizes on the corresponding sign. All original maxima are paired, hence $`P(k)=P(k+1)=0`$ and $`a_k=a_{e-k}`$. Every zero-slope magnitude meets condition 2 and the reflected edges give condition 1. [Short-distance formulas](opposite-end-exchanges.md#first-order-test-for-independently-placed-plateaus)

## Localizing the quadratic correction

For each $`j\in J`$ satisfying the endpoint condition, take
```math
 s_j=V_e+V_{e-j},\qquad o_j=D_e+D_{e-j},\qquad
 G_j(k)=A_{s_j}(k)+A_{o_j}(k).
```
The two directions $`s_j+o_j=2(F_e+F_{e-j})(a)`$ and $`s_j-o_j=2(B_e+B_{e-j})(a)`$ point inward. Their supports lie in the first and last $`j+1`$ cells respectively. Thus $`G_j(k)=0`$ for $`k>j`$. At $`k=j`$ only the two end-to-end products of these short supports matter. With $`h=a_j`$ and $`g=a_{e-j}`$ they give
```math
 G_j(j)=2\big[h(2-g)+(1-g)(1+h)\big].
```
This equals two when the two colors agree, eight for $`(h,g)=(1,0)`$ and zero for $`(0,1)`$. Proceed through the qualifying magnitudes in decreasing order. Add a sufficiently large integer multiple of each pair to its own pulse, thereby adding the *square* of that multiple times $`G_j`$ to the total. This makes the total $`B(k)`$ positive at that magnitude and preserves the values at all larger ones. If the largest magnitude $`q`$ is exceptional, every selected pair has $`G_j(q)=0`$ and hence $`B(q)=0`$.

The earlier inward-pulse theorem already implements positive covariance by changing the two halves of selected pieces within each cell. We give the details needed for a largest exceptional knot where the covariance above vanishes. Let $`p(s)`$ equal minus one on the first half of the cell and plus one on the second. Start with $`w^0(s)=d+\tau p(s)u`$. Choose $`\tau>0`$ small enough for strict inward signs. At a point $`k+h`$ of an originally flat unit interval, the first variation is the linear interpolation of the two native slopes plus $`\tau\min(h,1-h)H_k\cdot u`$. On edges with two zero slopes, condition 1 makes this strictly negative in their interiors. On the other flat edges at least one endpoint slope is negative, so decreasing $`\tau`$ if needed gives strict negativity there too. [Half-cell identity and inward pulses](adjacent-contacts.md#exact-test-at-a-prescribed-weak-mean-direction)

Index the scaled pairs above by $`(s_\ell,o_\ell)`$. For a large power of two $`t`$ choose disjoint dyadic intervals of width $`\delta=t^{-4}`$ in the second quarter of a cell. Add $`t^3(s_\ell+o_\ell)`$ on each interval and $`t^3(s_\ell-o_\ell)`$ on its reflection in the cell midpoint. On the whole middle half subtract $`4t^3\delta\sum_\ell s_\ell`$. Call the resulting direction $`w`$. Its native mean is exactly $`d`$. The large terms point inward and the subtracted term tends to zero, so all box signs hold. The total absolute integral of the modification in each cell is $`O(t^{-1})`$. Its primitive vanishes outside the middle half. At a shifted overlap the first-variation error is a sum of initial and terminal cell integrals of the modification, multiplied by fixed differences of values of $`a,b`$. The error is therefore zero on the outer quarters of the offset and uniformly $`O(t^{-1})`$ on the middle half. The strict inequalities there persist.

At an integer knot the two factors of the autocorrelation use the same within-cell coordinate. The different spike pairs have disjoint supports. The bounded parts times the spikes contribute $`O(t^{-1})`$ to the integral, so on $`J`$
```math
 \int_0^1 A_{w(s)}(k)\,ds
   = \int_0^1 A_{w^0(s)}(k)\,ds+2t^2 B(k)+O(t^{-1}).
```
If $`q`$ is exceptional use $`f=a+\epsilon w+\epsilon^2 cV_q`$. Otherwise take $`c=0`$. At both maximizing shifts of magnitude $`q`$ that occur, $`L_{V_q}(k)\le-m`$ by the self-distance estimate. First choose $`c>0`$ large enough to dominate the bounded curvature at $`q`$. Then choose $`t`$ large enough for the aligned second-order coefficient $`cL_{V_q}(k)-\int A_w(k)`$ to be negative at *every* zero-slope knot. The same conclusion holds if there are no selected pairs and only the exceptional magnitude is present. Every fine-grid knot now has original slack, a strictly negative first coefficient, or a strictly negative second coefficient. A sufficiently small common $`\epsilon>0`$ handles all of them and preserves the box. [Self-distance estimate](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

The within-cell even parts belong to $`S`$ and the odd parts to $`O`$, so the earlier distance-mask identities give a signed expansion on this finite grid. The native second-order term also has such an expansion. On a grid with $`N`$ cells of each color, weights $`1/N`$ at all positive grid distances give the complementary profile. Subtracting the finite signed coefficients of the small move leaves nonnegative weights and gives the complement of $`f`$, with the same peak. This proves the claimed implementation. [Distance-mask identities and reserve](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell)

More generally, one may omit a final segment of the ordered list $`J`$ if one native direction $`W\in S`$ has strictly negative first variation at all the zero-slope signed knots in that segment. Use the ordered pairs only at the smaller magnitudes, all of which must satisfy condition 2. Their contributions vanish throughout the omitted segment. Choose $`cW`$ at second order using its common negative margin there. This permits the two largest magnitudes to be exceptional without any extra test. Indeed for two magnitudes $`p,q`$ the earlier two-contact theorem gives a weight interval for each signed knot on the line of mixtures of $`V_p,V_q`$. Two knots of the same magnitude share its pure weight, and two of different magnitudes have a common weight by that theorem. Pairwise intersecting closed intervals have a common member, giving a single strictly decreasing mixture on the entire tail. [Two-distance certificate and interval argument](two-active-distances.md#lowering-the-whole-peak)

## A test after the cell means have moved

There is a different conclusion when a sequence of strictly fractional native profiles $`f\to a`$ is already known, with $`f-a\in S`$ and peak at most $`m`$. Suppose every remaining contact at height $`m`$ has both signs at that height. After passing to a subsequence, the set $`J`$ of their positive magnitudes is fixed. If it is empty there is already descent. Otherwise a single ordinary exchange combination suffices under **any** of the following conditions.

- Each cell has the opposite color to its mirror.
- The sums of the red and blue positions in the binary word differ. This always holds for odd $`n`$, by parity.
- The positive magnitudes in $`J`$ form at most three runs of consecutive integers, of arbitrary lengths and at arbitrary positions.
- For $`\zeta=\exp(2\pi i/L)`$ and $`U(z)=\sum_{i=0}^e(a_i-a_{e-i})z^i`$, both $`U(\zeta)`$ and $`U(\zeta^2)`$ are nonzero.

The hypotheses on the means are separate. The two-rate reflection theorem supplies them when its scalar test passes and the reflection direction lies in $`S`$. [Construction of weakly improving fractional means](reflection-rates.md#choosing-the-cell-means)

Write $`u_i=a_i-a_{e-i}`$ in the rest of this section. The vectors $`b_0=\mathbf e_0-\mathbf e_e\in S`$ and $`c_0=\mathbf e_0+\mathbf e_e\in O`$ come from the longest distance, up to signs. For $`k>0`$ their autocorrelations sum to zero. For $`x\in S,y\in O`$ the coefficient of $`H`$ in $`A_{H b_0+x}(k)+A_{H c_0+y}(k)`$ is
```math
 \Phi_k(x,y)=x_k-x_{e-k}+y_k+y_{e-k}.
```
The choices $`(V_j,D_j)`$ and $`(V_j,-D_j)`$ give $`2F_j(u)_k`$ and $`2B_j(u)_k`$, and together they span the entire response space. Any response strictly positive throughout $`J`$ yields strictly positive combined autocorrelations by choosing $`H`$ large. At the fractional profiles the pulses may have either sign. The incidence direction from $`a`$ strictly lowers the first variation inside all remaining paired edges for $`2m\lt n`$, by continuity and the margin $`n-2m`$. The two-space pulse construction lowers the aligned knots and implements the move from the original binary word. In a fixed basis of $`S`$ the native coefficients of $`f-a`$ tend to zero, so its share of the complementary reserve suffices. [Two-space construction](reflection-rates.md#implementation-by-ordinary-distance-exchanges)

Put $`M=\sum_i i u_i=2\sum_{a_i=1}i-n(L-1)`$. A weighted response has the explicit value
```math
 \sum_{j=1}^e (j-e/2)F_j(u)_i+
 \sum_{j=1}^e ((L+1)/2-j)B_j(u)_i=M+LP(i).
```
Indeed the sums of $`F_j+B_j`$, of $`F_j-B_j`$ and of $`j(F_j-B_j)`$ are respectively $`-Lu_i`$, $`(2i-L)u_i-2P(i)`$ and $`M+L(i-e/2)u_i`$. On $`J`$ each original signed count is $`m`$ by finiteness and convergence to $`a`$, so $`P(i)=0`$ there. If $`M\ne0`$ choose the sign of the response to obtain strict positivity.

For the other two criteria suppose there is no strictly positive response on $`J`$. Separation of a linear subspace from the open positive orthant gives weights $`\lambda_i\ge0`$ supported on $`J`$ with sum one, annihilating every directed response. Set
```math
 I(z)=1+\cdots+z^e,\quad
 \Lambda(z)=\sum_i\lambda_i z^i,\quad Q(z)=\sum_i\lambda_i u_i z^i.
```
The zero forward and backward equations are precisely the coefficients of the Laurent identity $`U(z)\Lambda(1/z)=I(z)Q(1/z)`$. Reversal, using $`z^e U(1/z)=-U(z)`$, gives the equivalent polynomial equation
```math
 U(z)\Lambda(z)+I(z)Q(z)=0.
```
Conversely such a probability precludes a positive endpoint response. This equivalence tests this particular construction. The other distance directions can still lower the peak when this test fails.

Failure forces $`M=0`$ by the explicit response. The nonzero polynomial $`U`$ then has a zero of order at least three at one. Indeed $`\exp(-et/2)U(\exp t)`$ is odd, with zero first derivative at zero. Because $`I(1)=L`$ and $`\Lambda(1)=1`$, the nonzero $`Q`$ has the same multiplicity there as $`U`$. Its coefficients annihilate all polynomials in the index of degree at most two. They must have at least three sign changes after zeros are removed. Otherwise a polynomial of degree at most two, with one root in each gap between sign groups, has positive product with every nonzero coefficient after an overall choice of sign. But if $`j,j+1\in J`$ then $`u_j=P(j+1)-P(j)=0`$. Only the final site in each run can contribute to $`Q`$. Three or fewer runs therefore exclude a separating probability.

Finally, if the two stated harmonics of $`U`$ are nonzero, the polynomial equation forces $`\Lambda(\zeta)=\Lambda(\zeta^2)=0`$. A probability on the circle with these two moments zero cannot have an empty gap longer than a third of the circle. Center such a gap at angle zero and write $`z=\exp(i\theta)`$ for the rotated nodes. The moment equations give $`\int\lvert1+z\rvert^2=2`$ and $`\int\cos(\theta)\lvert1+z\rvert^2=1`$. Every node would have $`\cos(\theta)\lt1/2`$, a contradiction. For a paired shift $`j`$ its two counts use disjoint pairs at that distance, so $`j\le L-2m`$. The gap from the largest positive support site back to the smallest is therefore longer than $`2m`$ grid steps. White's lower bound gives $`m/n>1/3`$, hence $`2m>L/3`$. This proves the last criterion. [White](https://arxiv.org/pdf/2201.05704) · [Positive trigonometric quadrature](https://doi.org/10.1090/S0025-5718-2011-02414-2)

**Effect of repeating cells.** Suppose the asymmetry $`u`$ repeats each entry of a shorter vector $`\tilde u`$ exactly $`d`$ times. Write $`I_d(z)=1+\cdots+z^{d-1}`$. Then $`U=I_d\tilde U(z^d)`$ and $`I=I_d\tilde I(z^d)`$. Cancel $`I_d`$ in the polynomial identity and collect each exponent class $`r`$ modulo $`d`$. Every class separately satisfies the shorter identity with weights $`\lambda_{dj+r}`$. At a supported return one has $`0=P(dj+r)=d\tilde P(j)+r\tilde u_j`$. If $`0\lt r\lt d`$, integrality and $`\lvert\tilde u_j\rvert\le1`$ force $`\tilde u_j=0`$ for every supported $`j`$ in this class. Its shorter $`Q`$ is zero, hence so is its entire weight polynomial. The remaining class is exactly a shorter relation on returns. Conversely a shorter relation lifts to the multiples of $`d`$. This argument works also for signed weights.

In particular, if each cell has the opposite color to its mirror, the response space can prescribe *arbitrary* values at the nonzero return sites. Otherwise a nonzero signed relation would give $`U\Lambda+IQ=0`$ on those sites. Every step of $`P`$ is plus or minus one, so every return index is even. Both $`\Lambda`$ and $`Q`$ are polynomials in $`z^2`$. Thus $`U/I`$ is an even rational function. Since $`L`$ is even, $`I=(1+z)\tilde I(z^2)`$. Writing $`U=E(z^2)+zG(z^2)`$, evenness of $`U/(1+z)`$ forces $`E=G`$ by cross multiplication. The entries of $`u`$ repeat in consecutive pairs. The preceding reduction gives a shorter nonzero relation of the same type. Its word is still antisymmetric with all entries plus or minus one and thus still has even length. Iteration is impossible. For this special class paired magnitudes are isolated on the original grid, although unpaired maximizing intervals can occur. If its position sums are also equal, the [color-moment obstruction](color-moment-obstruction.md) excludes finite attainment directly.

## A centered word where the native quadratic term raises the peak

For `1000001011011101111110000100` the color mass is 14 and the raw peak is six. All 28 cells occur as maximizing endpoints. The positive maximizing shifts are $`1,2,4,5,6,7,8,10`$ and the negative magnitudes are $`4,5,6,8,10,11,15`$. The two-rate reflection inequalities require $`r\le1/2`$ at shift one and $`r\ge2/3`$ at shift five. The first moments of red and blue are equal. The native and odd ranks are 25 and 26.

The verifier gives a strictly inward accessible mean $`d`$ with zero slopes precisely at $`\pm4,\pm5,\pm6,\pm8,\pm10`$. The cell-constant change raises the overlaps at magnitudes six and ten at every positive amplitude, since $`A_d(6)=-850329963`$ and $`A_d(10)=-518468317`$. The incidence slopes on the four paired edges are all minus two. At the five magnitudes the mirror differences are $`0,0,1,0,-1`$. Thus ten is the only exceptional magnitude and the first construction applies with this prescribed first-order mean. The verifier reconstructs $`d`$ from the distance columns and checks the triangular covariance and the final self-distance slopes.

The same word has a short independent check of ordinary descent. Giving weight $`1/8`$ to each of distances one, two and seven lowers its normalized peak from $`3/7=384/896`$ to $`379/896`$, attained exactly at shifts minus four and three. Dilation by an integer preserves the normalized drop and gives arbitrarily long tied runs on both signs of the original profile. These ratios exceed Haugland's published upper bound. [Verifier](check_endpoint_correlations.py) · [Dilation identities](moving-cell-means.md#two-forced-intervals-in-a-34-cell-word) · [Haugland](https://arxiv.org/abs/1609.08000)

For the separate signed endpoint test the verifier also checks a positive response on all five magnitudes. It enumerates the centered antisymmetric difference vectors compatible with balance, first cell red and last cell blue through length 28. On the full set of nonzero prefix-return sites, the columns $`z^k(U+u_k I)`$ are independent modulo 1009 in all 13,745 cases, which certifies independence over the rationals at these lengths. Lengths and the search space are explicit in the verifier. Whether a separating probability can occur on paired returns at larger lengths remains open.

**Attribution and boundary of the result.** The complement reserve, parity spaces, inward pulses and incidence rows are from the earlier structural notes. Fang gives fixed-mean results for fractional parents, including an obstruction with several maximizing intervals. The reflection identities and two-rate test are recorded separately. The ordered endpoint pairs, the exceptional second-order correction and the polynomial criterion are submitted for independent review. The comparison covered the primary formulation and subdivision papers, both repository branches and both open #36 reviews. There is still no general construction of suitable weak cell means or a descent covering every pattern of exceptional magnitudes. The exact Erdős constant and general finite nonattainment remain open. [Fang, Theorem 1 and Proposition 2](https://hexagonmath.org/pdf/2612.00872v1) · [Earlier structural results](adjacent-contacts.md) · [Reflection rates](reflection-rates.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
