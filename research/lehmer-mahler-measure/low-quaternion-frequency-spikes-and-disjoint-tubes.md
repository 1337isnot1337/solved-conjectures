# Low quaternion-frequency spikes and disjoint geodesic tubes

Use the even-degree, finite-split Salem model at bounded measure $`B`$, with $`d\to\infty`$ and $`D^{1/d}\to\infty`$. Write $`S_{\rm c}=\sqrt{hL}\,U\mathcal T P_{\rm c}`$ in the notation of CTP, with $`U=1`$ or the inverse square root of the scalar Rallis operator on the period range. On the input labels use $`\nu(a,i)=\pi_i/h`$. In particular $`\|S_{\rm c}\|^2\le D^{-5/2+o_B(1)}`$. We call a vector $`p=S_{\rm c}^*g`$ a centered adjoint, and when estimating its energy we take $`\|g\|=1`$. Write $`A_{a,i}=A_5(s_{a,i})`$ for an admissible assignment. [Weighted centered synthesis and fourth-moment condition CTP1–CTP5](the-centered-period-on-large-disjoint-geodesic-tubes.md).

There is a subspace of centered adjoints of dimension $`|H_2|`$ whose nonzero elements have standardized fourth moment at least $`(h/|H_2|)D^{3/2-o_B(1)}`$. Each individual coordinate construction has standardized fourth moment $`hD^{3/2+o_B(1)}`$. Nevertheless its entire span satisfies $`\mathbb E_\nu A_{a,i}|p_{a,i}|^2\le D^{-1/6+o_B(1)}`$ for every admissible assignment and each unit output giving such an adjoint. The same geometric bound holds on the span of all centered identity-chart Fourier rows with $`N\eta\le C^d`$ for a fixed $`C`$. More generally the latter bound is $`D^{-1/6+8\kappa/3+o_B(1)}`$ if $`N\eta\le D^\kappa`$ and $`0<\kappa<1/16`$.

## An individual quaternion distribution in a binary class

Put $`q_{a,i}=|p_{a,i}|^2`$, $`B_a=\sum_i\pi_i q_{a,i}`$, and $`C_a=\max_i q_{a,i}/B_a`$ on each nonzero slice. Suppose a rational timelike direction in this binary class has integral content-ideal norm $`P_a`$ as in BSP3. Then
```math
  \mathbb E_i[A_{a,i} q_{a,i}]
        \le C_B^d D^{4/3}(P_a^2 C_a)^{2/3} B_a .                     \tag{CCQ1}
```
Indeed the reversible sphere-packing bound yields $`\Pr_i(A_{a,i}>t)\le\min(1,K_a t^{-3/2})`$ with $`K_a=C_B^dD^2P_a^2`$, increasing its constant to include small radii. Under the tilted probability $`\pi_i q_{a,i}/B_a`$ the tail is bounded by $`\min(1,C_a K_a t^{-3/2})`$. Integrating gives at most $`3(C_aK_a)^{2/3}`$. Summing over any subset of classes satisfying $`P_a^2 C_a\le D^{7/4-\delta}`$, with the original $`1/h`$, shows its normalized weighted energy is at most $`D^{-2\delta/3+o_B(1)}`$. [Geometric radius tail in a specified rational direction BSP1–BSP5](sphere-packing-in-binary-classes-of-small-effective-norm.md).

## Actual rows on the binary two-torsion subgroup

For each $`a\in H_2`$ choose its FSH3 representative $`\eta_0=N_{E/F}x_0\gg0`$ and fractional base ideal $`\mathfrak t`$ with $`\mathfrak t^2(\eta_0)=O_F`$. At the diagonal cusp $`m(t)`$ take output index $`5\eta_0`$. The constant quaternion term disappears after centering on each binary class. A nonconstant quaternion coefficient requires an exact norm $`\nu'\in\mathfrak t^{-2}=\eta_0O_F`$ with $`0<4\nu'_\sigma<5\eta_{0,\sigma}`$ in all embeddings. Thus the algebraic integer $`\nu'/\eta_0-1`$ has all conjugates of absolute value less than one. It vanishes. Only binary index $`\eta_0`$ remains, and FSH4–FSH5 give a single nonzero binary coordinate, at $`a`$.

The quaternion factor at $`4\eta_0`$ counts norm-$`\eta_0`$ vectors in $`\mathfrak t^{-1}M_i`$: the diagonal finite scaling changes its condition to membership in $`2\mathfrak t^{-1}M_i`$, and dividing vectors by two gives the asserted norm. The finite diagonal multiplier is common to all quaternion classes. Up to a nonzero constant and the common phase on that binary coordinate, the centered row is therefore
```math
 p^{(a)}_{b,i}=\mathbf 1_{\{b=a\}}\big(r_i(\eta_0;\mathfrak t^{-1})-M^{-1}\big),
 \qquad M=\frac{D^{3/2}\zeta_F(2)}{(4\pi^2)^d}.                     \tag{CCQ2}
```
At the principal class and identity chart this is exactly the row of index five. Horizontal Parseval on the embedded chart gives a strictly positive multiple of the squared row functional in the physical norm. Thus the row vanishes on the kernel of the centered synthesis and its Riesz vector belongs to the adjoint range, also by finite dimensionality of the input. Applying the inverse square root on the positive period range preserves this kernel, hence the adjoint range is the same for either $`U`$. [Diagonal chart and finite multiplier MR1–MR3](physical-split-prime-rows-on-the-genus-mean.md). [Coordinate and unit coefficient FSH4–FSH5](two-torsion-in-the-first-cusp-frequency.md). [Physical Fourier-row weight FC9](full-fourier-spectrum-of-the-adapted-cusp.md).

The effective quaternion determinant ideal is $`(\eta_0)\mathfrak t^2=O_F`$. Hence its count $`r_i`$ has proper-genus mean $`\mu=1/M`$. At fixed right order BSP4 gives the degree-one correspondence $`r_i=|R^1|\,T\mathbf1_{[1]}`$, so $`0\le r_i\le C^d`$ on every record, and the values are integers. Write $`Z=r_i-\mu`$. The active set has probability between $`\mu/C^d`$ and $`\mu`$. Integrality also gives $`\mathbb E Z^2\ge\mu-\mu^2`$. On the active set at least $`1-O(\mu)`$ of this second moment is retained, since it equals $`\mu^2`$ pointwise on the complement. Cauchy–Schwarz on the active set and the maximum bound therefore give
```math
 \frac{\mathbb E_i |Z|^4}{(\mathbb E_i|Z|^2)^2}=D^{3/2+o_B(1)},\qquad
 \frac{\max_i|Z|^2}{\mathbb E_i|Z|^2}\le D^{3/2+o_B(1)}.             \tag{CCQ3}
```
Choose one such row per $`a\in H_2`$. They are nonzero on disjoint binary slices and hence independent. For a nonzero combination supported on $`k`$ of these slices, Cauchy–Schwarz on the $`k`$ slice second moments gives a standardized fourth moment of at least $`(h/k)D^{3/2-o_B(1)}`$, with equality in the exponent when $`k=1`$. In particular, since $`k\le |H_2|\le h\le D^{1/2+o_B(1)}`$, the whole subspace exceeds the necessary CTP5 threshold $`hD^{1/2-o_B(1)}`$ by a factor of at least $`D^{1/2-o_B(1)}`$. On each nonzero slice the direction $`y x_0`$ has $`P_a\le C_B^d`$ by BSP3, so CCQ1 and the unweighted centered norm give
```math
                       \mathbb E_\nu A_{a,i}|p_{a,i}|^2
                                   \le D^{-1/6+o_B(1)}.                \tag{CCQ4}
```
This bound holds uniformly over all unit outputs with adjoint in the specified space. [Binary class-number bound and subgroup size](global-eigenvalue-tail-of-the-genus-mean.md).

## Uniform control of cancellations between small quaternion norms

Fix $`0<\kappa<2/3`$ and write $`T_0=D^\kappa`$. Work first with the identity patch. For each totally positive integer $`\nu'`$ with $`A=N_F\nu'\le T_0`$ put $`X_{\nu'}=(r_i(\nu')-\mu_{\nu'})/\sqrt A`$, where $`\mu_{\nu'}=\sigma_1((\nu'))/M`$. Distinct choices of $`\nu'`$ in one $`F^\times`$-squareclass with the same ideal differ by a square unit, and multiplying a quaternion vector by that unit's square root identifies the two counts. Retain one representative in each such case. The number of labels retained is at most $`C_B^d T_0`$: a given ideal has at most $`2^d`$ generators modulo unit squares, and Rankin summation with $`t=1/\log d`$ bounds the ideal count by $`T_0^{1+t}\zeta_F(1+t)\le C_B^d T_0`$. The polynomial-range divisor bound also gives $`\tau_F(\mathfrak n)\le C_B^d`$ when $`N_F\mathfrak n\le D`$. [Moving-parameter estimates SM2–SM4](second-moment-of-realized-rank-one-returns.md).

The covariance matrix in proper-genus probability satisfies
```math
           \big(\mathbb E_i X_{\nu'}X_{\mu'}\big)_{\nu',\mu'}
                               \succeq C_B^{-d}D^{-3/2} I              \tag{CCQ5}
```
for sufficiently large degrees, with a fixed $`\kappa<2/3`$. To prove this, first count pairs of quaternion vectors dependent over $`F`$. Their contribution before centering vanishes across distinct squareclasses. Within a squareclass the exact contribution is twice the greatest-common-divisor sum divided by $`M\sqrt{AB}`$, where $`A=N_F\nu'`$ and $`B=N_F\mu'`$. Here $`B`$ in a pair denotes its second ideal norm. This prescribed-content formula follows by dividing the two vectors by their common direction: the two possible scalar ratios fix a denominator ideal, and the resulting single norm mean is BSP4. It is also the identity in FC6's dependent-pair calculation. [Prescribed content and the dependent-pair kernel](full-fourier-spectrum-of-the-adapted-cusp.md#the-mixed-row-for-an-ideal-of-moderate-norm).

Within one squareclass all retained ideals are distinct. Extend their index set to all integral ideals of norm at most $`T_0`$. The matrix of entries $`\sigma_1(\gcd(\mathfrak n,\mathfrak m))/\sqrt{N\mathfrak n\,N\mathfrak m}`$ on this larger set is $`Z Z^*`$ for
```math
    Z_{\mathfrak n,\mathfrak d}
       =\mathbf1_{\mathfrak d\mid\mathfrak n}
                     \sqrt{N\mathfrak d/N\mathfrak n}.
```
The index set is closed under taking divisors. Its inverse matrix has the same entries multiplied by $`\mu_F(\mathfrak n/\mathfrak d)`$ where the indicator is one, by ideal Möbius inversion. In the weighted Schur test with weights $`w_{\mathfrak n}=(N\mathfrak n)^{-1/2}`$ the row ratio is bounded by $`\tau_F(\mathfrak n)`$ and the column ratio by $`\sum_{N\mathfrak q\le T_0}(N\mathfrak q)^{-1}\le T_0^{1/\log d}\zeta_F(1+1/\log d)`$. Consequently $`\|Z^{-1}\|\le C_B^d`$, and every compression of $`ZZ^*`$ has least eigenvalue at least $`C_B^{-d}`$ after adjusting constants.

For independent vector pairs the polar coefficient $`\rho\in O_F`$ lies in a box of half-widths $`2\sqrt{\nu'_\sigma\mu'_\sigma}`$, whose product is $`2^d\sqrt{AB}`$. GI1 bounds the number of these coefficients by $`C_B^d T_0^{1/2}`$ since $`T_0\le D`$. For each possible positive Gram determinant, $`|N(\rho^2-4\nu'\mu')|^{1/2}\le2^d\sqrt{AB}`$, so SM2 bounds its proper-genus mean by $`C_B^dD^{-5/2}\sqrt{AB}`$. Subtracting the product of means costs at most $`C_B^d D^{-3}\sqrt{AB}`$ per normalized entry. Thus the entire normalized independent contribution plus the centering correction has operator norm at most
```math
                   C_B^d\big(D^{-5/2}T_0^{3/2}
                                   +D^{-3}T_0^2\big).
```
Here we multiplied the uniform absolute entry bounds by the number of labels. This is smaller than half of the lower bound $`C_B^{-d}/M`$ for the dependent blocks eventually, since $`\kappa<2/3`$ and the root discriminant grows. This proves CCQ5. [Polar boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Independent vector means SM2](second-moment-of-realized-rank-one-returns.md).

On any one record, BM3 bounds each $`r_i(\nu')`$ by $`|R^1|\sigma_1((\nu'))\le C_B^d A`$: it is the image of a point indicator by a positive correspondence of that degree on the relevant right-order space. Its normalized centered coefficient therefore has absolute value at most $`C_B^d\sqrt{T_0}`$. Cauchy–Schwarz over the $`C_B^d T_0`$ labels and CCQ5 show that every nonzero combination $`f`$ of these centered counts has
```math
        \frac{\max_i |f(i)|^2}{\mathbb E_i|f(i)|^2}
                         \le C_B^d D^{3/2}T_0^2.                      \tag{CCQ6}
```

Now consider the span of all actual centered identity-patch Fourier rows of output norm $`N_F\eta\le T_0`$. Each mixed summand in FC4 has binary index $`\alpha=\eta-4\nu'\gg0`$, and $`N_F\alpha,N_F\nu'\le T_0`$. On each occupied binary slice the orbital ideal of a nonzero coefficient of index $`\alpha`$ has norm $`N_F\alpha`$ and denominator $`J=O_E`$. Thus BSP3 gives a choice of $`P_a\le C_B^d T_0`$ there. This remains true under arbitrary combinations: one contributing binary coefficient suffices for that label. On that slice the quaternion dependence of any adjoint in the span is a combination of the counts in CCQ6, regardless of cancellations or phases. CCQ1 and the global unweighted squared norm give, uniformly over all unit outputs whose adjoints belong to this span,
```math
       \mathbb E_\nu A_{a,i}|p_{a,i}|^2
                  \le D^{-1/6+o_B(1)}T_0^{8/3}.                     \tag{CCQ7}
```
At $`T_0=C^d`$ the same proof yields CCQ4. At $`T_0=D^\kappa`$ it gives a power saving for every fixed $`\kappa<1/16`$. In particular the low-norm identity patch allows many quaternion coefficients together, whereas the construction CCQ2 selects one unit-effective coefficient at each of the indicated diagonal cusps. For an arbitrary unit output, orthogonally project its centered adjoint in the original, unweighted joint input metric onto this low-frequency row span. The projection has at most the original squared norm and satisfies the same slice bounds CCQ1 and CCQ6. Therefore CCQ7 holds for that projected part of every centered adjoint. The identical argument applies separately to the projection onto the subspace in CCQ2, with the bound CCQ4. These projections act on the binary and quaternion labels of the period input.
