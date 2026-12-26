# Period energy on growing Brandt norm ideals

In the finite-split Salem model, let $`F`$ have even degree $`d`$ and discriminant $`D`$. The Salem measure is bounded by $`B`$, and $`d,D^{1/d}\to\infty`$. Use the proper quaternion genus probability $`\pi`$, the primitive relative-unit period $`L`$, binary class count $`h`$, and $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. An effective norm ideal is $`\mathfrak n=(\nu)\mathfrak t^2\subseteq O_F`$ for a totally positive field element $`\nu`$ and a fractional base ideal $`\mathfrak t`$. Identify labels differing by central rescaling $`(\nu,\mathfrak t)\mapsto(c^2\nu,c^{-1}\mathfrak t)`$. Write
```math
 X_{\nu,\mathfrak t}(i)=
 \frac{\#\{z\in\mathfrak t^{-1}M_i:N_B(z)=\nu\}-\sigma_1(\mathfrak n)/M}
      {\sqrt{N\mathfrak n}} .
```
For a nonempty set $`\mathcal A`$ of $`m`$ distinct effective norm ideals let $`\Pi_{\mathcal A}`$ project in $`\ell^2(\pi)`$ onto the span of **all** these centered rows above the chosen ideals. This permits every fractional content, including norm squareclasses unrelated to the binary field. They all belong to the principal-slice period adjoint range. [Exact fractional Brandt operators and principal attainment BP1–BP2](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows).

Let $`S_1=\sqrt{hL}\,U\mathcal T P_{\rm c}\iota`$ be the normalized centered synthesis on the isometrically included principal binary slice, with either output normalization $`U`$ of CTP2. For every admissible assignment of disjoint tube weights $`W_i=A_5(s_{1,i})`$, every unit output $`g`$, and every fixed $`\epsilon>0`$,
```math
 \mathbb E_{\pi} W_i\,|(\Pi_{\mathcal A}S_1^*g)_i|^2
   \le D^{-1/6+o_{B,\epsilon}(1)}m^{2/3},
 \qquad m\sqrt Q\le D^{1/2-\epsilon},\qquad
 Q=\max_{\mathfrak n\in\mathcal A}N\mathfrak n .                      \tag{GB1}
```
The estimate is uniform in the choice of the ideals, weights and output. Thus the entire family of squareclass twists above a single moving ideal of norm up to $`D^{1-\epsilon}`$ contributes at most $`D^{-1/6+o(1)}`$, on adjusting the fixed margin. Taking **every** effective ideal through $`D^\kappa`$ gives $`D^{-1/6+2\kappa/3+o(1)}`$ for $`0<\kappa<1/3`$, a power saving through $`\kappa<1/4`$. The cardinality here is at most $`C_B^d D^\kappa`$ by Rankin summation and the moving zeta bound. If a unit output has principal weighted squared energy at least $`c^d`$ for fixed $`c>0`$, then, for every fixed $`\kappa<1/4`$ in this range, removing the orthogonal projection for all ideals through $`D^\kappa`$ preserves its weighted norm to relative error at most $`D^{-1/12+\kappa/3+o(1)}`$, by the triangle inequality. Whether such an output and assignment exist remains open. [Degree-one bound BI10](absolute-cost-of-the-degree-one-brandt-projectors.md#why-these-unconditional-inverse-bounds-do-not-give-the-gap). [Prime-ideal and divisor estimates SM2–SM4](second-moment-of-realized-rank-one-returns.md).

## All squareclasses over one ideal

Fix one quaternion spinor label and identify its records with the measured image of pairs $`(x,y)\in Y^2`$ as in BP1. Here $`Y`$ is the norm-one ideal-class space with probabilities $`\mu_x=(M u_x)^{-1}`$ and $`u_x`$ is the norm-one stabilizer order. Put $`K_d=\max(60,16d^2)`$, so $`u_x\le2K_d`$. Let $`\Sigma`$ denote the group of totally positive squareclasses having even valuations everywhere finite. All labels above one effective ideal form a torsor for $`\Sigma`$. In fact their ratios have even valuation, and each squareclass in the group determines the fractional ideal needed to keep $`\mathfrak n`$ fixed. The group acts on $`Y`$ by the degree-one norm permutations, preserving $`\mu`$.

For any $`y`$ the stabilizer in $`\Sigma`$ has size at most $`K_d`$, including the kernel of this permutation action. Each class fixing $`y`$ is represented by the reduced norm of a rational element normalizing the left order $`R_y`$, since the local degree-one representatives are central multiples of integral units. The normalizer modulo $`F^\times`$ has order at most $`K_d`$. Reduced norm maps it into squareclasses, so this bounds the number of labels fixing $`y`$. [Order-type correspondence BP9](brandt-projectors-in-the-principal-period-adjoint.md#which-records-can-any-degree-one-row-detect). [Quaternion rotation bound QRC1](ordinary-counts-and-stabilizers-of-quaternion-records.md#finite-rotations).

Choose one Brandt matrix $`T`$ above $`\mathfrak n`$, put $`A=N\mathfrak n`$ and $`T_0=T-\sigma_1(\mathfrak n)P_0`$, where $`P_0`$ is the projection onto the constants. Write matrix entries in point coordinates, so $`P_0(x,y)=\mu_y`$. By the exact product law BP2 the other norm matrices are the products of $`T`$ with the degree-one permutation matrices. It follows that their centered rows are $`u_y T_0(x,\delta y)/\sqrt A`$ as $`\delta`$ runs through $`\Sigma`$. The mean-zero tempered bound of BP4 gives $`\|T_0\|\le\sqrt A\,\tau_F(\mathfrak n)`$, where $`\tau_F`$ counts ideal divisors. Applying the adjoint to the normalized point vector at $`x`$ gives $`\sum_z|T_0(x,z)|^2/\mu_z\le\|T_0\|^2/\mu_x`$. Since $`\mu_{\delta y}=\mu_y`$, this proves the uniform pointwise estimate
```math
  \sum_{(\nu,\mathfrak t)\ {\rm above}\ \mathfrak n}
       |X_{\nu,\mathfrak t}(i)|^2
       \le K_d u_xu_y\,\tau_F(\mathfrak n)^2
       \le 4K_d^3\tau_F(\mathfrak n)^2.                               \tag{GB2}
```
Every actual record lies in such an image. The sum in GB2 counts the full arithmetic group of squareclass labels, even if some induce the same permutation on this spinor label. [Tempered correspondence BP4](brandt-projectors-in-the-principal-period-adjoint.md#a-lower-comparison-for-every-weight-on-an-actual-shell). [Automorphic restriction theorem of Labesse and Schwermer](https://arxiv.org/abs/1812.03033). [Hilbert Ramanujan theorem of Blasius](https://arxiv.org/abs/math/0511007).

## A covariance floor and the collar bound

Index the full set of normalized rows over $`\mathcal A`$ as $`X_j`$. Their global Gram matrix has a contribution from linearly dependent quaternion pairs. It vanishes between different $`F^\times`$-squareclasses and within one squareclass its entries are
```math
 \frac{2\sigma_1(\gcd(\mathfrak n,\mathfrak m))}
      {M\sqrt{N\mathfrak n\,N\mathfrak m}} .
```
The ideals in one squareclass are distinct. The divisor-incidence factorization and weighted Möbius inverse bound CCQ5, restricted to these indices among all ideals of norm at most $`Q\le D`$, give a floor $`c_B^d/M`$ for this contribution. The exact mean of the unnormalized count is $`\sigma_1(\mathfrak n)/M`$. [Gcd kernel with fractional contents DCQ2–DCQ3](centered-quaternion-coefficients-across-diagonal-cusps.md#a-covariance-bound-for-counts-in-different-fractional-lattices). [Möbius inverse and weighted Schur test CCQ5](low-quaternion-frequency-spikes-and-disjoint-tubes.md#uniform-control-of-cancellations-between-small-quaternion-norms).

For two rows of ideal norms $`A,A'\le Q`$, the polar coefficient of independent pairs lies in a fractional ideal box of relative volume at most $`4^d\sqrt{AA'}`$. GI1 gives at most $`C_B^d\sqrt Q`$ possible polar coefficients for $`Q\le D`$. For each coefficient DCQ2 bounds the normalized proper mean by $`C_B^d D^{-5/2}`$, since the effective Gram discriminant ideal has norm at most $`4^d AA'`$ and the denominator is $`\sqrt{AA'}`$. The subtracted product of means is at most $`C_B^d D^{-3}Q`$. There are exactly $`m|\Sigma|`$ indices and $`|\Sigma|\le 2^d|\mathrm{Cl}(F)[2]|\le D^{1/2+o(1)}`$. Consequently the operator norm of the combined error is at most
```math
    mD^{1/2+o_B(1)}\left(D^{-5/2}\sqrt Q+D^{-3}Q\right).
```
Under the hypothesis of GB1, $`m\sqrt Q\le D^{1/2-\epsilon}`$ and $`mQ\le D^{1-2\epsilon}`$. The error is $`o(c_B^d/M)`$. Reducing the constant in the dependent floor gives
```math
           (\mathbb E_\pi X_jX_k)_{j,k}\succeq (c_B^d/M)I.             \tag{GB3}
```
This concerns the global proper-genus probability; individual quaternion spinor labels can have additional relations. [First and independent-pair means for fractional lattices](centered-quaternion-coefficients-across-diagonal-cusps.md#quaternion-pairs-with-two-fractional-ideals).

For every nonzero $`p=\sum_j a_jX_j`$, Cauchy–Schwarz and GB2 bound its pointwise square by $`4K_d^3\sum_{\mathfrak n\in\mathcal A}\tau_F(\mathfrak n)^2\sum_j|a_j|^2`$. The divisor estimate at polynomial norm bounds the sum of divisor squares by $`C_B^d m`$. Dividing by GB3 gives
```math
              \frac{\max_i |p_i|^2}{\mathbb E_\pi |p|^2}
                       \le C_B^d M m.                                  \tag{GB4}
```
On the principal binary slice the rational direction in BSP3 has content norm at most $`C_B^d`$. For $`p=\Pi_{\mathcal A} S_1^*g`$, the unweighted squared norm is at most $`D^{-5/2+o_B(1)}`$ by contraction. The packing inequality CCQ1 bounds its weighted squared norm by $`C_B^dD^{4/3}(C_B^d M m)^{2/3}\|p\|^2`$. Since $`M=D^{3/2+o(1)}`$, this is GB1. The same proof bounds the projection onto any subspace of this row span. [Geometric concentration inequality CCQ1](low-quaternion-frequency-spikes-and-disjoint-tubes.md#an-individual-quaternion-distribution-in-a-binary-class). [Unweighted norm and the absolute Salem criterion CTP2](the-centered-period-on-large-disjoint-geodesic-tubes.md#reduction-to-one-radius-and-a-set-of-separated-geodesics).

## Low physical frequencies on every sheet

Take $`T=D^\kappa`$. In the unweighted joint input let $`\Pi`$ project onto the span of all ordinary centered Fourier coefficient maps of physical frequency at most $`T/D`$, at all cusps and on all scalar sheets. Let $`S_{\rm c}=\sqrt{hL}\,U\mathcal T P_{\rm c}`$. Then
```math
 \|D_W^{1/2}\Pi S_{\rm c}^*\|^2
                 \le D^{-1/6+2\kappa+o_B(1)},\qquad 0<\kappa<1/3.      \tag{GB5}
```
Indeed on each binary label every such Fourier row is a linear combination of fractional quaternion rows of effective ideal norm at most $`4^dT`$. Thus GB4 applies to the restriction of any vector in the projected span with $`m\le C_B^d T`$, as $`m\sqrt Q\le C_B^d T^{3/2}`$ here. On each occupied binary label the same finite support gives a rational direction of content norm $`P_a\le C_B^dT`$. Using CCQ1 with this content and GB4, followed by the contraction of the unweighted joint norm, costs $`D^{-1/6+o_B(1)}(T^2T)^{2/3}`$, proving GB5. The gain survives all finite Iwasawa phases because these phases are constant on each quaternion norm row. On the principal binary domain alone the content bound is $`C_B^d`$, and the resulting principal analogue of GB5 is $`D^{-1/6+2\kappa/3+o_B(1)}`$. [All finite sheets, their actual norm rows and binary directions CTH2](cusp-heights-of-periods-from-disjoint-geodesic-tubes.md#low-physical-frequencies-on-all-finite-sheets).

Finally let $`f=\sqrt{hL}\,\mathcal T D_W^{1/2}v`$ for a unit joint input $`v`$, in the ordinary output norm. Use $`\mathcal T\iota`$ and the principal weights for the principal version. If $`\|f\|^2\ge c^d`$ for fixed $`c>0`$, then at maximal normalized cusp height $`U_*`$ one has
```math
 \frac{\int_{U_*\ge D^\tau}|f|^2\,d\mu}{\|f\|^2}
  \le\begin{cases}
  D^{-(12\tau-11)/6+o(1)} & \text{on the joint domain for }11/12<\tau<1,
  \\ D^{-(4\tau-3)/6+o(1)} & \text{on the principal domain for }3/4<\tau<1.
  \end{cases}                                                         \tag{GB6}
```
The weighted genus-mean contribution has squared norm at most $`D^{-7/16+o_B(1)}`$ on either domain by CTP1. Remove this and the corresponding centered input projection. The remaining ordinary synthesis has zero Fourier coefficients at all physical frequencies at most $`T/D`$ on every sheet. For fixed $`\kappa>1-\tau`$ its squared mass fraction above $`D^\tau`$ is smaller than every fixed negative power of $`D`$ by the positive cusp Fourier tail FR3, since $`D^{\tau+\kappa-1}`$ has a fixed positive exponent. The weighted bounds on what was removed, the triangle inequality and $`c^d=D^{-o(1)}`$ give the stated exponents by first taking the degree limsup and then letting $`\kappa\downarrow 1-\tau`$. This constrains an assignment that could attain the absolute comparison without establishing that such an assignment exists. [Ordinary normalized synthesis and positive cusp tail CTH1](cusp-heights-of-periods-from-disjoint-geodesic-tubes.md#bounding-the-ordinary-period-in-the-deep-cusps).

## Individual shells and positive combinations of higher degree

For selected individual labels $`j`$ set $`A_j=N\mathfrak n_j`$ and $`v_j=\sigma_1(\mathfrak n_j)`$. Suppose $`\sum_j v_j\le M`$, counting each chosen squareclass separately. For any real coefficients $`c_j\ge0`$ and $`p=\sum_j c_j X_j`$, positivity of the uncentered counts gives
```math
 \mathbb E_\pi |p|^2
 \ge \frac{2}{M}\sum_j\frac{v_j c_j^2}{A_j}
      -\frac1{M^2}\left(\sum_j\frac{v_j c_j}{\sqrt{A_j}}\right)^2
 \ge \frac1M\sum_j c_j^2.                                              \tag{GB7}
```
Indeed a raw count $`r_j`$ takes even nonnegative integer values, so $`r_j^2\ge2r_j`$; Cauchy–Schwarz bounds the second term using $`\sum v_j\le M`$ and $`v_j\ge A_j`$. A common complex phase on the coefficients has no effect. By GB2 and the same packing argument, the principal weighted bound GB1 holds for any projected adjoint vector having such an expansion, with $`m`$ the number of distinct effective ideals in it. In this assertion $`m\sqrt Q`$ is unrestricted: instead $`\sum_j v_j\le M`$ bounds $`Q`$ and ensures the polynomial-range divisor estimate applies. In particular, for **every single fractional norm row** with $`N\mathfrak n\le D^{3/2-\epsilon}`$, the orthogonal projection of any unit-output adjoint onto its line has weighted squared energy at most $`D^{-1/6+o_{B,\epsilon}(1)}`$. This last projection always has a single coefficient. In higher dimensions the positivity condition is a condition on the vector itself.

For one row write $`\delta`$ for the residue of $`\sigma_1(\mathfrak n)/M`$ in $`[0,2)`$ modulo two. For a count with mean $`2k+\delta`$, the inequality $`(r-2k)(r-2k-2)\ge0`$ on the even integers gives $`\mathop{\rm Var}r\ge\delta(2-\delta)`$. Hence when $`\delta>0`$ and $`A=N\mathfrak n`$ is bounded by a fixed power of $`D`$, GB2 and CCQ1 give the following weighted upper bound for the same single-row projection:
```math
          D^{-7/6+o_B(1)}
           \left(\frac{A}{\delta(2-\delta)}\right)^{2/3}.               \tag{GB8}
```
The error can depend on the fixed polynomial range. For example $`A\le D^{7/4-\epsilon}`$ and $`\delta(2-\delta)\ge D^{-\epsilon/2}`$ give a saving $`D^{-\epsilon/3+o(1)}`$. An exact even mean gives no positive variance bound from this last calculation.

## What the full principal period requires at both ideal classes

Fix $`0<\rho,\eta,\delta<1/4`$ and put $`T=D^{1/4-\rho}`$, $`H=D^{5/4-\eta}`$ and $`t=D^{1/4-\delta}`$. On each fine quaternion spinor label $`b`$ let $`k_\alpha(x,y)`$ be the probability kernel of the orthogonal projection onto a simultaneous Brandt eigenspace on $`Y`$, of rank $`r_\alpha`$. The constant eigenspace is omitted throughout. For the given admissible principal weights, let $`Y_*`$ be the set of records satisfying both of the following conditions:

* Their assigned radius is greater than $`\mathop{\rm arcosh} H`$.
* For every representing ideal pair $`(x,y)`$ in BP1 on its fine spinor label, there is an eigenspace $`\alpha`$ with $`k_\alpha(x,x)>r_\alpha t`$ and $`k_\alpha(y,y)>r_\alpha t`$.

Let $`p=S_1^*g`$ for any unit output $`g`$. Write $`p_>=(1-\Pi_{\mathcal A})p`$ for the part orthogonal to the full span over ideals of norm at most $`T`$. Then, uniformly in the assigned weights and $`g`$,
```math
 \left\|D_W^{1/2}\big(p-\mathbf1_{Y_*}p_>\big)\right\|_{\ell^2(\pi)}
     \le D^{-\min(\rho/3,\eta,\delta/3)+o_B(1)},\qquad
 \pi(Y_*)\le D^{-7/4+3\eta+o_B(1)} .                                   \tag{GB9}
```
The same comparison holds with the **full** principal adjoint in place of the first $`p`$ inside the norm, keeping $`p_>`$ defined from its centered part. In particular a principal witness of weighted norm at least $`c^d`$ with $`c>0`$ fixed retains that norm to relative error tending to zero **superexponentially in the degree** after the two restrictions in the displayed order. The spectral projection and the restriction to records can fail to commute.

For the proof, both $`p`$ and $`p_>`$ belong to the principal centered row space, by attainment of the fractional norm rows. On a fine spinor label $`b`$, either vector has conditional squared norm at most twice its global squared norm, by SCV4. The restriction lies in the span of the nonconstant projector kernels; these are orthogonal in $`\ell^2(\mu\otimes\mu)`$ with squared norms $`r_\alpha`$. Cauchy–Schwarz on this span gives at every pair representing a record $`i`$, for $`v=p`$ or $`p_>`$,
```math
  |v_i|^2\le 2\|v\|_{\ell^2(\pi)}^2\,Q(x,y),\qquad
  Q(x,y)=\sum_{\alpha}\frac{|k_\alpha(x,y)|^2}{r_\alpha}.             \tag{GB10}
```
Each positive projector satisfies $`|k_\alpha(x,y)|^2\le k_\alpha(x,x)k_\alpha(y,y)`$. If the second condition on $`Y_*`$ fails for even one representing pair, split the indices according to which of their diagonal values is at most $`r_\alpha t`$. For that pair $`Q(x,y)\le t(\mu_x^{-1}+\mu_y^{-1})\le4K_dMt`$, since the sum of all spectral projectors is the identity. Thus on the set $`E`$ failing this condition, $`|v_i|^2\le8K_d M t\|v\|^2`$. [Conditional norm comparison SCV4](spinor-component-energy-of-the-quaternion-period.md#a-bound-on-each-quaternion-spinor-label-before-joining-components). [Physical kernels and their probability normalization BP6](brandt-projectors-in-the-principal-period-adjoint.md#the-exact-finite-comparison-for-general-collars).

On the principal slice $`\Pr_\pi\{W>s\}\le C_B^dD^2s^{-3/2}`$. Integrating $`\mathbb E[\mathbf1_{E\cap\{W>s\}}|v|^2]/\|v\|^2\le\min(1,8K_d Mt\Pr\{W>s\})`$ in $`s`$ gives weighted squared energy on $`E`$ at most $`C_B^d(MtD^2)^{2/3}\|v\|^2\le D^{-2\delta/3+o_B(1)}`$. On the set failing the radius condition, the physical weight is at most $`C H^2`$ and the corresponding squared energy is at most $`D^{-2\eta+o_B(1)}`$. GB1 bounds the weighted squared norm of $`p-p_>`$ by $`D^{-2\rho/3+o_B(1)}`$. Taking square roots and summing proves the first bound in GB9. For the full version the genus-mean adjoint costs at most $`D^{-7/32+o_B(1)}`$ in weighted norm by CTP1. The principal sphere-packing tail for radii gives $`\pi(Y_*)\le C_B^dD^2(\sinh(\mathop{\rm arcosh} H))^{-3}`$, as claimed. The doubling of any incoming perpendicular shows that no record in $`Y_*`$ has an incoming arc of either rank up to distance cosine $`H`$, even from an omitted record. This implication uses the assigned radius and does not require inferring a large assigned radius from absence of arcs. [Radius tail BSP5](sphere-packing-in-binary-classes-of-small-effective-norm.md). [Doubling any perpendicular](individual-collars-from-quaternion-fourier-coefficients.md#doubling-any-perpendicular).

For every pair representing one of these remaining records there is, in particular, **one** unit simultaneous Hecke eigenfunction $`\phi`$, in an eigenspace of rank $`r_\alpha`$, satisfying
```math
      \min(|\phi(x)|^2,|\phi(y)|^2)\ge\tfrac12 r_\alpha D^{1/4-\delta} . \tag{GB11}
```
Indeed evaluation at $`x,y`$ in that eigenspace has Riesz vectors of norms $`\sqrt{k_\alpha(x,x)},\sqrt{k_\alpha(y,y)}`$. Align their phases so the inner product of their unit directions is nonnegative real, and take their normalized sum. Its scalar product with each unit direction has modulus at least $`1/\sqrt2`$. The eigenspace and function may depend on the representing pair. This is a necessary localization at two actual quaternion ideal classes for any full principal witness. It gives no lower bound on the number of records that satisfy it and admit such collars.
