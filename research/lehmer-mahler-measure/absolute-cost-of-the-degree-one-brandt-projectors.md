# Absolute cost of the degree-one Brandt directions

Consider the original unsmoothed, finite-split Salem synthesis $`\mathcal T`$ in even trace degree $`d`$. Write $`D=|D_F|`$, $`L`$ for the primitive relative-unit period, $`h=|C_E|`$, $`\pi`$ for proper quaternion genus probability, and $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. Fix a Salem measure ceiling $`B`$ and let $`d,D^{1/d}\to\infty`$. Throughout, $`c_B,C_B>0`$ are independent of the field. Give the principal slice $`\ell^2(I,\pi)`$ its isometric inclusion $`\iota f=\sqrt h\,\mathbf1_{a=1}f`$ in joint input probability. With $`P_{\rm c}`$ denoting quaternion centering, put $`S_1=\sqrt{hL}\,\mathcal T P_{\rm c}\iota`$. It is $`\sqrt L`$ times multiplication of the centered quaternion synthesis by the actual principal binary form $`H_1`$. [Joint product and principal normalization AC1–AC6](all-binary-genus-covariance.md).

Let $`\Sigma`$ be the totally positive squareclasses $`\nu`$ of even valuation at all finite primes. For each representative take the unique fractional ideal $`\mathfrak t`$ with $`\mathfrak t^2(\nu)=O_F`$ and the row on the original quaternion records
```math
 b_\nu(i)=\#\{z\in\mathfrak t^{-1}M_i:N_B(z)=\nu\}-M^{-1}.
```
This depends only on the squareclass. On the principal slice there is a simultaneous lower bound
```math
 S_1^*S_1\succeq \frac{c_B^d}{L D^{13/2}}
                         \sum_{\nu\in\Sigma} b_\nu\otimes b_\nu .       \tag{BI1}
```
In particular for every choice of complex coefficients there is an actual output satisfying
```math
 S_1^*g=\sum_\nu a_\nu b_\nu,\qquad
                  \|g\|^2\le C_B^d L D^{13/2}\sum_\nu|a_\nu|^2 .       \tag{BI2}
```
This bounds the inverse cost including cancellations and the averaged order-type projector in BP10, whose probability kernel uses $`M`$ times the average of these rows. The other binary slices of the joint adjoint may have nonzero values. An upper bound below shows that this entire subspace contributes vanishing normalized energy on every admissible collar assignment. [The exact Brandt projectors BP1–BP11](brandt-projectors-in-the-principal-period-adjoint.md). [The previous variational inverse formula](shell-counts-in-the-centered-period-adjoint.md#cost-of-realizing-a-prescribed-slice).

## A nonvanishing principal binary coefficient in every required chart

Use the finite diagonal chart $`m(t)`$ for $`\mathfrak t`$, and write $`A_t=N\mathfrak t`$. Its binary frequencies are in $`\mathfrak t^{-2}=\nu O_F`$. Suppose $`f\in\mathfrak t^{-1}`$ and $`(f)\mathfrak t`$ is prime to every base prime under the finite CT7 unit cutoff. Then the coefficient of $`H_1`$ at $`f^2`$ has absolute value at least $`2/(LA_t)`$. Indeed, quotient the representations $`N_{E/F}z=f^2`$ in $`\mathfrak t^{-1}O_E`$ by all relative norm-one units $`\{\pm\beta^j\}`$. The nonzero summands surviving the finite cutoff form finitely many such orbits, by the ideal divisor bound. Each contributes $`\pm2/(LA_t)`$ up to one common finite phase: the two signs of a representative contribute with the same sign, the positive generator preserves the summand, and the finite vector on its support takes values $`\pm1`$. This uses the orbit sum on the principal binary label, before averaging over torus classes. Its support is preserved by relative conjugation since both the ideal and the set of cutoff primes are stable. The orbit of $`f`$ survives. If any admitted orbit is fixed by conjugation then $`z/\bar z=(z/f)^2`$ is a unit. Hence $`z/f`$ is itself a relative norm-one unit. The orbit of $`f`$ is therefore the sole fixed orbit, so the number of admitted orbits is odd and their signed sum is nonzero. [The actual finite function CT7–CT8](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector). [Archimedean orbital factors HF2–HF5](hilbert-odd-torus-coefficients.md#2-the-hilbert-kernel-and-its-orbital-integrals).

Let $`\mathfrak q`$ be the product of all distinct base primes in this cutoff. Its norm is at most $`C_B^d`$, since it is supported above two and the relatively ramified primes, with $`N\mathfrak d_{E/F}\le4^d B^2`$. Choose a class in $`\mathfrak t^{-1}/\mathfrak q\mathfrak t^{-1}`$ generating the local quotient at every prime in $`\mathfrak q`$, by the Chinese remainder theorem for invertible ideals. In the real embeddings divide coordinate $`\sigma`$ by $`\sqrt{\nu_\sigma}`$. The dual of the resulting lattice for $`\mathfrak q\mathfrak t^{-1}`$ consists of the vectors $`(\sqrt{\nu_\sigma}\,z_\sigma)_\sigma`$ for $`z\in\mathfrak D^{-1}\mathfrak t\mathfrak q^{-1}`$. Every nonzero such vector has coordinate product in absolute value at least $`(D N\mathfrak q)^{-1}`$, since $`\sqrt{N\nu}N\mathfrak t=1`$. Its Euclidean length is at least $`\sqrt d(D N\mathfrak q)^{-1/d}`$. The Euclidean transference bound for the covering radius times the dual minimum is $`O(d)`$. Applying it to the chosen residue class gives a central representative with
```math
            d^{-1}\mathop{\rm Tr}_{F/\mathbb Q}(f^2/\nu)
                       \le C_B D^{2/d}.                                \tag{BI3}
```
[Euclidean transference theorem of Aggarwal and Stephens-Davidowitz](https://arxiv.org/abs/1907.09020). [Discriminant and local support conventions](two-torsion-in-the-first-cusp-frequency.md#the-kernel-and-the-missing-binary-two-torsion).

Among the nonzero positive Fourier coefficients of $`H_1`$ on this chart choose an index $`\eta`$ minimizing $`\mathop{\rm Tr}(\eta/\nu)`$. The trace is a positive rational integer; the preceding argument supplies an upper bound and the same lower bound $`2/(LA_t)`$ on the absolute value of any nonzero coefficient. For a nonzero quaternion norm on this chart write its output frequency as $`4\nu q`$, with $`q\in O_F`$ totally positive. Then $`\mathop{\rm Tr}q\ge d`$, with equality only for $`q=1`$ by the integral norm and arithmetic–geometric mean. At total frequency $`\xi=\eta+4\nu`$ on the centered principal product, every summand with nonzero binary coefficient must therefore have $`q=1`$ and binary frequency $`\eta`$. In particular its quaternion row is exactly $`b_\nu`$. The quaternion finite prefactor has modulus $`A_t^{-2}`$. The effective ideal norm of the total frequency satisfies
```math
       A=A_t^2 N\xi=N(4+\eta/\nu)
         \le (4+d^{-1}\mathop{\rm Tr}(\eta/\nu))^d
         \le C_B^d D^2.                                                \tag{BI4}
```
The constant quaternion Fourier term vanishes on the centered domain. No pass to the genus mean is used. [Fractional quaternion frequencies and binary scalings](low-quaternion-frequency-spikes-and-disjoint-tubes.md#actual-rows-on-the-binary-two-torsion-subgroup).

## A simultaneous estimate in the probability norm

For each ordinary class of $`\mathfrak t`$ use one ideal representative and the same diagonal chart throughout, rescaling $`\nu`$ by a base square as needed. Within this chart the total frequencies selected in BI4 for distinct squareclasses give distinct orbits under unit squares. To see this, suppose the two frequencies coincide after multiplying the second by $`e^2`$ for a unit $`e`$. Its binary term remains nonzero at $`e^2\eta'`$, by the diagonal unit action preserving the scalar line. The quotient $`e^2\nu'/\nu`$ is a totally positive unit other than one. Its trace exceeds $`d`$. Consequently $`\mathop{\rm Tr}(e^2\eta'/\nu)<\mathop{\rm Tr}(\eta/\nu)`$, contrary to the choice of $`\eta`$. Distinct ideal classes here are distinct cusps of the maximal adapted group. [Chart widths, unit action and maximal cusps](two-torsion-in-the-first-cusp-frequency.md#which-rows-occur).

Write $`C_u`$ for the number of rational lines with normalized height at least $`u=c_0^d/D`$, pulled back from the maximal adapted quotient, with $`c_0>0`$ a sufficiently small constant depending only on the ceiling. For the single row selected at $`\xi`$, take only the box $`1<\xi_j y_j<3/2`$ in the imaginary coordinates. Its normalized height $`y=D\prod_j(\xi_j y_j)/A`$ exceeds $`u`$ by BI4. Its translates by distinct unit squares do not overlap. If both boxes contained one point, the ratio at each coordinate would give $`2/3<\sigma(e^2)<3/2`$ for a unit $`e`$. Every conjugate of the algebraic integer $`e^2-1`$ would have absolute value less than one, forcing $`e^2=1`$. Thus the box itself is an injective subset of the unit-shape quotient with its usual ineffective central sign counted once.

On a horizontal translation torus within the box, with probability measure $`dx`$, extract the coefficient of $`S_1 v`$ at $`\xi`$ by weighted Cauchy–Schwarz. The squared modulus of its Fourier integral is at most
```math
    \left(\int |S_1 v|^2 C_u^{-1}\,dx\right)
    \left(\int C_u\,dx\right).
```
Here $`C_u\ge1`$ because the chosen line qualifies. The second integral is uniformly at most $`C_B^d\sqrt D`$. Indeed HSC2 gives the horizontal mean of the other lines as $`y/\sqrt D`$ times the sum over integral ideals $`\mathfrak b`$ of $`\varphi_F(\mathfrak b)V_d(uy(N\mathfrak b)^2)`$. With $`n=N\mathfrak b`$ use $`V_d(t)\le\pi^d/t`$, $`\varphi_F(\mathfrak b)\le n`$ and truncate at $`n\le X=(uy)^{-1/2}\le1/u`$. For $`X\ge1`$ the sum of reciprocal ideal norms through $`X`$ is at most $`X^{1/\log d}\zeta_F(1+1/\log d)\le C_B^d`$ by the trace-discriminant and prime-ideal estimates. Thus the contribution of the other lines is at most $`C_B^d/(u\sqrt D)`$. The pullback of the count to the finite patch has the same horizontal probability mean. [Exact horizontal count and truncated ideal sum HSC2–HSC5](horizontal-mean-of-the-rational-line-count.md).

Before dividing by this horizontal mean, the integral of the squared Fourier coefficient of the chosen row over its box is bounded below by
```math
 \frac{2\kappa'\pi^d}{L D^2\zeta_F(2)} A^{-2}
    \left(\int_1^{3/2} z e^{-4\pi z}\,dz\right)^d
                      |\langle v,b_\nu\rangle_\pi|^2 .                 \tag{BI5}
```
In fact the coefficient of the product scaled by $`\sqrt L`$, before its exponential height factor, has modulus at least $`2|\langle v,b_\nu\rangle|/(\sqrt L A_t^3)`$. The horizontal volume is $`A_t^2/\sqrt D`$, the finite probability factor is $`\kappa'/(2V_{\rm src})`$ with $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$, and the change of variables $`z_j=\xi_j y_j`$ gives $`A_t^4 A^{-2}`$. This is the embedded-cusp calculation on an injective shape box in the unfolded upper-stabilizer quotient. [Translated-cusp integral and all six finite scaling factors](two-torsion-in-the-first-cusp-frequency.md#the-contribution-in-the-original-probability-norm).

Above each ordinary cusp there are at most $`2^d`$ rows, since the positive generators of a fixed principal ideal differ by units and $`|O_F^\times/(O_F^\times)^2|=2^d`$. For that cusp the sum of the integrals of $`|S_1v|^2/C_u`$ on the boxes is therefore at most $`2^d`$ times the integral over the whole retained patch above $`u`$. The upper-stabilizer quotient of each maximal cusp counts one occurrence for each rational line of its class. At the scalar level the full pullback has the same count pointwise and each retained patch is a subset. Consequently the sum over cusps of these patch integrals is at most the original Petersson probability norm squared, since the division by $`C_u`$ cancels the total available multiplicity. Using $`A^{-2}\ge c_B^dD^{-4}`$, $`(\kappa')^{-1}\le C_B^d`$ and the horizontal estimate proves BI1. To obtain BI2 define the functional $`S_1v\mapsto\langle v,\sum a_\nu b_\nu\rangle`$ on the image of $`S_1`$. Cauchy–Schwarz and BI1 bound its squared norm by the right side of BI2. Its Riesz representative on that image gives the asserted output. [Scalar finite sheet factor MR3](physical-split-prime-rows-on-the-genus-mean.md).

At $`\nu=1`$ the exact principal binary coefficient at one gives $`A=5^d`$. One can use the embedded chart $`u=1`$ directly: the cost for this single unnormalized row is at most $`C_B^d LD^2`$. More generally, if the chosen row in BI4 has $`A\le c_1^d D`$ for fixed $`c_1`$, its embedded cost is at most $`C_{B,c_1}^d L D^2 A^2`$, by integrating the gamma product $`J_d(t)=\int_{\prod z_j>t^d}\prod_j z_je^{-4\pi z_j}\,dz_j`$ on a fixed box above $`c_1`$.

## How many simultaneous directions occur

For distinct squareclasses in $`\Sigma`$ a pair of represented vectors cannot be linearly dependent over $`F`$. The integral-content covariance estimate therefore gives, uniformly,
```math
 |\mathbb E_\pi b_\nu b_{\nu'}|
      \le C_B^d D^{-5/2}+M^{-2} \qquad(\nu\ne\nu').                  \tag{BI6}
```
Indeed the allowed polar term is in $`(\mathfrak t\mathfrak t')^{-1}`$ in a box of half-widths $`2\sqrt{\nu_\sigma\nu'_\sigma}`$. After multiplying by the ideal norm of $`\mathfrak t\mathfrak t'`$ the product of these widths is $`2^d`$. The translated ideal-box bound gives at most $`C^d`$ possibilities. For each one the effective discriminant ideal in DCQ2 has norm at most $`4^d`$, so the proper mean of independent pairs is at most $`C_B^d D^{-5/2}`$. Each raw mean is $`1/M`$. The diagonal variance is at least $`2/M-1/M^2`$ because every nonzero representation comes with its negative. There are at most $`2^d |\mathrm{Cl}(F)[2]|\le D^{1/2+o(1)}`$ squareclasses in this family. The off-diagonal absolute row sums are $`o(1/M)`$, hence the full Gram of the $`b_\nu`$ is at least $`M^{-1}I`$ eventually. In particular BI1 gives at least $`|\Sigma|`$ squared singular values of $`S_1`$ at least $`c_B^d/(LD^{13/2}M)`$. [Projective quaternion pair means DCQ2](centered-quaternion-coefficients-across-diagonal-cusps.md#quaternion-pairs-with-two-fractional-ideals). [The exact norm group and class-number bound BP9](brandt-projectors-in-the-principal-period-adjoint.md#which-records-can-any-degree-one-row-detect).

One obtains a stronger scale on joint inputs whose binary label is allowed to depend on the norm. Write $`\Sigma_E\subset\Sigma`$ for the classes represented by $`N_{E/F}(E^\times)`$ and $`a_\nu`$ for their binary labels in FSH4. For each $`\nu\in\Sigma_E`$, the joint row at $`5\nu`$ is supported at $`a_\nu`$, with quaternion row $`b_\nu`$ and the binary unit coefficient of modulus $`2/(L A_t)`$. Put $`v_\nu(a,i)=\sqrt h\,\mathbf1_{a=a_\nu}b_\nu(i)`$. On the joint centered domain the normalized synthesis $`S_{\rm c}=\sqrt{hL}\,\mathcal T P_{\rm c}`$ satisfies
```math
 S_{\rm c}^*S_{\rm c}\succeq
 \frac{2\kappa'\pi^d}{LD^2\zeta_F(2)}\,5^{-2d}J_d(5D^{-1/d})
                   \sum_{\nu\in\Sigma_E} v_\nu\otimes v_\nu .          \tag{BI7}
```
Use the disjoint embedded cusp regions of FSH1 and their orthogonal frequency orbits. At one of these frequencies the only positive quaternion term is $`4\nu`$, by the algebraic integer norm bound in CCQ2; the quaternion constant is removed. For identical binary labels BI6 bounds the off-diagonal scalar products of these rows, and for different labels they are zero. Thus at least $`|\Sigma_E|`$ squared singular values of the centered joint synthesis are at least $`c_B^d/(LD^2M)`$. This statement uses the original unsmoothed norm. [The binary squareclass group and the unit rows](two-torsion-in-the-first-cusp-frequency.md). [Physical mixed coefficient CCQ2](low-quaternion-frequency-spikes-and-disjoint-tubes.md#actual-rows-on-the-binary-two-torsion-subgroup).

## Why these unconditional inverse bounds do not give the gap

Take any physical weight $`W_i\ge0`$ on the principal binary slice. BI1 after positive compression gives
```math
 \|S_1 D_W^{1/2}\|^2\ge
 \frac{c_B^d}{L D^{13/2}}
 \sup_{\sum|a_\nu|^2=1}\sum_i\pi_i W_i
                   \left|\sum_\nu a_\nu b_\nu(i)\right|^2 .            \tag{BI8}
```
For the averaged type projector one can insert equal coefficients and use its exact weighted norm in BP11. This is an absolute lower bound with the norm of the required output accounted for.

There is an obstruction that applies even if a cheaper realization is found. Write $`\Pi`$ for the $`\pi`$-orthogonal projection onto the span of *all* the $`b_\nu`$. Every nonzero vector $`v`$ in this span satisfies
```math
         \max_i |v_i|^2\le C(1+K_d)^3 M\,\mathbb E_\pi|v_i|^2,
           \qquad K_d=\max(60,16d^2),                                  \tag{BI9}
```
eventually. For any given record the left and right orders must be rationally conjugate for a degree-one row to be active. Fix one quaternion carrying the right order to the left order. The reduced-norm squareclasses of all such quaternions lie in a coset of the norm image of the rational normalizer of the right order modulo $`F^\times`$. That finite rotation group has order at most $`K_d`$, so at most $`K_d`$ rows have a nonzero **uncentered** value at this record. Each such value is at most $`2K_d`$ by BP5 and QRC1. For coefficients $`a_\nu`$, Cauchy–Schwarz bounds the pointwise absolute value of the raw sum by $`2K_d^{3/2}\|a\|_2`$; centering costs at most $`|\Sigma|^{1/2}\|a\|_2/M`$. The Gram lower bound following BI6 supplies BI9. This controls interference throughout the full group, even for squareclasses outside the binary norm subgroup. [Order-type support and the genuine norm permutations](brandt-projectors-in-the-principal-period-adjoint.md#which-records-can-any-degree-one-row-detect). [Rational quaternion rotation groups QRC1](ordinary-counts-and-stabilizers-of-quaternion-records.md#finite-rotations).

For every admissible collar assignment $`W_i=A_5(s_{1,i})`$ and unit physical output $`g`$, it follows that
```math
      \mathbb E_\pi W_i\,|(\Pi S_1^*g)_i|^2\le D^{-1/6+o_B(1)}.       \tag{BI10}
```
Indeed the unweighted squared norm of $`S_1`$ is at most $`D^{-5/2+o_B(1)}`$ by the full centered norm estimate. The orthogonal projection retains this bound. The principal binary class has an allowed rational direction with content norm $`P_1\le C_B^d`$. The sphere-packing estimate CCQ1 therefore bounds the weighted energy by $`C_B^dD^{4/3}(P_1^2 C_v)^{2/3}\mathbb E|v|^2`$, where $`C_v=\max|v_i|^2/\mathbb E|v_i|^2`$. Substituting BI9 and $`M=D^{3/2+o(1)}`$ proves BI10. The same upper bound holds for the principal projection with the inverse square root of the scalar frame allowed in CTP, by its stated unweighted centered norm bound. Thus perfect inverse control on these directions alone would still leave the absolute weighted comparison for other principal quaternion directions, and for other binary labels, unresolved. [Geometric concentration inequality CCQ1](low-quaternion-frequency-spikes-and-disjoint-tubes.md#an-individual-quaternion-distribution-in-a-binary-class). [Absolute centered norm and Salem gap criterion CTP2](the-centered-period-on-large-disjoint-geodesic-tubes.md#reduction-to-one-radius-and-a-set-of-separated-geodesics).
