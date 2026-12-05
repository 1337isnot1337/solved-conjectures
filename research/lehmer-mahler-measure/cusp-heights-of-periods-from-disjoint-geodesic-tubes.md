# Cusp heights of periods from disjoint geodesic tubes

Use the even-degree Salem model with a bounded measure ceiling $`B`$, quaternion algebra split at every finite place, trace-field degree $`d\to\infty`$, and trace-field discriminant $`D`$ with $`D^{1/d}\to\infty`$. Give the joint input its original probability $`\pi_i/h`$ on binary and quaternion labels $`(a,i)`$. The weights $`A_{a,i}=A_5(s_{a,i})`$ come from any admissible family of disjoint lifted tubes, including self-translates. Write $`D_A`$ for their diagonal matrix.

For the ordinary period operator $`S=\sqrt{hL}\,\mathcal T`$, take a unit input $`v`$ and put $`f=S D_A^{1/2}v`$. If $`\|f\|^2\ge c^d`$ for fixed $`c>0`$, its fraction of Petersson mass above maximal normalized cusp height $`D^\tau`$ satisfies
```math
 \frac{\displaystyle\int_{\{U_*\ge D^\tau\}}|f|^2\,d\mu}{\|f\|^2}
 \le D^{-(20\tau-19)/6+o_{B,c,\tau}(1)}
         \qquad(19/20<\tau<1).                                       \tag{CTH1}
```
For example, the fraction above $`D^{39/40}`$ is at most $`D^{-1/12+o(1)}`$. The estimate covers all cusps and is conditional on a tube assignment reaching the indicated scale. [Height and full Petersson estimate FR3](frequency-rank-and-the-full-period-spectrum.md#positive-approximation-by-finitely-many-coefficient-maps). [Volume normalization and weighted genus mean](the-centered-period-on-large-disjoint-geodesic-tubes.md).

## Low physical frequencies on all finite sheets

Fix $`0<\kappa<1/20`$ and $`T_0=D^\kappa`$. In the unweighted joint input, let $`\Pi`$ project orthogonally onto the span of the Riesz representatives of all Fourier coefficient maps of $`\mathcal T P_{\rm c}`$ of physical frequency $`x\le T_0/D`$, across every cusp and scalar sheet. Here $`P_{\rm c}`$ subtracts the quaternion mean at each binary class. Put $`S_{\rm c}=\sqrt{hL}\,U\mathcal T P_{\rm c}`$ with $`U=1`$ or the inverse square root of the scalar Rallis operator on its positive range. The projection is defined by the ordinary Fourier rows for both choices of $`U`$. Then
```math
 \big\|D_A^{1/2}\Pi S_{\rm c}^*\big\|^2
     \le D^{-1/6+10\kappa/3+o_B(1)} .                                \tag{CTH2}
```

Use the relative finite coordinates in which the quaternion quadratic form is the reduced norm, $`M_i`$ is locally unimodular, and the actual vector is the indicator of $`2M_i`$. At a base cusp represented by the idèle $`t`$, a finite sheet has point $`m(t)k`$, with $`k`$ in the relative maximal compact. Set $`\mathfrak t=t\widehat O_F\cap F`$. The physical frequency of index $`\eta`$ is $`x=(N\mathfrak t)^2N\eta/D`$ in the common positive coordinates. Transport to a rational chart preserves this frequency. [Scalar branches and signed frames](critical-low-frequency-mass-of-the-genus-mean.md#majorizing-the-actual-finite-translates).

The full-lattice indicator is fixed by the relative maximal compact at each finite place. In the Schrödinger model $`\omega(m(s))`$ acts by a scalar times evaluation at $`s z`$, and $`\omega(n(b))`$ acts by multiplication by $`\psi(bQ(z))`$. Thus the old vector is a common scalar times $`\omega(m(1/2))\mathbf{1}_{M_i}`$. Write the local Iwasawa decomposition
```math
 k m(1/2)=n(b)m(s)k',\qquad k'\in{\rm SL}_2(O_v).
```
The bottom row on the left has entries $`k_{21}/2,2k_{22}`$. On the right its minimum valuation is $`-v(s)`$ because the bottom row of $`k'`$ is primitive. For $`e=v(2)`$ it follows that $`-e\le v(s)\le e`$. The fractional ideals $`\mathfrak s`$ given by the local choices number at most $`\prod_{v\mid 2}(2e_v+1)\le3^d`$, and $`N\mathfrak s\le2^d`$. The global quaternion coefficient at any nonzero norm $`\nu`$ is a scalar times
```math
 r_i(\nu;(\mathfrak t\mathfrak s)^{-1})
   =\#\{z\in(\mathfrak t\mathfrak s)^{-1}M_i:Q(z)=\nu\}.
```
Indeed $`m(t)n(b)m(s)=n(t^2 b)m(ts)`$, so the unipotent multiplies the entire norm shell by one phase. The diagonal scalar and the phase are independent of $`i`$. This exact description applies to linear combinations of the rows after centering. [Full quaternion indicator and old vector](full-level-genus-fourier-coefficients.md#1-the-full-lattice-and-its-spherical-section). [Local Weil operators, Kudla and Yang, §2](https://people.math.wisc.edu/~tonghaiyang/2013-Kudla-Yang-ThetaPullback.pdf#page=8).

Fix a binary class $`a`$ and a nonzero summand in a centered mixed row there. The binary index $`\alpha=\eta-\nu`$ and the quaternion index $`\nu`$ are both strictly inside the positive coordinate box of $`\eta`$. Put $`\mathfrak b_0=4\mathfrak d_{E/F}`$. The binary support bound gives a rational element $`x_\alpha`$ of norm $`\alpha`$ with
```math
 \mathfrak l=\mathfrak b_0\mathfrak t O_E(x_\alpha)I_a^{-1}
            \subseteq O_E,\qquad
 N_E\mathfrak l\le (N\mathfrak b_0)^2 T_0\le C_B^d T_0 .
```
Here $`N_E`$ is the absolute norm. Any nonzero compact-orbit contribution on the fixed class gives this identity, with a rational norm-one factor absorbed into $`x_\alpha`$. It gives a timelike binary direction of content-ideal norm $`P_a\le C_B^d T_0`$ by BSP3 with extended denominator $`\mathfrak b_0O_E`$. This one choice serves the entire occupied slice. [Compact orbit ideals LGM3](critical-low-frequency-mass-of-the-genus-mean.md#pure-binary-rows-and-their-multiplicities-across-cusps). [Content of a timelike direction BSP3](sphere-packing-in-binary-classes-of-small-effective-norm.md#a-rational-direction-with-controlled-integral-content).

The class of $`\mathfrak l`$ determines the image of $`[\mathfrak t]`$ in $`\mathrm{Cl}(E)`$ for this $`a`$. The capitulation kernel has size at most four. The number of choices of $`\mathfrak l`$ is at most $`C_B^d T_0`$, by Rankin summation with exponent $`1+1/\log d`$ and $`\zeta_E\le\zeta_F^2`$ on the real line above one. Use one representative per base cusp ideal class. Thus on the fixed slice at most $`C_B^d T_0`$ representative ideals $`\mathfrak q=\mathfrak t\mathfrak s`$ occur. The integral effective quaternion norm ideal $`\mathfrak n=(\nu)\mathfrak q^2`$ has norm at most $`4^d T_0`$. There are at most $`C_B^dT_0`$ such ideals, and for fixed $`\mathfrak q,\mathfrak n`$ there are at most $`2^d`$ generator choices modulo squares of base units. Multiplication by a base unit identifies the counts within each square orbit. Consequently at most $`C_B^dT_0^2`$ distinct quaternion labels occur on each slice. [Capitulation bound](upper-bound-on-the-localized-genus-period.md#4-capitulation-times-the-unit-index-is-at-most-four). [Moving-parameter ideal estimates](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

The covariance estimate for different projective norm lattices now bounds the ratio of the maximum squared modulus of any nonzero combination on the slice to its quaternion mean square by $`C_B^dD^{3/2}T_0^3`$. Its cutoff can be enlarged from $`T_0`$ to $`C_B^dT_0`$ since the covariance proof has a strict exponent margin and $`C_B^d=D^{o_B(1)}`$. Apply the reversible perpendicular estimate (CCQ1) with $`P_a\le C_B^d T_0`$ and sum over $`a`$. For every $`p`$ in the projected span,
```math
 \mathbb E_{\pi_i/h} A_{a,i}|p_{a,i}|^2
     \le C_B^d D^{7/3}T_0^{10/3}\|p\|^2 .
```
For $`p=\Pi S_{\rm c}^*g`$ with unit $`g`$, orthogonal contraction gives $`\|p\|^2\le D^{-5/2+o_B(1)}`$ in both period normalizations. This proves (CTH2). [Covariance for different projective norm lattices](centered-quaternion-coefficients-across-diagonal-cusps.md). [Packing for a quaternion coefficient CCQ1](low-quaternion-frequency-spikes-and-disjoint-tubes.md#an-individual-quaternion-distribution-in-a-binary-class).

## Bounding the ordinary period in the deep cusps

Take $`U=1`$ in this section. For $`f`$ as in (CTH1) set $`f_{\rm hi}=S_{\rm c}(1-\Pi)D_A^{1/2}v`$. The squared norm of the difference is at most $`D^{-\gamma+o_B(1)}`$ with $`\gamma=1/6-10\kappa/3`$. Indeed the genus-mean operator has weighted squared norm at most $`D^{-7/16+o_B(1)}`$ by CTP1, and the centered low projection satisfies (CTH2) by duality. Apply the triangle inequality before squaring. Relative to $`\|f\|^2\ge c^d`$ this costs $`D^{-\gamma+o_{B,c}(1)}`$, since the root discriminant grows. Hence $`\|f_{\rm hi}\|/\|f\|=1+o(1)`$.

Every ordinary Fourier coefficient of $`f_{\rm hi}`$ of physical frequency at most $`T_0/D`$ vanishes on every sheet, by the definition of the input projection. For $`19/20<\tau<1`$, choose $`1-\tau<\kappa<1/20`$. In FR3 take $`u=D^\tau`$ and $`X=T_0/D`$. Its tail factor is at most $`C^d(1+X)\exp(-2\pi d (uX)^{1/d})`$. Since $`uX=D^{\tau+\kappa-1}`$ and the exponent there is fixed positive, this factor is smaller than $`D^{-K}`$ for any fixed $`K>0`$ eventually. It bounds the ordinary mass fraction of the deep region because $`u\ge1`$. The triangle inequality on that region gives the fraction in (CTH1) at most $`D^{-\gamma+o_{B,c,\tau,\kappa}(1)}`$. Taking the limsup of its logarithm divided by $`\log D`$, then letting the fixed $`\kappa`$ decrease to $`1-\tau`$, proves (CTH1).

The lower-bound question concerns the centered periods on disjoint tubes whose energy lies at smaller cusp heights. The estimate above bounds the deep part of every candidate of appreciable norm.
