# Two compact projections carry the signed principal Salem period

Fix a Salem measure ceiling $`B`$. In the five-dimensional principal packet take the even trace degree $`d`$, trace discriminant $`D`$, quaternion algebra split at every finite place, and the finite binary character of (DF1). Assume $`d,D^{1/d}\to\infty`$. Let $`\beta`$ be the primitive positive norm-one unit, $`L=\log\beta`$, and $`\tau=\beta+\beta^{-1}`$. For the geometric input $`g`$, write $`e=e(g)`$ for its finite evaluation vector in the Parseval frame and $`\rho`$ for the action of the ambient lattice compact $`K`$. Take a maximal quaternion order as base. Set
```math
 v_0=1,\qquad v_1=1+\beta,\qquad
 \mathfrak q_0=\mathrm{par}(\tau^2-4),\qquad
 \mathfrak q_1=\mathrm{par}(\tau-2).
```
Here the parity ideal consists of the primes occurring to odd exponent. Let $`K_i\subset K`$ fix $`v_i`$ pointwise. The operator $`P_i`$ is Haar probability projection for this full finite integral stabilizer in the given representation. Put $`r=(-\mathrm{conj}_E)\perp\mathrm{conj}_B`$ and $`w=(1-\rho(r))e`$. The two compact terms are
```math
 A(g)=\frac12\sum_{i=0}^1c(\mathfrak q_i)\|P_i w\|^2
     =2\sum_{i=0}^1c(\mathfrak q_i)\|P_i e\|^2 .              \tag{SP1}
```
Use the actual one-line density $`c`$ from (CR6) and the signed mass $`\mathcal M`$ from (SF10). For the period-two norm minimizer $`g_*`$ there is an absolute $`c'>0`$ with
```math
 0\le\frac{\mathcal M(g_*)-A(g_*)}{\mathcal M(g_*)}
 \ll_B\exp\left(-\frac{c'd}{L\log^{26}(6d)}\right).                \tag{SP2}
```
In particular two prescribed rational tangent lines suffice to any fixed relative accuracy for large fields in this regime. Each projection can still have growing rank. The two orientations reinforce each other after projection at each of these lines. [Signed comparison and definition of the minimizer](the-full-signed-principal-period-at-growing-discriminant.md). [Two normal lines and the unsigned density estimate](two-normal-lines-carry-the-principal-coplanar-density.md).

## Averaging the quaternion records at finite level

Let $`v`$ be any nonzero rational spacelike binary vector. Put $`J=\mathrm{SO}(v^\perp)`$ fixing $`v`$, $`H=\mathrm{SO}(N_B)`$, $`K_v=K\cap J(\mathbb A_f)`$, and $`U=K\cap H(\mathbb A_f)`$. The quaternion genus is represented by $`h_j\in H(\mathbb A_f)`$ with weights $`1/w_j`$, where $`w_j`$ is the order of the proper stabilizer. A coarse component $`C`$ means a double coset for $`J(F)^+`$ and $`K_v`$, where the plus sign preserves the primary sheet. Select $`h_C`$ in that component and write $`h_j=\gamma_j h_C k_j`$ for its records, with $`\gamma_j\in J(F)^+`$, $`k_j\in K_v`$. Let $`\Gamma_C=h_C^{-1}J(F)^+h_C\cap K_v`$, acting through its finite image. For every $`U`$-fixed vector $`a`$ in a finite-level unitary $`K`$-representation,
```math
 \frac{\sum_{j\in C} w_j^{-1}P_{\Gamma_C}\rho(k_j)a}
      {\sum_{j\in C}w_j^{-1}}=P_{K_v}a.                              \tag{SP3}
```
To prove this choose an open normal subgroup $`K'\subset K_v`$ acting trivially and take $`V=UK'`$. Strong approximation for the spin group of $`v^\perp`$ identifies $`J(F)^+\backslash J(\mathbb A_f)/V`$ with the finite squareclass quotient of the finite idèles by squares, totally positive rational scalars and $`\theta(V)`$, where $`\theta`$ is the spinor norm. Indeed the five-dimensional spin group is simply connected and noncompact at the primary real place. Once spinor classes agree, a finite adelic spin lift can be approximated inside the prescribed open transporter. Rational totally positive spinor classes and all finite local classes already occur on $`H`$, by two quaternion reflections and the reduced norm theorem. This proof works for every such $`V`$, including at two. [Spinor components, mass and rational norm classes](spinor-components-of-unit-marked-salem-lattices.md). [Schulze-Pillot, Theorem 9.15](https://arxiv.org/pdf/2008.12847#page=132).

The quaternion mass pushes forward uniformly to that refined finite group. It comes from invariant measure on $`H(F)\backslash H(\mathbb A_f)`$, and right multiplication by a quaternion idèle translates its spinor class by any class. On conditioning on $`C`$, the remaining classes therefore have equal mass. Haar measure on $`K_v`$ gives those same classes equal mass, since its spinor map reaches the kernel of the descent from $`V`$ to $`K_v`$. In the fiber over $`C`$ they are exactly the double cosets $`\Gamma_C\backslash K_v/V`$. The function $`k\mapsto P_{\Gamma_C}\rho(k)a`$ is constant on each, since $`V`$ fixes $`a`$. Its conditional quaternion mean equals its Haar integral on $`K_v`$, proving (SP3). This uses the weights of every proper quaternion record.

## Reversal and density at the two tangent lines

The future normal lines perpendicular to $`v_0,v_1`$ have representatives $`n_i=(\beta-\beta^{-1})v_i`$, up to base scalars. Their binary time-preserving reversals are $`x\mapsto(n_i/\bar n_i)\bar x`$, with multipliers $`-1,-\beta`$. Extend each by conjugation of the base quaternion order, obtaining $`r_i\in K`$. It fixes the foot, negates the tangent, and permutes quaternion records by conjugation. The two induced vectors obey $`\rho(r_i)e=\rho(r)e`$, since $`\rho(\beta)e=e`$ and the binary reversal conjugates $`\beta`$ to $`\beta^{-1}`$. The integral quaternion group $`U`$ fixes $`e`$ and is normalized by $`r_i`$, hence also fixes $`w`$. [Finite coefficient and geodesic stabilizers](joint-binary-quaternion-packet.md).

Take $`b=(-1_E)\perp 1_B`$ in the finite compact. The binary torus character gives $`\rho(b)e=-e`$. At either foot $`r_i b`$ fixes $`v_i`$ pointwise and preserves the full integral lattice. Hence $`P_i\rho(r_i)e=P_i\rho(r_i b)\rho(b)e=-P_i e`$. In particular $`P_i w=2P_i e`$ exactly. This identity holds after passage to every realized cyclic frame. [Finite torus sign](odd-twisted-km-period.md#1-a-quadratic-character-with-the-required-signs).

For a fixed $`i`$, use the parametrizations taking $`+v_i`$ to the selected ray. The binary source normalized in this way is $`O_E`$ for every incoming center since the normal has no split-ideal factors. The normalized embedding fixes $`v_i`$ and preserves the future sheet. Any other principal parametrization with the same axial orientation differs by an integral positive norm-one unit, absorbed by the axial translations. A point and its marked ray determine the binary plane; an isometry fixing the normalized vector and its future foot fixes the binary plane pointwise. Thus within each component the distinct centers correspond to the quaternion records in (SP3), with stabilizer order $`w_j`$. The opposite orientation contributes the parametrization transported by $`r_i`$, even when its quaternion record is self-reversing. Its signed coefficient has the opposite sign, so after transport to $`C`$ the coalesced vector is $`\rho(k_j)w`$, up to the common sign convention for that ray. This parametrizes both choices of ray over all records: a parametrization at the negative ray becomes one at the positive ray for the reversed record. [Integral parametrization of a coplanar lift](counting-coplanar-returns-from-every-binary-label.md#one-source-lattice-for-each-normal-line-and-height). [Ray counting and signed coalescence](nonconstant-spectrum-of-the-signed-common-tangent-operator.md).

Distinct $`i`$ give disjoint ray components: $`N(v_1)/N(v_0)=2+\tau`$ cannot be a square in $`F`$. Otherwise $`t=(1+\beta)/\sqrt{2+\tau}`$ would have $`t^2=\beta`$ and relative norm one. Both it and its inverse are integral since their squares are integral. Adjusting its sign at the primary place would contradict primitivity of $`\beta`$. No other principal marking occurs in either component: normalizing to fix the common tangent gives the same binary source ideal, so transforming back to the principal parametrization changes it only by an integral unit or its binary reversal. For a given component with $`m_C=\sum_{j\in C}1/w_j`$, orbit counting gives $`m_C/\mathrm{vol}(O_C)=c(\mathfrak q_i)`$. Indeed the complete fixed-line count on any of its targets is the sum over exactly these point orbits, each with density $`1/(w_j\mathrm{vol}(O_C))`$ per hyperbolic ball volume. Its one-line limit is (CR6). Summing $`m_C`$ over these components gives the full quaternion mass. Formula (SP3), followed by the factor $`1/2`$ for the two ray markings in (SF10), now gives (SP1) as the exact contribution of the two lines. [One-line fixed-field count and normalization](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions).

## Uniform losses in the signed estimate

Write $`T_d=\sqrt d\,\log^{3/2}(6d)`$, $`c_0=2\pi^2/3`$ and $`R_E=N_F\mathfrak d_{E/F}`$. The Vandermonde bound and prime counts in (TN5)–(TN7) give
```math
 \log R_E+\log\zeta_F(3/2)+\sum_{\mathfrak p\mid2}(N\mathfrak p)^{-1}
       \ll_B T_d .                                                       \tag{SP4}
```
For the last sum use (LF6) at $`q=2^f\le d`$: its contribution per $`f`$ is at most $`1+O(\sqrt{d\log(6d)/2^f})`$. The remaining dyadic powers contribute at most $`d\sum_{2^f>d}2^{-f}`$. Thus factors $`1+O(q^{-1})`$ at the relatively unramified dyadic places, and factors $`q^{O(\delta)}`$ at ramified places with relative discriminant exponent $`\delta`$, cost at most $`\exp(O_B(T_d))`$.

First refine (SF5) for *every* tangent, including those of nonunit primitive norm. At a dyadic place whose binary integer algebra is split or unramified, write $`e_v=v(2)`$ and $`\epsilon=+1`$ or $`-1`$ respectively. The local reciprocal product mass in (SF4) is at most $`q^{4(e_v-1)}`$ times
```math
 \begin{cases}
 q^2(q^2+\epsilon q+1), & \overline{N(v)}\ne0,
 \\ (q^2+1)(q^2+q+1), & \overline{N(v)}=0.
 \end{cases}                                                          \tag{SP5}
```
Scale $`v`$ to be primitive. The second case is possible only for split binary algebra. Modulo the uniformizer, a prescribed nonzero norm has $`q^5-\epsilon q^2`$ representatives, and zero has $`q^5+\epsilon(q-1)q^2-1`$ nonzero representatives. One can count these by adding each hyperbolic pair $`ab`$, whose fibers have $`q-1`$ and $`2q-1`$ elements for nonzero and zero values, to the binary norm. Each primitive solution lifts in $`q^5`$ ways per digit, since its polar derivative is onto. The norm-one units move a primitive binary vector into $`(q-\epsilon)q^{e_v-1}`$ distinct residues modulo $`\pi^{e_v}`$. For an unramified field this follows from surjectivity of norm on units at every digit by the residue trace; for a product it follows by inverting the unit component. The torus action on this orbit is free modulo the congruence kernel. Divide the bound on the ambient orbit by this torus orbit using the local transporter inclusion in (SF4) with $`\delta=0`$. This gives (SP5), in particular $`q^{4e_v}(1+O(q^{-1}))`$.

At these same places the spinor norm of the full ambient compact consists of unit classes. To see the inclusion, split off the two quaternion hyperbolic pairs by integral Eichler transformations, unit changes of hyperbolic basis and interchanges inside a pair, as in (UCQ1). A primitive isotropic vector must have a unit hyperbolic coordinate when the residual binary plane is anisotropic. In the split case use three hyperbolic pairs. These operations have unit spinor class. In the remaining unramified binary plane all integral isometries are unit norm-one multipliers, possibly followed by conjugation. A multiplier $`z/\bar z`$ can use a unit $`z`$ by rescaling by a base scalar; it is a product of reflections in $`z`$ and $`1`$. Conjugation reflects in an anti-invariant unit obtained from the difference of conjugates of an integral basis generator. Thus (SF3) costs no factor two here, since the integral quaternion group already reaches every unit spinor class. At relative ramification (SF3)–(SF4) have extra factors at most $`q^{O(\delta)}`$. With (SP4) this proves for the arithmetic marked stabilizer at every individual center
```math
        \|P_{\Gamma_C}e_j(g)\|^2\le 16^d\exp(O_B(T_d)).                 \tag{SP6}
```
Transport and coalescence cost at most four in the squared norm. Using (TN6) for the remaining lines now gives, uniformly in $`g`$,
```math
 0\le\mathcal M(g)-A(g)
 \ll D^{-2}(16c_0)^d\exp(O_B(T_d))X^{-1/2},\qquad
 \log X=\frac{c\,d}{L\log^{26}(6d)} .                                \tag{SP7}
```
Here $`c>0`$ is sufficiently small in the two-height bound (TN3); decreasing it absorbs the bounded primary contribution. For this upper estimate it suffices that the center density on any remaining component is at most the full single-line density, as in (SF10).

For the matching lower bound keep the local factors in (SF9). On the integral-support unit-index branch at a relatively unramified dyadic place, Haar mass is $`q^{-2e_v}/(1+q^{-1})`$. Its conditional squared value on binary units is at least $`1-O(q^{-1})`$ for large $`q`$, since the total squared norm is the volume of the units and the integral off them is at most $`8/q`$. For $`q<32`$ use the line stabilizer two digits deeper. The number of these places is $`O_B(\sqrt{d\log(6d)})`$ by (LF6). At a ramified place the extra depth over $`2e_v`$ is $`O(\delta)`$. Applying the same positive unit rows and the power-saving Gram comparison gives
```math
 L\mu_1\gg D^{-2}(64\pi)^{-d}\exp(-O_B(T_d)).
```
Indeed the exact unit scale is $`2/(LD^2\zeta_F(2)(64\pi)^d)`$. [Dyadic unit-index lower bound and Gram comparison](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows).

At a relatively unramified dyadic place the norm image on units is full, so (SC4) gives compact norm at most $`q^{-2e_v}/(1-q^{-1})`$. The explicit upper tree multiplier (SC2) is $`1+O(q^{-1})`$; the spherical factors at good places have log size $`O(q^{-2})`$. At ramified places the unit norm index is at most two and the remaining bounded constants are absorbed by $`R_E^{O(1)}`$. Thus $`\|\mathcal R\|\le4^{-d}\exp(O_B(T_d))`$. In (QD2)–(QD7) every relatively unramified compact in the finite-split model is hyperspecial with Spin factor one, and the global orthogonal-to-spin volume ratio is at most one. The remaining compact indices and discriminant factors are $`R_E^{O(1)}`$; the Euler products are bounded by a fixed power of $`\zeta_F(3/2)`$. In (PN7) the finite quaternion discriminant and its mass correction both equal one. Substitution in (SF9)–(SF11) therefore gives
```math
 \mathcal M(g_*)\gg D^{-2}(16c_0)^d\exp(-O_B(T_d)).                   \tag{SP8}
```
The exponentially small additive error in (SF11) can be absorbed. Finally $`T_d=o_B(d/(L\log^{26}(6d)))`$ since $`L\le\log B`$. Equations (SP7)–(SP8) prove (SP2). This reduces the contribution of the other normals uniformly. Controlling the size of the two remaining projections relative to the exact automorphic period in (SF12) finely enough as $`L\to0`$ remains open. [Scalar compact multiplier](split-quaternion-comparison-with-the-binary-compact-gram.md). [Target volume and compact factors](quaternion-marked-density.md). [Source volume and mass normalization](direct-probability-norm-budget.md).

In particular, on at least one of the **two prescribed** tangents the minimizing input satisfies
```math
 16^d\exp(-O_B(T_d))\le \max_{i=0,1}\|P_i e(g_*)\|^2
                       \le 16^d\exp(O_B(T_d)).                        \tag{SP9}
```
For the lower bound divide (SP8) by the total one-line weight in (SP1), using (SP2) and $`D^2 c(\mathfrak q_i)\ll c_0^d\exp(O_B(T_d))`$ from (CR6). The upper bound follows from (SP6), since $`K_i`$ contains the arithmetic stabilizer. Taking suprema over all nonzero geometric inputs in (SP7) also shows that $`\sup_g A(g)`$ approximates $`\sup_g\mathcal M(g)`$ with the relative error in (SP2), because the latter supremum dominates (SP8).
