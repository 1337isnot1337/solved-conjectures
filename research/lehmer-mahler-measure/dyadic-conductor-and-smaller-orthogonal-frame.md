# A smaller finite frame at highly ramified dyadic places

The geometric tube comparison pays for the dimension of the span of an integral orthogonal orbit. The choice of a local extension of the norm-one character affects this span. In the even-degree finite-split quaternion construction, one can choose the extensions to give a frame of degree-root at most 32 whenever the sum of the residue degrees at the relatively unramified dyadic places with odd absolute ramification index is $`o(d)`$. This includes the explicit Salem family in the [global multiplication estimate](global-upper-bound-for-the-genus-multiplication-norm.md). The former general frame bound had degree-root 256. This changes the sufficient scale for the operator on that class of fields.

## 1. The permitted local choice

Use the lattice $`M=O_E\perp O_B`$ of local rank six over $`O_F`$ and the source $`\phi_E\otimes1_{2O_B}`$. At a dyadic place the binary function is the unit cutoff multiplied by the quadratic Hilbert symbol $`(c,\cdot)_E`$, taken separately in the two factors in the split case. Here $`c`$ is anti-invariant under the quadratic involution. Multiplication of $`c`$ by a local $`F^\times`$ scalar preserves the character on the norm-one torus. The construction explicitly allows independent choices of these scalars and uses the coarser common modulus $`4O_E\mathfrak R_{E/F}`$. Its unit index, finite absolute square and primitive period persist for these choices. Values away from the torus may change. [Actual source and finite character CT3–CT10](odd-twisted-km-period.md).

Let $`q`$ be the residue size of $`F_v`$, $`\pi`$ its uniformizer, $`e=v_F(2)`$, $`\delta=v_F(\mathfrak d_{E/F})`$. We find an exponent $`n\ge e`$ such that the function on $`M`$ is periodic modulo $`\pi^n M`$. If $`K`$ is a local field and $`c`$ is a unit with $`v_K(c-1)\ge2k`$ and $`v_K(2)\ge k`$, the element $`(1+\sqrt c)/\pi_K^k`$ is integral. Its trace and norm are $`2/\pi_K^k`$ and $`(1-c)/\pi_K^{2k}`$. The discriminant of its quadratic order has valuation $`2v_K(2)-2k`$. The field discriminant divides it and bounds the conductor of $`(c,\cdot)_K`$ by the quadratic conductor-discriminant formula. A square $`c`$ gives the trivial character. This calculation applies componentwise in an étale product. [Conductor-discriminant convention used in CT](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector).

* If $`E_v/F_v`$ is unramified or split, choose an integral $`w`$ of trace one. Such an element exists by surjectivity of the residue trace and lifting its trace to a unit, followed by scalar division. Put $`c=1-2w`$. It is an anti-invariant unit and $`v_E(1-c)\ge e`$. The calculation with $`k=\lfloor e/2\rfloor`$ gives $`n=e+(e\bmod2)`$.
* If $`E_v/F_v`$ is ramified, choose a uniformizer $`w`$ with Eisenstein polynomial $`X^2-bX+a`$. Its powers form an integral basis, since the extension is totally ramified of degree two. Thus $`\delta=v_F(b^2-4a)=\min(2v_F(b),2e+1)`$, the two candidate valuations having different parity. When $`\delta=2s\le2e`$, take $`c=(b-2w)/b`$. This anti-invariant unit has $`v_E(c-1)=2e+1-2s`$. Use $`k=e-s`$ and $`v_E(2)=2e`$. The conductor exponent in $`E`$ is at most $`2e+2s`$, so $`n=e+s`$ suffices over $`F`$.
* In the remaining ramified case $`\delta=2e+1`$, the original choice with $`v_E(c)=1`$ has conductor exponent at most $`4e+1`$. Take $`n=2e+1`$ over $`F`$.

All the exponents preserve the unit cutoff, and $`n\ge e`$ preserves the auxiliary $`2O_B`$ cutoff. In each ramified case $`n\le e+\delta`$.

## 2. Orbit dimension on primitive residues

Write $`R_n=O_F/\pi^n`$. The integral isometries stabilize $`M`$ and commute with scalar multiplication. Every translate is supported on primitive vectors of $`R_n^6`$ since its preimage has unit binary coordinate. On multiplication by $`t\in O_F^\times`$ every translate transforms by the same scalar $`(c,t)_E`$. This character descends to $`R_n^\times`$ by the conductor bound. The scalar action on primitive vectors is free, since a primitive vector has a unit coordinate. The space of functions with this scalar transformation law has one dimension per orbit. Consequently the local span has dimension at most
```math
 \frac{q^{6n}-q^{6n-6}}{q^n-q^{n-1}}
 =q^{5n}\frac{1-q^{-6}}{1-q^{-1}}.                                  \tag{DF1}
```
This uses the actual linear span in the six-dimensional lattice of residues. Counting isometries or the separate lines they produce can give a larger exponent.

Let $`S=\sum f_v`$ over dyadic places that are unramified or split in $`E/F`$ and have odd $`e_v`$, with $`q_v=2^{f_v}`$. Put $`R=N_F\mathfrak d_{E/F}`$ and $`b_2=\#\{v\mid2\}`$. Each odd place unramified in $`E/F`$ has rank one. At an odd ramified place the principal congruence subgroup modulo the maximal ideal fixes the source, giving local rank at most $`q^{36}`$. Multiplying DF1 using $`\sum_{v\mid2}e_v f_v=d`$ gives the explicit bound
```math
 r_{\rm frame}\le 32^d\,2^{5S}\,2^{b_2} R^{41}.                     \tag{DF2}
```
Here $`R^5`$ covers ramified dyadic exponent losses and $`R^{36}`$ bounds the odd ramified contributions. Passing from the finite orbit span to the actual cyclic geometric frame can only reduce dimension. On bounded-Mahler families $`b_2=o_B(d)`$ and $`R=\exp(o_B(d))`$. The previous general estimate $`256^d\exp(o_B(d))`$ also holds for this choice, so one may take their minimum. [Orthogonal orbit and quotient QO11–QO12](quaternion-auxiliary-orbit-rank.md). [Arithmetic estimates](relative-lvalue-damping.md).

## 3. Realization and cost

For $`d=2^k\ge2`$ the explicit trace polynomial $`Q_d`$ of GU has reciprocal polynomial
```math
 P_d(x)=x^d Q_d(x+x^{-1})
       =x^{2d}+1-2(x+x^3+\cdots+x^{2d-1}).
```
The displayed identity follows from the two Chebyshev identities. Both $`Q_d(t)`$ and $`P_d(x+1)`$ are Eisenstein at two. For the latter use $`P_d(x+1)\equiv x^{2d}\bmod2`$ and $`P_d(1)=2-2d`$. Thus the trace field and Salem field each have one totally ramified place over two, and $`E/F`$ is ramified there. Its trace generator $`t=\lambda+\lambda^{-1}`$ is an $`F`$-uniformizer. Taking $`c=1-2\lambda/t`$ gives $`v_E(c-1)=2d-2`$, hence $`n=d+1`$. Formula DF1 at $`q=2`$ bounds the dyadic dimension by $`2^{5d+6}`$. At the remaining places $`R\le4(d^2-1)`$, giving
```math
 r_{\rm frame}\le 2^{5d+6}[4(d^2-1)]^{36}.                          \tag{DF3}
```
The choice of $`c`$ is a permitted local extension. The new vector and its operator are defined using that extension throughout.

In the [existing tube cost RQ9](quaternion-ramification-source-choice.md#6-the-new-covariance-and-its-sufficient-target) and [rank factor PN7–PN10](direct-probability-norm-budget.md), the finite frame occurs linearly. The volume, proper genus mass, primitive period and finite squared norm retain their original formulas. The local character on the norm-one units is unchanged, the same coarse line level still works, and the actual binary norm bounds use the same unit support and torus character. In particular no equality between the old and new multiplication norms is required. Write $`\Lambda`$ for the normalized covariance $`hL\lambda_{\max}`$ of the chosen source in that cost, and $`\rho_{\mathfrak m}\le1`$ for its finite squared-norm factor. For $`S=o(d)`$, the substitution of DF2 in the same calculation yields
```math
 L\,\mathrm{Cost}\le
 \frac{8\pi^2\rho_{\mathfrak m}}{\Lambda}
 \left(\frac{3}{16\pi^3}\right)^d\exp(o_B(d)).                      \tag{DF4}
```
Indeed the earlier base $`3/(2\pi^3)`$ used $`256^d`$, and $`32/256=1/8`$. Since $`3/(16\pi^3)<1/128`$, a lower estimate $`\Lambda\ge128^{-d}\exp(-o(d))`$ would now suffice along a hypothetical near-one family satisfying $`S=o(d)`$. The subsequent optimization over all joint coefficients gives $`\Lambda\le6000^{-d}`$ in this class, excluding this target. A growing collar further reduces the comparison coefficient to $`3/(16\pi^3\sqrt5)`$, which still exceeds the available exponential base. [Whole-packet upper bound](discriminant-decay-of-the-full-multiplication-packet.md). [Integral collar](integral-norm-plane-projections-and-explicit-collars.md). A further compact-type saving on the retuned source reduces the fixed-radius cost base by an exponential factor of base $`2^{3/2}`$. [Ramified scalar estimate KR19](ramified-dyadic-compact-rallis-bound.md#63-the-global-retuned-bound). The exhibited Salem generators tend to $`1+\sqrt2`$.

On the [unramified Coxeter family](orthogonal-dyadic-planes-in-a-coxeter-salem-family.md), $`S=d`$ and the actual realized frame of every nonzero cyclic input has degree-root 256. Three independent readers checked the full DF1–DF4 proof at SHA-256 3a68a2c1e656595bc1113ab79f9f0202a78282c21c8cc405939870ff9ed48f38. Those checks covered all local conductor cases, the primitive-vector count, the literal change of source and the cost normalization.
