# Preserving the Salem period inside a spectral subspace

**Reviewed research, 2026-12-01.** The normalized diagonal auxiliary construction needs only a bound on a period-preserving part of the source. This note gives an exact compressed inverse criterion. It also constructs a smaller cyclic source in which the adjoint equation is always solvable. Neither inverse bound is yet uniform in the field degree.

Use the [normalized diagonal auxiliary construction](diagonal-auxiliary-plane-optimization.md#8-a-canonical-fractional-ideal-at-three): $`F`$ is totally real of degree $`d\ge2`$, $`E/F`$ is Salem quadratic, $`I_3=\prod_{v\mid3}\mathfrak p_v^{-\lfloor v(3)/2\rfloor}`$, and $`R_3=3^dN(I_3)^2`$. The binary and quaternary physical Hilbert Petersson cusp spaces are $`S_1,S_2`$. Put
```math
 T f=f\otimes\Theta_1\otimes\Theta_{3,I_3},\qquad
 G=T^*T\ge cI,\qquad c=D_F\sqrt{R_3},\qquad
 q=Q_\Phi.
 \tag{ST1}
```
All products are linear in the first slot. Keep the common finite pointwise fixer of the full coefficient type, rather than choosing a new fixer after each source projection.

## 1. The physical positive operator

Pull back the actual global block quadratic form of [QA15](quaternary-km-norm-and-volume.md#6-finite-scale-and-physical-source-conversion) to the finite-dimensional physical source space. Denote the resulting positive self-adjoint operator by $`\mathscr R`$. The conjugate-source realization does not alter the real quadratic form or its positivity. With NT's indicator scale
```math
 a_I=\frac{1}{ 2^dD_F\sqrt{R_3}\sqrt{D_E}M_{\mathfrak m}},
 \qquad
 \|\Omega_I(h)\|_{\rm prob}^2
       =2\pi^{d-1}a_I\langle\mathscr Rh,h\rangle,
 \qquad \|\mathscr R\|\le R_{\max,I}.
 \tag{ST2}
```
Indeed the adelic source norm is half the physical norm, the classical lift is twice the adelic lift, and the archimedean product in QA11 is $`\pi^{d-1}`$. These give the factor two in ST2. This is the positive operator on the actual source, including its automorphic multiplicities; separate local positivity is unnecessary.

Every solution of $`T^*h=q`$ has the saved principal core period two, by [QA5--QA7](quaternary-km-norm-and-volume.md#2-literal-closed-one-form-pullback-and-period-two). This equation preserves the other binary period pairings as well.

## 2. An arbitrary orthogonal source projection

Let $`P`$ be any orthogonal projection on $`S_2`$. Set
```math
 B_P=T^*PT.
```
Then
```math
 \mathop{\mathrm{ran}}B_P=\mathop{\mathrm{ran}}(T^*P),\qquad
 \ker B_P=\ker(PT).
 \tag{ST3}
```
For the kernel identity, $`\langle B_Pf,f\rangle=\|PTf\|^2`$. The range identity follows by taking orthogonal complements in these finite-dimensional spaces. Consequently $`T^*h=q`$ has a solution in $`\mathop{\mathrm{ran}}P`$ exactly when $`q\in\mathop{\mathrm{ran}}B_P`$.

In that case, with the Moore--Penrose inverse on the positive range,
```math
 h_P=PTB_P^\dagger q,\qquad T^*h_P=q,\qquad
 \|h_P\|^2=\langle B_P^\dagger q,q\rangle.
 \tag{ST4}
```
The first equality gives $`T^*h_P=B_PB_P^\dagger q=q`$. For the norm, insert $`T^*PT=B_P`$. Any other solution in $`\mathop{\mathrm{ran}}P`$ differs by a vector in $`\ker T^*\cap\mathop{\mathrm{ran}}P`$, orthogonal to $`PTB_P^\dagger q`$. Thus ST4 is the minimum physical source norm in this smaller affine fiber. It does not assume $`\ker\mathscr R\subseteq\ker T^*`$.

## 3. Removing expensive spectral directions

For $`\lambda\ge0`$ let $`P_\lambda=1_{[0,\lambda]}(\mathscr R)`$. Define
```math
 A=TG^{-1/2},\qquad A^*A=I,\qquad
 C_\lambda=A^*P_\lambda A.
 \tag{ST5}
```
If $`C_\lambda\ge\eta I`$ for some $`\eta>0`$, then
$`B_{P_\lambda}=G^{1/2}C_\lambda G^{1/2}\ge\eta G\ge\eta cI`$.
ST4 therefore gives
```math
 T^*h_\lambda=q,\qquad
 \langle\mathscr Rh_\lambda,h_\lambda\rangle
 \le\lambda\|h_\lambda\|^2
 \le \frac{\lambda}{\eta c}\|q\|^2.
 \tag{ST6}
```
The condition is equivalently
$`\|1_{(\lambda,\infty)}(\mathscr R)A\|^2\le1-\eta`$.
It concerns overlap with the auxiliary theta image, rather than the number of bad eigenvalues alone.

Use [HB6](hilbert-km-curve-adjunction.md#9-the-explicit-coefficient-bound-and-remaining-curve-estimate), $`\|q\|^2\le\|\Phi\|^2D_F^{-1/2}C_H^d`$, and ST2. The actual probability norm satisfies
```math
 \|\Omega_I(h_\lambda)\|_{\rm prob}^2
 \le\left(\frac{\pi}{2}\right)^{d-1}
 \frac{\rho_{\mathfrak m}C_H^d}{ R_3D_F^{5/2}\sqrt{D_E}}
 \frac{\lambda}{\eta}.
 \tag{ST7}
```
Thus NT10--NT12 apply with $`R_{\max,I}`$ replaced by $`\lambda/\eta`$. In particular, for a bounded Mahler ceiling, a uniform estimate
```math
 C_\lambda\ge\eta I,\qquad
 J_I\frac{\lambda}{\eta}\le8^d\exp(o_B(d))
 \tag{ST8}
```
would imply the Salem gap. This permits arbitrarily large eigenvalues outside the retained source. The overlap estimate in ST8 is unproved.

A weaker, vector-specific condition suffices: $`q\in\mathop{\mathrm{ran}}B_{P_\lambda}`$ together with
$`c\langle B_{P_\lambda}^\dagger q,q\rangle\le K\|q\|^2`$ replaces $`1/\eta`$ by $`K`$. This keeps possible kernels explicitly.

## 4. A cyclic source with an exact adjoint preimage

Let $`e_0^{(1)},e_0^{(3)}`$ be the zero auxiliary discriminant-coset vectors in the orthonormal coefficient conventions of NT. Put
```math
 \Psi=\Phi\otimes e_0^{(1)}\otimes e_0^{(3)}.
```
Let $`q_\Psi\in S_2`$ be the Riesz vector of the $`\Psi`$ Fourier coefficient at Hilbert index one. This functional is bounded: HB's same band and orbit argument works in weight two, with positive height integral $`j_2=\int_{1/(8\pi)}^{1/(2\pi)}e^{-4\pi v}\,dv`$ in place of $`j_1`$.

For every $`f\in S_1`$,
```math
                         a_{Tf}(\Psi,1)=a_f(\Phi,1).
 \tag{ST9}
```
To prove this, the zero auxiliary components sum over $`u\in O_F`$ and $`v\in I_3`$. A contribution to the coefficient has
```math
                 \xi+u^2+3v^2=1,\qquad \xi\gg0.
```
If $`u\ne0`$, then $`u^2`$ is a totally positive algebraic integer and $`\mathop{\mathrm{Tr}}(u^2)\ge d`$ by AM--GM and its nonzero integral norm. If $`v\ne0`$, the same holds for $`3v^2`$: the ideal identity $`3I_3^2\subseteq O_F`$ proves integrality. Since $`\mathop{\mathrm{Tr}}\xi>0`$, either case contradicts the trace $`d`$ of the right side. Thus $`u=v=0`$ and $`\xi=1`$. The auxiliary zero terms each have coefficient one. Fourier coefficients at this fixed totally positive index can also be obtained by absolute convergence at positive heights, so the argument does not require a formal rearrangement of divergent series.

Riesz duality in ST9 gives
```math
                            T^*q_\Psi=q.
 \tag{ST10}
```
Let $`C`$ be the finite coefficient module generated from $`\Psi`$ by the diagonal modular compact $`SL_2(\widehat O_F)`$. It is a submodule of the full NT type. Its orthogonal projector commutes with that type and preserves the holomorphic cusp space. Denote the induced source projection by $`P_C`$, acting through the evaluation-dual projector in the QA/WR source convention. The selected coefficient functional annihilates its orthogonal complement, since $`\Psi\in C`$. Hence
```math
 q_\Psi=P_Cq_\Psi,\qquad
 q\in\mathop{\mathrm{ran}}(T^*P_CT).
 \tag{ST11}
```
In particular ST4 with $`P=P_C`$ always constructs an exact period-preserving source, even if the compressed Gram is singular. Its inverse norm is the remaining quantitative question.

## 5. The smaller actual geometric level

Let $`K_\Psi`$ be the orthogonal stabilizer of the single literal Schwartz function corresponding to $`\Psi`$, intersected with the stabilizer of $`O_E\perp O_F\perp I_3`$. The orthogonal and modular Weil actions commute, so $`K_\Psi`$ fixes every vector in $`C`$. Every source in $`P_CS_2`$ therefore lifts to a scalar closed one-form at this level. The original full-type fixer $`K_I`$ is contained in $`K_\Psi`$.

The unit $`\beta`$ is still retained, and ST10--ST11 give core period two. The same lattice argument gives primitive translation length $`L_*`$ and rotational multiplicity at most four. A scalar axis reversal is excluded by this nonzero period. The full probability norm in ST2 is unchanged when a form is viewed at this coarser level.

With densities defined by physical principal volume divided by its full probability mass, finite quotient disintegration gives
```math
 \mathcal V_I=[K_\Psi:K_I]\mathcal V_\Psi.
 \tag{ST12}
```
Indeed, if the principal component has geometric covering degree $`j`$, its volume multiplies by $`j`$ and its probability mass by $`j/[K_\Psi:K_I]`$. No equality of genus component volumes is needed.

The compression relevant to this coarser-level route is
$`\mathscr R_C=P_C\mathscr RP_C|_{P_CS_2}`$, with actual source overlap measured using $`P_CT`$. ST11 proves only solvability of the chosen adjoint equation. It does not supply a lower singular value, a bound for $`\|\mathscr R_C\|`$, or a discriminant-free index for $`K_\Psi`$. A dimension count for the finite type is not a bound on these quantities.

The [quaternary orbit-frame continuation](quaternary-cyclic-orbit-collar.md) replaces the extra scalar-fixing index by the single-Schwartz orthogonal orbit rank while preserving the original probability energy. Its [cyclic Riesz energy identity](cyclic-riesz-energy-frame.md) retains the adapted Fourier-functional cost. The [elliptic-band estimate](elliptic-hilbert-band.md) improves the sufficient exponential budget to $`16^d`$; the actual rank, base density and constrained energy product still needs a bound.

## 6. The coarser fixer has no absolute-different level

Put $`L=O_E\perp O_F\perp I_3`$ and $`K_0=\mathop{\mathrm{Stab}}(\widehat L)`$. Let
```math
 \mathfrak a=4\mathop{\mathrm{rad}}(\mathfrak d_{E/F})\subset O_F.
```
[CT5--CT7](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector) give $`\mathfrak m=4O_E\mathfrak R_{E/F}`$ and show that the literal binary function $`\phi_f`$ is supported on $`\widehat O_E`$ and constant modulo $`\mathfrak m`$. At a ramified quadratic prime, the extension of $`\mathfrak p_v`$ is $`\mathfrak P_w^2`$, so
$`\mathfrak aO_E\subseteq\mathfrak m`$.

The congruence kernel $`K_0(\mathfrak a)`$ acting trivially on $`L/\mathfrak aL`$ fixes $`\Psi`$. For a point of $`L`$ it changes the $`E`$ coordinate by an element of $`\mathfrak aO_E\subseteq\mathfrak m`$, and the auxiliary indicator remains one because the whole lattice is preserved. A point outside $`L`$ remains outside $`L`$, where the function is zero. Therefore
```math
 \begin{aligned}
 K_0(\mathfrak a)&\subseteq K_\Psi\subseteq K_0,
 \\ [K_0:K_\Psi]&\le |\mathop{\mathrm{End}}_{O_F}(L/\mathfrak aL)|
       =(N_F\mathfrak a)^{16}
       \le 4^{16d}R_E^{16},\qquad R_E=D_E/D_F^2.
 \end{aligned}
 \tag{ST13}
```
The count is local: $`L`$ is locally free of rank four, so no global free basis or principal ideal is needed. The reduction image is a subset of this endomorphism set.

More precisely, at every finite place outside $`2\mathfrak d_{E/F}`$, the literal function is exactly $`1_{L_v}`$. Its stabilizer inside $`K_{0,v}`$ is the entire $`K_{0,v}`$, regardless of the absolute different exponent. This includes places above three with normalized auxiliary ideal. Thus the cyclic construction removes the common absolute different from the additional geometric fixing condition.

At a bounded Mahler ceiling the relative-discriminant factor in ST13 is $`\exp(o_B(d))`$. The remaining crude factor $`4^{16d}`$ is much larger than $`8^d`$. Moreover ST13 is a comparison to the lattice stabilizer, not to the maximal quaternion order: that arithmetic density comparison and the compressed source energy remain separate. No new uniform bound is inferred.

The [literal orbit-rank continuation](dyadic-orbit-rank.md) proves
$`r_\Psi\le16^d\exp(o_B(d))`$ without replacing the function. This
bounds the rank used by the quaternary orbit frame, rather than the
vector-fixer index in ST13. The base-density and source-energy product
still requires a bound.

## 7. What the spectral-density literature would need to supply

Assing--Blomer--Nelson, *Local analysis of the Kuznetsov formula and the density conjecture*, [arXiv:2404.05561v1](https://arxiv.org/html/2404.05561v1), Theorem 1.1, counts non-tempered spherical forms on principal congruence quotients over $`\mathbb Q`$. That count is not ST8's overlap. Their Theorem 1.6 is more directly relevant to ST11: it establishes nonvanishing of Whittaker evaluation on suitable local principal-congruence fixed spaces, with a small-residue-characteristic adjustment. A quantitative comparison with the present trace character and cyclic coefficient Gram would still need proof.

The exact task is now to estimate the chosen vector's compressed inverse and spectral energy, or to prove the stronger ST8 overlap condition. Both statements retain the field degree, the absolute different and the actual geometric level. No uniform gap is proved here.

## Written-proof review

The coordinating researcher wrote and read ST1--ST13. The tensor and five-flow researchers independently read the complete actual draft and passed its mathematical review, reopening the QA physical normalization and adjunction, NT lattice, HA coefficient bound and CT finite-function definitions. Both checked the spectral projection and pseudoinverse arguments, auxiliary-zero isolation, evaluation-dual cyclic source, coarser marked density and literal congruence fixer. The cited ABN statements were read in the primary text. No uniform inverse bound or formal verification is claimed.
