# A positive auxiliary form and a holomorphic source extension

**Partial research (2026-11-30).** For Salem fields in degree at
least ten, a positive auxiliary trace form gives a holomorphic
cusp source with a controlled inverse norm. Its geometric lift
has a bounded ambient Haar norm, and the harmonic theta
projection of its restriction is exactly the original theta
lift. The entire restricted observable is not identified or
bounded by this construction.

The positive ternary form is similar over the trace field to the
[existing compact arithmetic curve](matrix-cusp-completion.md#a-compact-shimura-curve-retaining-the-salem-length).
This identifies the rational groups and marked torus, without
identifying their integral levels. The construction differs from
the [pointwise auxiliary contraction](positive-auxiliary-theta-contraction.md):
its adjoint is taken between holomorphic Petersson spaces.

## 1. The positive auxiliary form and the ternary group

Let $`\alpha`$ be Salem of degree $`2d`$, $`d\ge5`$, and put
$`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$,
$`s=\alpha+\alpha^{-1}`$ and $`a=2-s`$. Use

```math
 Q_E(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x),
 \qquad L_E=\mathcal O_E.
```

It has signature $`(2d-1,1)`$. Define

```math
 \begin{aligned}
 Q_A^+(u)&=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(u^2),
 &L_A^+&=\mathcal O_F,
 \\ Q_C^+(x,u)&=Q_E(x)+Q_A^+(u),
 &L_C^+&=\mathcal O_E\oplus\mathcal O_F.
 \end{aligned}
```

Since $`F`$ is totally real, the auxiliary form is positive
definite. Its rank is $`d`$, its bilinear form is
$`2\mathop{\mathrm{Tr}}_{F/\mathbb Q}(uv)`$, and its physical
covolume is $`c_A^+=\sqrt{D_F}`$. Its theta weight is
$`k_A=d/2`$. The full trace space has rank $`3d`$,
signature $`(3d-1,1)`$, weight $`k_C=3d/2-1`$, and determinant

```math
                    \Delta_C^+=D_E\,2^dD_F.
 \tag{PH1}
```

At the level of ternary forms over $`F`$, this has the same
orthogonal group as $`N_{E/F}(x)+au^2`$. Indeed
$`N_{E/F}(1-\alpha)=a`$, and the invertible map
$`(x,u)\mapsto((1-\alpha)x,au)`$ satisfies

```math
 Q_{\rm new}((1-\alpha)x,au)
                  =a\bigl(N_{E/F}(x)+au^2\bigr).
 \tag{PH2}
```

It commutes with the norm-one $`E`$ torus. Thus the rational
orthogonal groups and real marked torus agree under this
identification. No equality of the marked integral levels, or
comparison of their indices, is inferred. We use the explicit
new lattice $`L_C^+`$; PH2 need not preserve it.

For nonzero $`u\in\mathcal O_F`$, AM--GM gives
$`Q_A^+(u)\ge d`$. The
[positive auxiliary identity](positive-auxiliary-theta-contraction.md#2-a-positive-identity-throughout-the-upper-half-plane),
with auxiliary coefficient one and negative index zero, gives
for every $`\tau=u+iv\in\mathbb H`$

```math
              v^{d/2}\|\Theta_A^+(\tau)\|^2\ge\sqrt{D_F}.
 \tag{PH3}
```

This norm retains every auxiliary discriminant coset; there is
no division by the finite vector dimension.

## 2. A bounded inverse on holomorphic cusp spaces

All Hermitian products are linear in the first slot. Let

```math
 S_E=S_{d-1}(\rho_E),\qquad
 S_C=S_{3d/2-1}(\rho_C^+)
```

be the holomorphic vector-valued cusp spaces, with ordinary
Petersson measure $`v^k\,du\,dv/v^2`$. Odd $`d`$ uses the
half-integral weight and metaplectic convention. Since
$`\rho_C^+=\rho_E\otimes\rho_A^+`$, multiplication defines

```math
                 T:S_E\longrightarrow S_C,\qquad
                 Tf=f\otimes\Theta_A^+.
 \tag{PH4}
```

The theta factor is holomorphic with polynomial cusp growth,
and the cusp factor decays exponentially, so $`Tf`$ is
cuspidal. The map is bounded because the source space is
finite-dimensional; no upper bound for its norm is needed.
PH3 gives

```math
 \|Tf\|_{\rm Pet}^2\ge\sqrt{D_F}\|f\|_{\rm Pet}^2,
 \qquad T^*T\ge\sqrt{D_F}\,I_{S_E}.
 \tag{PH5}
```

Here $`T^*:S_C\to S_E`$ is the holomorphic Petersson-space
adjoint, defined by
$`\langle Tf,h\rangle_C=\langle f,T^*h\rangle_E`$.
It is not pointwise tensor contraction. Hence $`T^*T`$ is
invertible even if $`T`$ is not onto. For $`f\in S_E`$ put

```math
 \begin{aligned}
 h_f&=T(T^*T)^{-1}f,
 &T^*h_f&=f,
 \\ \|h_f\|_{\rm Pet}^2
   &=\langle(T^*T)^{-1}f,f\rangle_E
   & &\le D_F^{-1/2}\|f\|_{\rm Pet}^2.
 \end{aligned}
 \tag{PH6}
```

The zero space satisfies this trivially. This is the
minimum-norm solution of $`T^*h=f`$, with the explicit inverse
bound PH5. If $`f`$ is $`O(A_E)`$-invariant, then
$`(T^*T)^{-1}f`$ and $`h_f`$ are invariant under
$`O(A_E)`$ and $`O(A_E)\otimes1`$, respectively.
No invariance under the full $`O(A_C^+)`$ is required.

## 3. The restriction belongs to geometric square-integrable space

Let $`Y_E`$ be the connected geometric quotient for the full
integral orthogonal stabilizer of $`L_E`$, intersected with
the chosen real identity component, with probability Haar.
Assume $`f`$ is $`O(A_E)`$-invariant.

On the $`C`$ side use the finite-index subgroup of the full
integral stabilizer fixing $`h_f`$. The embedding
$`\gamma\mapsto\gamma\oplus1`$ sends the full integral
$`E`$ group into it: its finite action lies in
$`O(A_E)\otimes1`$. Every integral norm-one $`E`$ unit
is retained. Thus the restriction descends to $`Y_E`$ and
the chosen level preserves the marked torus period. Its index
is not uniformly bounded here.

Use the [classical antilinear pairing](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain)

```math
 \mathcal B_Ch(Z)
 =\int_{\mathcal F}\langle\Theta_C(\tau,Z),h(\tau)\rangle
                        v^{k_C}\,\frac{du\,dv}{v^2}.
```

At the split negative line, tensor factorization gives

```math
 \Theta_C(\tau,Z_E\perp Z_A^+)
                   =\Theta_E(\tau,Z_E)\otimes\Theta_A^+(\tau).
```

Define

```math
            G_h(Z_E)=\mathcal B_Ch(Z_E\perp Z_A^+).
 \tag{PH7}
```

For every fixed $`h`$ in the $`O(A_E)\otimes1`$-invariant
subspace of $`S_C`$, including $`h_f`$, this belongs to
$`L^2(Y_E)`$. No descent assertion is made for a
noninvariant source. The [saved theta cusp estimate](slow-theta-kernel.md#7-decay-after-removing-the-zero-vector)
gives a fixed-field polynomial bound

```math
 \|\Theta_E(\tau,\cdot)\|_{L^2(Y_E)}
                       \le C_E(1+v^{b_E})
 \qquad(v\ge\sqrt3/2).
```

It holds for the full vector and its finite orthogonal
average. The positive auxiliary theta is bounded on this range
for each fixed lattice, and $`h`$ decays exponentially.
Minkowski therefore gives

```math
 \|G_h\|_{L^2(Y_E)}
 \le\int_{\mathcal F}\|\Theta_E(\tau,\cdot)\|_2
        \|\Theta_A^+(\tau)\|\|h(\tau)\|
                         v^{k_C}\,\frac{du\,dv}{v^2}
 \lt\infty.
 \tag{PH8}
```

This is qualitative fixed-field finiteness. The displayed
integral has not been bounded with admissible degree or
discriminant cost. It justifies the projection and Fubini below.
Local Gaussian domination gives the same classical integral
pointwise and locally uniformly, agreeing with this
$`L^2`$ representative.

## 4. Recovery of the original harmonic theta projection

Put $`\lambda_E=2d-3`$, and let $`\Pi_{\rm harm}`$ be its
full $`L^2(Y_E)`$ eigenprojection. For every eigenfunction
$`\varphi`$ in that space, the
[theta-kernel domain argument](slow-theta-kernel.md#6-the-l2-pairing-justification)
and [holomorphic cusp-lift theorem](slow-theta-cusp-lift.md#2-harmonicity-and-decay-force-holomorphic-cuspidality)
give

```math
 H_\varphi(\tau)=
 \int_{Y_E}\Theta_E(\tau,Z)\overline{\varphi(Z)}\,dm_E(Z)
                         \in S_E.
```

Use the $`O(A_E)`$-averaged theta throughout, so this form
is invariant under $`O(A_E)`$. The positive eigenvalue
makes $`\varphi`$ mean zero as required by that theorem.
For an invariant $`h`$ as in Section 3, PH8 and adjunction give

```math
 \begin{aligned}
 \langle G_h,\varphi\rangle_{Y_E}
 &=\langle TH_\varphi,h\rangle_C
 \\ &=\langle H_\varphi,T^*h\rangle_E
 \\ &=\langle\mathcal B_E(T^*h),\varphi\rangle_{Y_E}.
 \end{aligned}
 \tag{PH9}
```

By the [classical adjoint domain and kernel identity](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain),
$`\mathcal B_Eg`$ is itself a square-integrable
$`\lambda_E`$ eigenfunction for every $`g\in S_E`$.
Consequently

```math
                   \Pi_{\rm harm}G_{h_f}=\mathcal B_Ef.
 \tag{PH10}
```

Both sides are antilinear in $`f`$; zero lifts are allowed.
No positivity or injectivity is asserted, and this is not an
identity for the whole restriction. The remaining spectral
components, including a possible constant component, are not
estimated here. Ambient mean zero does not imply mean zero
after restriction to $`Y_E`$.

## 5. Ambient norm and the remaining restriction problem

The source $`h_f`$ is genuinely automorphically cuspidal.
The genus-one Eisenstein mean of $`\Theta_C`$ pairs to zero
with it: unfolding against its vanishing unipotent constant
term is absolutely justified in the convergent range. Thus

```math
                          b_C(h_f)=0.
 \tag{PH11}
```

The [centered bound](centered-noncuspidal-theta-lift.md#4-explicit-constant-and-component-scope)
therefore applies as an uncentered ambient estimate. This
retains the [all-rank metaplectic normalization](centered-noncuspidal-theta-lift.md#7-the-metaplectic-measure-and-odd-rank-case);
it uses cuspidality, not merely exponential source decay.

By PH1, $`D_F^2\le D_E`$, and the
[saved discriminant bound](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness),

```math
              \Delta_C^+\le(4d)^{3d}M(P)^{6d-2}.
```

The generic finite-place estimate is the same as CK6.
Combining it with PH6 and the real Gaussian integral gives

```math
 \|\mathcal B_Ch_f\|_{L^2(Y_C)}^2
 \le
 \frac{2^{4-2d}\pi C_0(4d)^8M(P)^{16}}{3d/2-2}
             D_E^{-1/2}D_F^{-1}\|f\|_{\rm Pet}^2,
 \qquad C_0=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.
 \tag{PH12}
```

The $`C`$ quotient uses conditional probability Haar at the
marked finite source level. The CK component argument introduces
no additional ambient level-index factor. PH12 is an ambient
norm estimate, not a bound for PH8 or a torus period.

The positive auxiliary choice here works in every Salem
degree $`2d\ge10`$. It is not an all-reciprocal-signature
claim: at a complex place of $`F`$,
$`\mathop{\mathrm{Tr}}_{F/\mathbb Q}(u^2)`$ is indefinite,
and its theta is not the positive holomorphic factor used by PH4.

The [general positive-lattice continuation](positive-source-restricted-mean.md)
instead chooses a rational positive auxiliary in every positive
compact weight. It retains the harmonic projection and gives
a uniform bound for the restricted constant component. The
nonconstant restriction and Cartan period remain open.

The [local holomorphic branching calculation](ternary-holomorphic-branching.md)
computes the Gaussian overlap of each primary curve spectral
block with the holomorphic diagonal source. Its first geometric
Sobolev weight costs at most $`6(d-1)`$ in that local
coefficient. The global automorphic coefficients, finite source
and marked measure still require control; this does not give
a bound for the curve restriction.

## Written-proof review

The coordinating and three-flow researchers read the complete
actual PH1--PH12 proof and passed the mathematical review.
The three-flow review requested explicit restriction to the
invariant source subspace in PH8--PH9; this was made and the
actual amendment was reread and passed.
The saved AC, TP, HL and GN dependencies were reread, and the
all-rank CK proof and its source normalization have separate
completed independent audits. No new external theorem is
imported here. The coordinating and three-flow researchers then
read the complete saved proof, both navigation diffs and all
local dependency anchors; both final reviews passed.
No numerical tests or Lean verification are claimed.
