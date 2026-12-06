# The full quaternion-class covariance on the unchanged cyclic source

**Reviewed source and covariance identities, 2026-12-01.** This varies
the period functional while keeping the theta kernel, Schwartz seed,
finite coefficient module, marked quotient and Rallis operator.
It extends the
[joint binary--quaternion mean](joint-binary-quaternion-packet.md)
to every unit vector in the actual proper genus class space.
The largest-singular-value target remains unproved. All geometric
applications here remain Salem-only.

## 1. The weighted class space and literal products

Retain the definite auxiliary $`H=\mathrm{SO}(B,\mathrm{Nrd})`$,
$`P=2O_B`$ and proper class set
$`I=H(F)\backslash H(\mathbb A_f)/K_H`$ from
[QP](quaternion-auxiliary-rallis-interface.md#10-the-full-definite-genus-and-the-marked-probability-density).
Write $`w_i=|H(F)\cap h_iK_Hh_i^{-1}|`$,
$`m=\sum_i1/w_i`$ and

```math
\pi_i=(mw_i)^{-1},\qquad
\mathscr C=\mathbb C^I,\qquad
\langle\xi,\eta\rangle_\pi=\sum_i\pi_i\xi_i\overline{\eta_i}.
\tag{QV1}
```

Thus $`\sum_i\pi_i=1`$ and the constant vector $`1`$ has norm
one. This is the proper special-orthogonal genus mass and
automorphism weight, not the uniform measure on ordinary quaternion
ideal classes.

Fix the actual binary character $`\tau`$ of
[JP](joint-binary-quaternion-packet.md#4-the-actual-character-source-and-its-leading-coefficient);
in particular its direct-character choice $`\nu=1`$ may be used.
Let $`F_\tau`$ be the original normalized Hilbert theta lift,
with unit coefficient $`2/(hL)`$, where $`h=h_E`$ and
$`L=\log\beta`$. Let $`\Theta_i`$ be QP's auxiliary theta
vector for $`P_i=B\cap h_i\widehat P`$, transported to the same
abstract finite Weil module. Its scalar zero component is
$`\Theta_{i,0}`$. On the original probability special-linear
quotient define

```math
Z_i=F_\tau(\Phi)\Theta_{i,0},\qquad
T:\mathscr C\longrightarrow L^2_{\rm cusp}([\mathrm{SL}_2]),
\qquad
T\xi=\sum_i\pi_i\xi_iZ_i.
\tag{QV2}
```

Each product is a holomorphic weight-three cusp form: the auxiliary
factor has moderate growth and the binary cusp factor decays in
every cusp. The scalar realizations use the same actual finite type
and probability measure, not separate quotients attached to individual
lattices.

Representative independence is QP's literal construction.
Right $`K_H`$ fixes $`1_P`$; a rational $`H`$ element changes
the rational summation variable and preserves the real Gaussian.
The finite $`h_i`$ action commutes with the modular Weil action.
Consequently all coefficient modules and their cyclic projection are
the original ones. No direct sum of $`|I|`$ new source types is
formed in QV2.

## 2. Weighted periods keep the same geometric mass gain

Use the joint records $`(a,i)`$ and periods $`P_{a,i}(u)`$ of
[JP](joint-binary-quaternion-packet.md#3-the-same-compact-frame-and-a-character-weighted-period),
where $`a`$ runs over the $`h`$ positive binary classes with
the actual $`\tau_f`$ line covariance. For a unit vector
$`\xi\in\mathscr C`$ put

```math
P_{\tau,\xi}(u)
=\frac1h\sum_a\tau_f(a)^{-1}\sum_i\pi_i\xi_iP_{a,i}(u).
\tag{QV3}
```

This is representative independent and antilinear in the unchanged
source $`u`$. It does not require $`\xi`$ to be invariant under
the class reversal involution. The class records, rotational
weights and degree-at-most-two cover in JP/QP are unchanged.
Their [tube inequality](quaternion-auxiliary-rallis-interface.md#12-the-same-compact-frame-and-the-mass-weighted-tube-bound)
is

```math
\frac{A_5(R)}{r(u)L}
\sum_{a,i}\frac{|P_{a,i}(u)|^2}{w_i}
\le 2\mathcal V_GN(u).
```

Weighted Cauchy, using $`\|\xi\|_\pi=1`$ and
$`|\tau_f(a)|=1`$, gives

```math
|P_{\tau,\xi}(u)|^2
\le\frac1{hm}\sum_{a,i}\frac{|P_{a,i}(u)|^2}{w_i}.
\tag{QV4}
```

Indeed the squared coefficient norm against weights $`1/w_i`$
is exactly $`(hm)^{-1}`$. Thus if this period is two,

```math
L\ge\frac{2hmA_5(R)}{r(u)\mathcal V_GN(u)}.
\tag{QV5}
```

There is no sup norm of $`\xi`$, class-number factor or enlarged
orbit rank. The same single seed gives
$`r(u)\le256^d\exp(o(d))`$; the same actual marked density is
used. The restriction $`r(u)>0`$ is automatic for period-two
sources.

## 3. The source vector and scalar norm are exact

Let $`C`$ be the original cyclic modular coefficient type,
$`V`$ its cusp source space, $`P_C`$ its orthogonal projection,
and $`q_\Psi`$ the original weight-three coefficient Riesz vector.
For each $`i`$ the actual product period vector is
$`Y_i=P_C(F_\tau\otimes\Theta_i)`$. Set

```math
Y_{\tau,\xi}=\sum_i\pi_i\xi_iY_i,\qquad
P_{\tau,\xi}(u)=L\langle Y_{\tau,\xi},u\rangle_{\rm phys}.
\tag{QV6}
```

The finite compact $`K_H`$ fixes $`C`$ pointwise, since it
fixes the seed and commutes with the modular action. Its compact
averaging is therefore redundant after $`P_C`$, exactly as in
[QP](quaternion-auxiliary-rallis-interface.md#13-the-actual-genus-period-source-and-its-inverse-energy).
This explains why the unaveraged scalar $`\Theta_{i,0}`$ in QV2
is the scalar representative of QV6; no new scalarization map or
inverse evaluation-Gram estimate is substituted.

Let $`J`$ be the saved unitary conjugation and $`E`$ the saved
scalar evaluation. Then $`z_{\tau,\xi}=EJY_{\tau,\xi}`$ is
represented by the unitary conjugate of $`T\xi/\sigma`$.
With the [full finite-compact source volume](direct-probability-norm-budget.md#2-the-actual-scalar-physical-norm),

```math
S_\xi:=\|T\xi\|_{\rm prob}^2,\qquad
\|z_{\tau,\xi}\|_{\rm phys}^2
=\frac{2V_{\rm src}}{\sigma^2}S_\xi,\qquad
V_{\rm src}=D_F^{3/2}\zeta_F(2)/\pi^d.
\tag{QV7}
```

The map $`\xi\mapsto Y_{\tau,\xi}`$ is linear;
$`\xi\mapsto z_{\tau,\xi}`$ is antilinear because $`J`$ is.
Formula QV7 respects this distinction.

Every auxiliary zero component has constant term one. Its nonzero
indices have trace at least $`4d`$, so JP's original unit-coefficient
argument gives

```math
\langle Y_{\tau,\xi},q_\Psi\rangle
=\frac2{hL}\sum_i\pi_i\xi_i.
\tag{QV8}
```

The mean $`\xi=1`$ is nonzero. A mean-zero $`\xi`$ can have a
nonzero period vector, although $`q_\Psi`$ detects none of it.
One must not declare $`hq_\Psi`$ a feasible period-two source for
such a direction. If $`\mu=\sum_i\pi_i\xi_i\ne0`$, the feasible
multiple is $`(h/\overline\mu)q_\Psi`$. If $`S_\xi>0`$ in
any direction, QV7 supplies a nonzero period vector directly.

Every element of $`\ker R_C`$ has zero smooth theta form on all
components, hence zero QV3. Thus $`Y_{\tau,\xi}\perp\ker R_C`$.
For $`S_\xi>0`$ the unchanged
[inverse-energy identity](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity)
and scalar bound $`\|\mathcal A_6\|\le\exp(o(d))`$ give

```math
\begin{aligned}
D_{\tau,\xi}
&=\langle\mathcal A_6^\dagger z_{\tau,\xi},z_{\tau,\xi}\rangle>0,

\\ \min_{P_{\tau,\xi}(u)=2}N(u)
&=\frac{4\kappa_6}{L^2D_{\tau,\xi}}
\le\frac{2\kappa_6\sigma^2\exp(o(d))}
{L^2V_{\rm src}S_\xi}.
\end{aligned}
\tag{QV9}
```

Nothing in this minimization changes the source-space fixer or the
geometric rank bound.

## 4. The exact positive covariance and the possible rank loss

The finite-dimensional operator $`K=T^*T`$ on $`\mathscr C`$
is positive. With first-slot-linear inner products,

```math
(K\xi)_i=\sum_j\pi_j\langle Z_j,Z_i\rangle_{\rm prob}\xi_j.
\tag{QV10}
```

Indeed the $`i`$th component of $`T^*f`$ is
$`\langle f,Z_i\rangle`$. Consequently

```math
\lambda_{\max}(K)=\max_{\|\xi\|_\pi=1}S_\xi,\qquad
\mathop{\mathrm{tr}}K=\sum_i\pi_i\|Z_i\|_{\rm prob}^2.
```

These are actual scalar norms, not coefficient-space dimensions.
Let $`Z_{\rm gen}=T1`$. Orthogonal projection away from the
constant class vector gives the exact variance identity

```math
\mathop{\mathrm{tr}}\bigl((TP_{1^\perp})^*TP_{1^\perp}\bigr)
=\sum_i\pi_i\|Z_i-Z_{\rm gen}\|_{\rm prob}^2
=\mathop{\mathrm{tr}}K-\|Z_{\rm gen}\|_{\rm prob}^2.
\tag{QV11}
```

Thus $`\lambda_{\max}`$ is at least the genus-mean norm and at
least $`\mathop{\mathrm{tr}}K/\mathop{\mathrm{rank}}T`$.
The latter denominator must be retained. Similarly the centered
variance divided by $`\mathop{\mathrm{rank}}(TP_{1^\perp})`$
is a lower bound when that rank is positive.
No bound on either rank by the geometric Schwartz-orbit rank has been
proved: the operators have different domains and targets.
An average of individual class norms is therefore not automatically
a lower bound for $`\lambda_{\max}`$ without its effective-rank cost.

## 5. The centered auxiliary image is cuspidal

The mean-zero auxiliary combination itself is cuspidal at every
Hilbert cusp. To prove this, the quadratic space
$`(B,\mathrm{Nrd})`$ is definite at all real places, so its only
rational isotropic vector is zero. Integrating any theta series
against the unipotent constant coefficient therefore retains only
that vector.

At any modular translate $`g`$, the coefficient for the $`i`$th
class is $`(\omega(g)\sigma(h_i)\phi_P)(0)`$, including the real
Gaussian and its weight factor. The orthogonal and modular actions
commute, and an orthogonal transformation fixes zero:

```math
(\omega(g)\sigma(h_i)\phi_P)(0)
=(\sigma(h_i)\omega(g)\phi_P)(0)
=(\omega(g)\phi_P)(0).
```

It is independent of $`i`$. This applies at every cusp and finite
component in the common abstract coefficient type.
Hence $`\sum_i\pi_i\xi_i=0`$ kills all constant terms, not only
the one at the principal infinity cusp. The result is a holomorphic
cuspidal auxiliary theta section of weight two.

Thus the centered covariance measures multiplication of actual
cuspidal auxiliary theta images by the fixed binary theta form.
This argument supplies neither a norm for the auxiliary theta map
nor a lower angle for the multiplication.
One may bound $`\mathop{\mathrm{rank}}T`$ by the dimension of the
actual auxiliary theta image, since $`T`$ factors through that
image. No equality or componentwise injectivity is required or claimed.

## 6. The remaining optimized norm target

Choose an eigenvector $`\xi_{\max}`$ with unit $`\pi`$ norm and
positive eigenvalue $`\lambda_{\max}(K)`$. It exists because QV8
makes the mean image nonzero. Apply QV9, then QV5 and the
[proved multiplication of geometric and source constants](direct-probability-norm-budget.md#3-multiplication-of-the-proved-constants).
With $`\mathrm{Cost}=r(u)\mathcal V_GN(u)/(hm)`$, the result is

```math
L\,\mathrm{Cost}
\le\frac{8\pi^2\rho_{\mathfrak m}R_B}
{hL\,\lambda_{\max}(K)}
\left(\frac3{2\pi^3}\right)^d\exp(o(d)).
\tag{QV12}
```

Since $`R_B\le3^d`$, a lower bound
$`hL\lambda_{\max}(K)\ge c^d\exp(-o(d))`$ for any fixed
$`c>9/(2\pi^3)`$, for example $`c=1/4`$, would suffice for the
same near-one Salem contradiction. It is weaker than requiring that
lower bound in the single constant class direction. It remains
unproved.

There is no full-genus class-number penalty in the geometric Cauchy
step. Any penalty in extracting an eigenvalue from trace, estimating
the auxiliary theta image or comparing its norm with the fixed
binary multiplier remains explicit. No lower-bound theorem is imported
from Shimizu integrality, nonvanishing or a suitable-vector
correspondence. The
[exact mean-product unfolding](global-rankin-probability-normalization.md)
is a separate normalization result and does not estimate this covariance.

## Written-proof review

The author derived and read the entire QV1--12 proof at SHA-256
`aa18cc2656f401a2c0ff7939c1e81a4ddd196c0bebe3fcfad8d68f4c1dc25cd9`.
The coordinating and five-flow researchers independently read and
passed the complete proof. They checked the weighted geometric
Cauchy factor, conjugate scalar evaluation, exact inverse energy,
first-slot covariance and all-cusp constant-term cancellation.
The used QP11--15, JP3--10 and PN source, measure and tube
interfaces were reopened. The coordinating researcher had also
independently derived the weighted tube and covariance identities.
This is a full mathematical and dependency review, not a new external
Shimizu or norm-theorem audit.

The author, coordinating and five-flow reviewers each read and passed
the complete saved proof and both navigation diffs, including the
display conversion and the squared-norm navigation clarification.
All local targets and scoped Markdown and repair-idempotence checks
passed. No covariance-rank bound, quantitative largest-eigenvalue
lower bound or formal verification is claimed.
