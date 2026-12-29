# Local quadratic normalization of the two coupled Rankin inputs

**Reviewed research, 2026-12-01.** This uses the
[exact CT vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector)
and [GS SO integral](compatible-theta-rankin-realization.md#1-the-direct-character-and-the-probability-so-integral).
It removes ramification of the chosen ambient quadratic extension
that is invisible on the norm-one torus. Both local parameters
change together; the global Hecke character and actual automorphic
form do not change.

## 1. The actual CT scalar and its determinant character

At a finite place $`k=F_v`$, retain the actual anti-invariant
$`c`$ and choose the scalar $`a\in k^\times`$ from CT5.
Then $`z=ac`$ has valuations zero or one, with one possible
only in a ramified factor of $`E_v`$. Put

```math
\lambda=\psi_c,\qquad \lambda_0=\psi_z,\qquad
\xi=\chi_{a,k}.
```

Hilbert-symbol norm functoriality gives on the entire etale algebra

```math
\lambda_0(x)=\lambda(x)\xi(N_{E_v/k}x),\qquad \xi^2=1.
\tag{CN1}
```

Thus both characters restrict identically to $`T_v`$.
The literal Schwartz vector stays unchanged: on factors in the
intrinsic modulus it is $`\lambda_0`$ times the unit indicator,
and elsewhere it is the integral-lattice indicator.

For $`\det g=N(u)`$, the actual local integral is

```math
W_\lambda(g)=\int_{T_v}
[L(u)\omega(g_1)\phi_v](t^{-1})\lambda(tu)^{-1}\,dt.
```

Since $`N(tu)=\det g`$, CN1 gives pointwise

```math
W_\lambda(g)=\xi(\det g)W_{\lambda_0}(g).
\tag{CN2}
```

The two sides have identical norm-determinant support, so this
extends by zero to all of $`\mathrm{GL}_2(k)`$.
It holds before or after additive-character transport, which
preserves determinant.

Both literal unit-index values equal one when $`K_T`$ has mass one.
At $`g=1`$ the support cuts the torus integral down to
$`T_v\cap O_E^\times`$. CT8 gives there

```math
\phi_v(t^{-1})=\lambda_0(t)^{-1}=\lambda(t)^{-1}.
```

Its product with the character is one because these characters
are quadratic. Elsewhere the integrand vanishes.
The global factor $`1/(h_EL)`$ is not part of this local normalization.

## 2. The paired integral and tensor parameter are unchanged

For the other actual representation set

```math
\Pi_0=\Pi\otimes\xi,\qquad
W_{\Pi_0}(g)=\xi(\det g)W_\Pi(g),\qquad
\rho_0=\mathop{\mathrm{AI}}_{E_v/k}(\lambda_0)=\rho\otimes\xi.
```

Its center is still $`\delta`$ and its unit-index value is unchanged.
Since $`\xi`$ is real, CN2 gives

```math
\overline{W_\Pi(g)}W_\lambda(g)f_B(g)
 =\overline{W_{\Pi_0}(g)}W_{\lambda_0}(g)f_B(g).
\tag{CN3}
```

There is no measure change, averaging or inequality.
The literal paired integrals agree under every specified quotient
Haar for which they are defined. Their tensor parameters agree too:

```math
\Pi_0^\vee\otimes\rho_0\simeq\Pi^\vee\otimes\rho,\qquad
L_k(s,\Pi_0^\vee\times\rho_0)=L_k(s,\Pi^\vee\times\rho).
\tag{CN4}
```

Temperedness, center and unit-index scalars are preserved.
A large conductor of $`\xi`$ is not an independent factor in
this paired calculation.

The $`a_v`$ need not globalize to a scalar, nor the $`\xi_v`$
to a Hecke character. The separately normalized local parameters
are not asserted to be global automorphic representations.
The original global parameters, their SC positive values and the
DP determinant-one identity remain the global objects.

## 3. All odd relatively unramified places reduce to UF or DV

Suppose the residue characteristic is odd and $`E_v/k`$ is
unramified, including split. Then $`z`$ is a unit in every factor,
so $`\lambda_0`$ is unramified: the odd-residue quadratic Hilbert
character attached to a unit is unramified or trivial.
CT gives $`\phi_v=1_{O_E}`$. Thus after the common-different
transport, $`\rho_0`$ has the actual spherical unit-lattice vector.

If $`B_v`$ splits, its auxiliary section is spherical.
The normalized local product has a $`K`$-fixed vector, so every
nonzero actual constituent makes $`\Pi_0`$ unramified.
[UF6](common-different-rankin-factor.md#3-the-unramified-integral-at-unitary-point-one)
gives, for unramified additive character and $`\mu_0`$,

```math
I_v=\overline{W_\Pi(1)}
 \frac{L_k(1,\Pi^\vee\times\rho)}{\zeta_k(2)}.
\tag{CN5}
```

The binary unit-index scalar is one.
RT4 or RT5 supplies the absolute-different factor in the
original measure convention. The original $`\lambda`$ or $`\Pi`$
may be ramified by the simultaneous determinant twist.

If $`B_v`$ is division, its local degree over $`\mathbb Q_3`$
is odd. The normalized unramified $`\rho_0`$ still has parameters
$`1,-1`$: a quadratic twist preserves the D4 determinant and
sends a reflection to its negative, with the same two eigenvalues.
The normalized product has the finite Steinberg type.
[DV7–8](relative-rankin-transport-and-division.md#5-the-unramified-pi-calculation-on-its-actual-steinberg-line)
therefore give factors $`(q+1)/q^2`$ or $`q^{-1}`$, with the
original tensor Euler factor and unit-index scalar by CN3–4.

## 4. The determinant Fourier identity allows common line covariance

Suppose $`Z,f`$ have the same unitary right character
$`\eta_K`$ under a compact open $`K`$:

```math
Z(gk)=\eta_K(k)Z(g),\qquad f(gk)=\eta_K(k)f(g).
```

Their paired product is right invariant. The identical
[DP fiber and Fourier proof](determinant-slice-rankin-fourier.md#2-a-finite-component-group-for-the-literal-forms)
therefore gives

```math
\langle Z|_{\mathrm{SL}_2},f|_{\mathrm{SL}_2}\rangle_{\rm prob}
 =\sum_{\chi\in\widehat{C/\det K}}
   \langle Z,f\otimes\chi\rangle_{\mathrm{PGL}_2,\mathrm{prob}}.
\tag{CN6}
```

No representation or norm changes. This remains a sum of probability
Fourier coefficients, without an extra group-order divisor.

At every odd relatively unramified place above, the product and
its nonzero projections have common character $`\xi\circ\det`$
on the conjugate $`K`$ when $`B`$ splits, or on the conjugate
Iwahori when $`B`$ is division. This follows from the normalized
spherical product or DV4. In both cases the determinant image is
$`O_v^\times`$. Using these line stabilizers and pointwise fixers
elsewhere, CN6 includes only quadratic characters unramified at
every odd relatively unramified place.

CN3 therefore applies to each such Fourier term: its $`\Pi_0`$
is additionally twisted only by an unramified quadratic character
there, while $`\rho_0`$ and the auxiliary section keep their form.
CN5 or DV7–8 evaluates each local factor with the appropriate
original tensor Euler factor and original unit-index scalar.
This uses common line covariance, not an arbitrary deeper fixer.

Relative $`E`$ ramification and dyadic unit cutoffs still require
their literal paired calculation. No global positive operator
or product-norm lower bound is inferred.

## Written-proof review

The author derived and read the complete CN1–6 draft at SHA-256
`b53086d7fe9a37f7ae334b39c2d317fb5c443fb12f807a9d56d951d074f13ad4`.
The coordinating and five-flow researchers independently read
and passed the full proof. They reopened CT3–8, the actual GS
SO/Whittaker formulas and the complete DP probability/Fourier
argument. The reviewed RT/DV identities were also used.
CN1 is the already sourced Hilbert-symbol compatibility;
CN2–4 are direct substitutions and CN6 the same Fourier proof
with common line covariance. No new external analytic theorem
or global norm lower bound is claimed.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
