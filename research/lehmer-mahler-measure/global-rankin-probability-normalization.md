# The global probability normalization of the literal Rankin pairing

**Reviewed normalization continuation, 2026-12-01.** This completes the
global measure and real factors for the
[compatible product](compatible-theta-rankin-realization.md) and its
[literal finite transport](relative-rankin-transport-and-division.md).
The exact prefactor is
$`(16\pi)^{-d}/(h_ELD_F^2\zeta_F(2)^2)`$.
The full projective pairing and its determinant-one Fourier sum remain
separate. The calculation does not lower-bound the product norm or
replace an unresolved local contraction by its standard Euler factor.
The construction remains Salem-only.

## 1. Fixed global and local objects

Let $`F`$ be the totally real Salem field, $`d=[F:\mathbb Q]`$,
$`D=D_F`$, $`h=h_E`$ and $`L=\log\beta`$. Use the literal binary form
$`\Xi=\Xi_{\psi_c}`$ and the quaternion genus section with
$`P=2O_B`$ from
[GS](compatible-theta-rankin-realization.md#1-the-direct-character-and-the-probability-so-integral).
Write $`Z=\Xi E(1,\phi_B)`$, and let $`f`$ be a pure-tensor cusp
form in a contributing weight-three representation $`\Pi`$, with
center $`\delta=\chi_{-1,F}`$. Inner products are linear in the first
slot.

The global additive character is the trace character, with real part
$`e^{2\pi ix}`$; its self-dual additive measure gives
$`\mathbb A_F/F`$ volume one. At a finite place write
$`t_v=v(\mathfrak D_F)`$,
$`\psi_v(x)=\psi_{0,v}(d_vx)`$ and $`v(d_v)=t_v`$.
The local binary torus measure is the one used by GS: its maximal
norm-one unit group has mass one. The global binary Whittaker factor
outside the product of these local integrals is exactly $`1/(hL)`$.
No additional finite-class average is introduced.

Factor the global Whittaker function of $`f`$ as a tensor, taking its
real lowest-weight factors to be

```math
W_{3,\sigma}(i(y))=\mathbf 1_{y>0}y^{3/2}e^{-2\pi y}.
\tag{GR1}
```

The scalar needed for this choice is absorbed into a finite Whittaker
factor. Finite factors therefore are the actual factors of $`f`$ and
are not individually assigned unit value. Their product at the identity
is its classical unit-index coefficient.

Put $`X=\mathrm{PGL}_2(F)\backslash\mathrm{PGL}_2(\mathbb A_F)`$,
with Haar probability. The projective quotient is used for the paired
function $`\Xi E\overline f`$, whose central characters cancel;
the individual forms need not have trivial center.

## 2. The projective differential and full physical volume

On the projective matrix chart represented by $`(a,b;c,1)`$, use
the rational invariant form

```math
\Omega=\frac{da\wedge db\wedge dc}{(a-bc)^2}.
\tag{GR2}
```

It results by dividing the invariant matrix-group form
$`\det(g)^{-2}dg_{11}\,dg_{12}\,dg_{21}\,dg_{22}`$ by
$`dz/z`$ for scalar matrices. Consequently it is an invariant
form on $`\mathrm{PGL}_2`$. Pulling it back to $`\mathrm{SL}_2`$,
on the [PN chart](direct-probability-norm-budget.md#1-the-full-finite-compact-source-volume),
gives $`2\omega_{\mathrm{SL}_2}`$. The global product formula for
$`2`$ must be retained: this pullback does not introduce an adelic
factor $`2^d`$.

At a finite place, $`\mathrm{PGL}_2(O)`$ is the smooth hyperspecial
model with $`q(q^2-1)`$ residue classes. Its identity residue class
has the three additive coordinates $`1+\varpi O,\varpi O,\varpi O`$,
with unit denominator in GR2. The self-dual additive coordinate
measures therefore give

```math
\mathop{\mathrm{vol}}_{|\Omega|}\mathrm{PGL}_2(O)
=q^{-3t/2}(1-q^{-2}).
\tag{GR3}
```

This also holds above two; it does not use surjectivity of
$`\mathrm{SL}_2(O)`$ onto $`\mathrm{PGL}_2(O)`$.

At a real place use signed Iwasawa coordinates $`n(x)i(y)k`$,
with $`y\in\mathbb R^\times`$ and $`k`$ in the connected projective
rotation group. Give that circle probability Haar. On each sign
component put

```math
dg_{\rm ph}=\frac{dx\,dy}{|y|^2}\,dk.
\tag{GR4}
```

The projective rotation angle has period $`\pi`$. At the identity,
the pullback $`2\omega_{\mathrm{SL}_2}`$ is $`dx\,dy\,d\theta`$
in absolute value, whereas $`dk=d\theta/\pi`$. Thus
$`|\Omega|=\pi\,dg_{\rm ph}`$ on the positive component and, by
invariant translation, on the negative component. Equivalently this
is the pushforward of PN's special-linear physical Haar to its
positive projective image, continued by translation to the other
component.

At finite places now give $`\mathrm{PGL}_2(O_v)`$ mass one, and use
GR4 at infinity. The resulting product Haar $`dg`$ satisfies

```math
d\mu_{\rm Tam}=\pi^dD^{-3/2}\zeta_F(2)^{-1}dg,
\qquad
\mathop{\mathrm{vol}}_{dg}X
=2D^{3/2}\zeta_F(2)/\pi^d=2V_{\rm src}.
\tag{GR5}
```

The measure defined using self-dual coordinates is Tamagawa measure,
as in PN. The established value $`\tau(\mathrm{PGL}_2)=2`$ is
[Ono, *On Tamagawa Numbers*](https://www-fourier.univ-grenoble-alpes.fr/~panchish/ETE%20LAMA%202018-AP/Borel_Algebraic%20Groups%20and%20Discontinuous%20Subgroups.pdf),
Section 4, Example (2), printed p. 128, with $`n=2`$.
Its notation $`\mathrm{PSL}(n)`$ denotes the projective algebraic
group. The actual passage was visually read, together with the
previously used semisimple measure conventions. No new proof of that
Tamagawa theorem is claimed.

The probability factor is therefore $`1/(2V_{\rm src})`$.
For $`F=\mathbb Q`$ the full physical quotient has volume
$`\pi/3`$, the usual effective modular volume. This check does
not identify all Hilbert finite components with a principal component.

## 3. Quotient measures and literal Fourier unfolding

Let $`\mu_{0,v}`$ be the finite quotient measure of
[UF](common-different-rankin-factor.md) and
[RT](relative-rankin-transport-and-division.md#2-the-exact-quotient-haar-factor-at-all-finite-places):
$`\mathrm{PGL}_2(O_v)`$ and $`N(O_v)`$ have mass one.
Its torus formula is $`|y|^{-1}d^\times y\,dk`$, with
$`O_v^\times`$ and $`K_v`$ of mass one. Dividing instead by
the trace-self-dual unipotent Haar gives

```math
d\mu_{\psi,v}=q_v^{t_v/2}d\mu_{0,v}.
\tag{GR6}
```

At a real place division of GR4 by $`dx`$ gives
$`dy/|y|^2\,dk`$, with $`y\in\mathbb R^\times`$ and connected
compact probability. Using signed $`y`$ is important: there is no
further division by two from a disconnected maximal compact.

Choose a holomorphic family of induced sections through the actual
section at $`s=1`$, with upper-triangular law $`|a/d|^s`$.
Here $`s`$ is the unitary Rankin parameter, not the variable in
[GS6's Siegel--Weil family](compatible-theta-rankin-realization.md#3-the-actual-quaternion-genus-eisenstein-section).
With GS's convention $`|a(g)|=|a/d|^{1/2}`$, its variable is
$`s_{\rm SW}=2s-1`$. Both families have precisely the same literal
section at one. At a finite place first choose such a family
$`f_{0,v}(s,g)`$ through the transported relative section, and then use
$`f_{\psi,v}(s,g)=f_{0,v}(s,b_v^{-1}gb_v)`$.
This is allowed because conjugation preserves the triangular ratio.
At $`s=1`$ it is exactly RT2. Comparing different flat extensions
away from one is unnecessary. At infinity use the weight-two section
$`f_\infty(s,i(y)k)=|y|^s e^{2i\theta}`$.

For $`\mathop{\mathrm{Re}}s>1`$ sufficiently large, unfold the
Eisenstein sum on $`X`$. Next integrate the Fourier expansions of
$`\Xi`$ and $`\overline f`$ over $`N(F)\backslash N(\mathbb A_F)`$,
with its probability self-dual measure. The zero terms vanish by
cuspidality. The nonzero indices agree; sum over all $`F^\times`$,
putting the binary Whittaker function equal to zero off the global
norm support. The $`F^\times`$ sum then unfolds to the full
adelic torus. These changes give exactly

```math
\begin{aligned}
\langle\Xi E(s),f\rangle_{X,\mathrm{prob}}
&=\frac1{2V_{\rm src}hL}\prod_v I_{\psi,v}(s),

\\ I_{\psi,v}(s)
&=\int_{ZN\backslash\mathrm{GL}_2(F_v)}
\overline{W_{\Pi,v}(g)}W_{\rho,v}(g)f_{B,v}(s,g)
\,d\mu_{\psi,v}(g).
\end{aligned}
\tag{GR7}
```

The real measure is the one just described. There is no factor equal
to the norm-domain index two: GS extends $`\Xi`$ by rational
invariance and zero to the full quotient, retaining the zero
Whittaker terms throughout. There is no determinant-class cardinality
in this full pairing. This is the literal general-field Fourier
unfolding, following the steps of
[Popa, Proposition 4.3.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/692499C817F27A30C37241AFA35E5691/S0010437X06002259a.pdf/central-values-of-rankin-l-series-over-real-quadratic-fields.pdf),
printed pp. 843--844, whose complete displayed proof was read.
It uses neither that proposition's coprimality assumptions nor
its restricted finite test-vector evaluations.

Both sides continue to $`s=1`$. On the left the actual coherent
section has the holomorphic genus-theta value from GS; pairing
with two rapidly decreasing cusp factors is legitimate.
The chosen family retains real compact weight two. The
one-dimensional residual representations at this point have real
compact weight zero, so their residue vanishes on this entire
fixed-type section space. Thus the value depends on the section
at one, and the changed extension or parameter adds no
derivative-residue term. On the right use meromorphic continuation
of the finite Rankin factorization below. Absolute convergence of
an infinite Euler product at one is not asserted.

## 4. The exact real integral

At a compact real norm plane, its literal local binary integral
at $`i(y)`$, for $`y>0`$, is $`\sqrt y\,e^{-2\pi y}`$:
use a norm lift $`\sqrt y`$, the Gaussian
$`e^{-2\pi|z|^2}`$ and the probability unit circle.
It vanishes for $`y<0`$ by the norm-domain condition.

At the primary split place,
$`Q(x_1,x_2)=x_1x_2`$ and
$`\phi=(x_1+x_2)e^{-\pi(x_1^2+x_2^2)}`$, with the torus sign
retained. GS gives, for $`y>0`$ after $`r=s/\sqrt y`$,

```math
W_{\rho,0}(i(y))
=2y\int_0^\infty(s+s^{-1})
e^{-\pi y(s^2+s^{-2})}\frac{ds}{s}
=2\sqrt y\,e^{-2\pi y}.
\tag{GR8}
```

For the last identity use $`u=s-s^{-1}`$, so
$`du=(s+s^{-1})ds/s`$ and $`s^2+s^{-2}=u^2+2`$.
For $`y<0`$ the analogous integrand has $`s^{-1}-s`$ in place of
$`s^{-1}+s`$ and cancels under $`s\mapsto s^{-1}`$.
Thus this Whittaker function also has positive support.

The actual holomorphic weights are three, one and two, so their
compact characters cancel in $`\overline{W_\Pi}W_\rho f_B`$.
Using GR1 and quotient $`dy/y^2`$ gives

```math
\prod_{\sigma\mid\infty}I_{\psi,\sigma}(s)
=2\left[\frac{\Gamma(s+1)}{(4\pi)^{s+1}}\right]^d,
\qquad
\prod_{\sigma\mid\infty}I_{\psi,\sigma}(1)
=2(4\pi)^{-2d}.
\tag{GR9}
```

The factor two occurs only at the primary binary place.
It cancels the global factor two in GR7, not a factor $`2^d`$.
The chosen real Whittaker factors have leading coefficient one,
not value one at $`i(1)`$; that distinction is part of GR1.

## 5. The finite residual contraction and assembled formula

For every finite place use RT to transport both inputs and the
section to $`\psi_{0,v}`$, and denote the integral with
$`\mu_{0,v}`$ by $`I_{0,v}(s)`$. Equations RT4--5 and GR6 give
$`I_{\psi,v}(s)=q_v^{-t_v/2}I_{0,v}(s)`$.
Define the exact normalized residual

```math
\mathcal R_v(f;s)
=\frac{\zeta_v(2s)}{L_v(s,\Pi^\vee\times\rho)}I_{0,v}(s).
\tag{GR10}
```

At almost all places this equals one. At other places it is the
actual conjugate-linear functional of the transported source vector.
No division by $`W_{\Pi,v}(1)`$ occurs. The local Euler factor
is nonzero and finite at $`s=1`$ by temperedness, so GR10 makes
sense there even when the actual integral or unit coefficient vanishes.

For example, UF and
[CN](coupled-quadratic-source-normalization.md) give
$`\mathcal R_v(f;1)=\overline{W_{\Pi,v}(1)}`$ at every covered
odd split-quaternion, relatively unramified place. At a covered
division place it is instead $`\zeta_v(2)(q+1)/q^2`$ times that
value in the unramified principal case, or $`\zeta_v(2)/q`$ times
that value in the special case. Relative binary ramification and
dyadic cutoffs retain their entire residual functionals. A zero unit
coefficient does not authorize cancellation of a factor in them.

Factoring for $`\mathop{\mathrm{Re}}s>1`$ and continuing gives at
$`s=1`$

```math
\boxed{\displaystyle
\langle Z,f\rangle_{X,\mathrm{prob}}
=\frac{(16\pi)^{-d}}{hL\,D_F^2\zeta_F(2)^2}
L_F(1,\Pi^\vee\times\rho)
\prod_{v<\infty}\mathcal R_v(f;1).}
\tag{GR11}
```

The residual product is finite for a pure tensor normalized as in
GR1. Tensor rescalings preserving the global Whittaker function
preserve its product. For a general finite linear combination use
conjugate linearity, without a falsely factored product. GR11 uses
the original global standard value; the local simultaneous twists
of CN need not globalize.

To check the constants directly, GR7 supplies
$`(2V_{\rm src}hL)^{-1}`$, finite transport supplies
$`D_F^{-1/2}`$, UF supplies $`\zeta_F(2)^{-1}`$, and GR9 supplies
$`2(4\pi)^{-2d}`$. Since
$`V_{\rm src}=D_F^{3/2}\zeta_F(2)/\pi^d`$, these give precisely
the prefactor in GR11.

## 6. The determinant-one formula and limitation

Choose the actual common fixer or the common line covariance of CN6.
For the finite quadratic determinant family $`\widehat C_K`$, apply
[DP](determinant-slice-rankin-fourier.md#2-a-finite-component-group-for-the-literal-forms)
term by term. Its twists leave the real positive Whittaker factors
and unit-index coefficients unchanged. Every term has the same
displayed global prefactor:

```math
\langle Z|_{\mathrm{SL}_2},f|_{\mathrm{SL}_2}\rangle_{\rm prob}
=\frac{(16\pi)^{-d}}{hL\,D_F^2\zeta_F(2)^2}
\sum_{\chi\in\widehat C_K}
L_F(1,(\Pi\otimes\chi)^\vee\times\rho)
\prod_{v<\infty}\mathcal R_v(f\otimes\chi;1).
\tag{GR12}
```

The sum has no group-order divisor. Its standard values are
[positive by SC11](compatible-rankin-conductor.md#5-the-rankin-value-has-a-positive-sign),
but the residual contractions need not have the same phase.
GR11--12 therefore do not identify $`Z`$ with a positive diagonal
operator on coefficient Riesz vectors. They neither turn an arbitrary
oldvector into a newvector nor compare its unit coefficient with its
Petersson norm.

The factors $`D_F^{-2}`$ and $`hL`$ are exact normalization
information, not an upper bound or a counterexample to the remaining
[probability-norm target](direct-probability-norm-budget.md#4-the-remaining-sufficient-lower-bound).
Unresolved relative and dyadic contractions can couple source vectors;
this proof does not bound the actual scalar Riesz mass. It does not
imply that every mean-product method must fail.

## Written-proof and source review

The author derived and read the complete GR1--12 argument at SHA-256
`13ca13521642c23c8bf8324b822fb7123b9d1f2b8fb9159f10ef0f0d0ec7b7e3`.
The coordinating and five-flow reviewers independently read and passed
the entire proof and its measure, source and local interfaces.
The complete PN, GS, UF, RT, CN and DP conventions were reopened.
All three read Ono's actual scanned printed p. 128, Section 4,
Examples (1)--(2), and Popa's Proposition 4.3.1 setup and complete
displayed proof on printed pp. 843--844. Earlier actual Popa
Sections 2.1 and 4.2 inputs retain their recorded scope.
The established Tamagawa theorem is an external input; its full proof
was not audited here. No new external norm theorem is claimed.

The author, coordinating and five-flow reviewers each read and passed
the complete saved proof and both navigation diffs, including the
display conversion and the squared-norm navigation clarification.
All local targets and scoped Markdown and repair-idempotence checks
passed. No lower product norm or formal verification is asserted.
