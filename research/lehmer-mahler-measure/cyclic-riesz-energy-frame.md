# The cyclic coefficient Riesz vector, its frame rank, and its energy

**Reviewed research, 2026-12-01.** This follows the actual
[ST cyclic source](spectral-trimming-and-cyclic-source.md#4-a-cyclic-source-with-an-exact-adjoint-preimage). It proves an exact rank bound using the orbit of the single
Schwartz function, and an energy identity in which the evaluation
Gram cancels for the coefficient Riesz vector. The latter does not,
by itself, recover the auxiliary adjoint norm gain. The global
Whittaker mass and the compressed auxiliary Gram remain quantitative
inputs.

## 1. The actual cyclic invariant source

Use the full modular finite compact $`K`$, with probability Haar.
Let $`e=\Psi/\|\Psi\|`$ in the isometric finite Schwartz realization,
and let $`C=\mathop{\mathrm{span}}\rho(K)e`$. Work in the conjugate
automorphic realization used in [QA/WR](quaternary-km-norm-and-volume.md#6-finite-scale-and-physical-source-conversion):
```math
 \mathcal{H}_C=(\overline{\mathcal{H}}\otimes C)^K,\qquad
 E w=(1\otimes e^*)w,\qquad E^*u=P_K(u\otimes e).
 \tag{CW1}
```
The unaltered real type and other finite conditions are retained.
All inner products are linear in the first slot. In particular
$`e^*(c)=\langle c,e\rangle`$.

The source can be given its physical Hilbert norm by multiplying
the corresponding product-Haar automorphic norm by two. This
common scalar does not change adjoints in CW1 or compact
orthogonal projections. In this convention the linear coefficient
functional on the conjugate realization is the complex conjugate
of the actual classical Fourier coefficient. No reality assumption
on the other finite coefficient vectors is made.

Evaluation is injective: if $`Ew=0`$, invariant-tensor covariance
shows that every coordinate against $`\rho(k)e`$ vanishes, and those
vectors span $`C`$. Let $`U=E\mathcal{H}_C`$, with its inherited scalar
automorphic norm. The actual weight and finite level make these
spaces finite-dimensional. Then
```math
 E:\mathcal{H}_C\longrightarrow U \text{ is invertible},\qquad
 E^*:U\longrightarrow\mathcal{H}_C \text{ is onto}.
 \tag{CW2}
```
For example an explicit preimage of $`w`$ is
$`u=(EE^*|_U)^{-1}Ew`$. This is an existence identity; no bound for
that inverse is inferred.

## 2. The single-Schwartz orbit bounds the actual geometric rank

Write $`\Lambda`$ for the adelic theta lift on the tensor source,
with the fixed archimedean KM form. Simultaneous right translation
of the source and Weil translation of the Schwartz vector leaves
the lift invariant, by a change of integration variable. Therefore
```math
 \Lambda(P_K(u\otimes e))=\Lambda(u\otimes e).
 \tag{CW3}
```
There is no compact-index factor because $`P_K`$ uses probability
Haar. The physical lift is twice this adelic lift in both
expressions; CW3 is unchanged for it.
Here $`u`$ remains an adelic source with the original product Haar.
It is not reinterpreted as a scalar classical source on a new
congruence quotient; that would require a separate compact-mass
conversion.

Fix $`w=E^*u`$ and its physical form $`\omega=\Omega(w)`$. Let
$`K_0`$ be the orthogonal lattice stabilizer used in ST13. Its
action commutes with every modular Weil operator. Consequently
every geometric translate of this form is
```math
                 k\omega=\Omega(u,k e),\qquad k\in K_0.
 \tag{CW4}
```
An inverse convention for right translation replaces $`k`$ by
$`k^{-1}`$ and gives the same orbit. For fixed $`u`$ the right side
is a linear function of $`k e`$. Hence
```math
 r_\omega:=\dim\mathop{\mathrm{span}}K_0\omega
       \le r_e:=\dim\mathop{\mathrm{span}}K_0 e.
 \tag{CW5}
```
In particular there is no factor $`\dim C`$ and no additional
automorphic multiplicity factor in this inequality.

The orbit of a locally constant compactly supported function under
a compact group is finite. If $`K_0e`$ leaves the original coefficient
module, take a finite Schwartz space containing that orbit and its
modular-compact orbit. This only provides a common realization for
CW4; it does not change $`u`$, the form, or its norm.

The [LS orbit-frame construction](orthogonal-orbit-local-system.md#2-the-compact-frame-and-its-exact-evaluation-norm) therefore has evaluation cost
$`r_\omega\le r_e`$ for this cyclic source and retains the original
scalar probability norm. An inverse-evaluation estimate is not
used for that rank conclusion. The actual base marked density,
finite rotational kernel and possible bundle reversal remain.
For the normalized quaternary lattice the geometric bound is
$`w\le4`$ and, if a reversal is admitted on the larger base,
one retains the further factor at most two. This statement does
not estimate $`r_e`$ or the probability energy.

## 3. Exact coefficient Riesz identity

Let $`\mathcal{W}:U\to\mathbb C`$ be the actual scalar Fourier
functional after evaluation at $`e`$, in the physical norm
convention of Section 1. Let $`u_{\mathcal{W}}\in U`$ be its Riesz
vector:
```math
 \mathcal{W}(u)=\langle u,u_{\mathcal{W}}\rangle,\qquad
 \ell(w)=\mathcal{W}(Ew),\qquad q_e=E^*u_{\mathcal{W}}.
 \tag{CW6}
```
The last identity is Riesz duality, not an estimate.
The original functional at $`\Psi`$ has Riesz vector
$`q_\Psi=\|\Psi\|q_e`$.

For any self-adjoint operator $`\mathcal{T}`$ on the actual source,
put $`\mathcal{A}=E\mathcal{T}E^*`$ on $`U`$. Then
```math
        \langle\mathcal{T}q_e,q_e\rangle
              =\langle\mathcal{A}u_{\mathcal{W}},u_{\mathcal{W}}\rangle.
 \tag{CW7}
```
This remains exact in the presence of kernels. A large inverse
evaluation-Gram eigenvalue in $`\mathcal{T}`$ cannot be counted a
second time on the right. It can instead reappear in the size of
the scalar Riesz vector, which has a different Hilbert domain.

Applied to the [actual global operator ST2](spectral-trimming-and-cyclic-source.md#1-the-physical-positive-operator), the physical norm is
exactly
```math
 \|\Omega(q_\Psi)\|_{\rm prob}^2
   =2\pi^{d-1}a_I\|\Psi\|^2
       \langle(E\mathscr R E^*)u_{\mathcal{W}},u_{\mathcal{W}}\rangle .
 \tag{CW8}
```
Here $`a_I=(2^dD_F\sqrt{R_3}\sqrt{D_E}M_{\mathfrak m})^{-1}`$.
The source norm has not been probability-normalized. Explicitly,
$`\|h_{\rm ad}\|^2=\frac12\|h\|_{\rm phys}^2`$ and
$`\Omega_{\rm phys}=2\Omega_{\rm ad}`$, giving the factor two in
CW8. Passing to a scalar Riesz vector does not remove either
conversion.

## 4. The relative-unimodular common-different local factor

Fix an odd finite place at which the literal Schwartz function is
$`1_L`$, the rank-four $`F_v`$-quadratic lattice $`L`$ is unimodular,
and no normalized auxiliary odd-depth block remains. Let
$`\delta=v(\mathfrak d_F)`$. Choose a local uniformizer and write
the trace character as
$`\psi_\delta(x)=\psi_0(c x)`$, where
$`c\in F_v^\times`$ has valuation $`\delta`$ and
$`\psi_0`$ has conductor $`O_v`$.
Define
```math
 \tau_c(g)=\mathop{\mathrm{diag}}(c,1)g\mathop{\mathrm{diag}}(c^{-1},1),
 \qquad K'=\tau_c^{-1}(SL_2(O_v)).
 \tag{CW9}
```
Thus the upper and lower entries of $`K'`$ lie respectively in
$`c^{-1}O_v`$ and $`cO_v`$.

The even-rank Schrödinger generators identify
$`\omega_{\psi_\delta,Q}=\omega_{\psi_0,Q}\circ\tau_c`$
up to the unitary identification of the self-dual Hilbert spaces.
The normalized vector $`e=1_L/\sqrt{\mathop{\mathrm{vol}}_{\psi_\delta}(L)}`$
is $`K'`$-fixed. The unitary identification includes the change
of self-dual additive measure, so this is not an equality of
unnormalized indicators in two differently measured spaces.
The automorphism $`\tau_c`$ preserves group Haar: its two root
space moduli cancel.

In any block where the matrix-coefficient contractions converge
absolutely, compact covariance gives the literal [SH identity](scalar-hecke-rallis-form.md#2-exact-scalar-convolution-including-the-compact-cell)
```math
 E\mathcal{T}_v E^*
   =\int_{SL_2(F_v)}
       \langle\omega(g)e,e\rangle\,\overline\pi_v(g)\,dg
   =:\mathcal{A}_v.
 \tag{CW10}
```
This is proved by inserting $`E^*u=P_K(u\otimes e)`$ and moving
the probability compact average through the integral. The
conjugate source is the actual QA convention. In rank four,
absolute convergence must be checked for the source block;
the high-rank all-unitary integrability statement in SH is
not being imported. Tempered blocks satisfy it by the same
Cartan matrix-coefficient estimate as LT, with the extra
rank-four Gaussian decay.

The kernel in CW10 is bi-$`K'`$-invariant. If
$`\overline\pi_v^{K'}`$ is a one-dimensional spherical line,
with unit vector $`u_0`$, then [QA12](quaternary-km-norm-and-volume.md#5-the-unramified-finite-denominator) after $`\tau_c`$ gives
```math
 \mathcal{A}_v=z_{\pi,v}P_{K'},\qquad
 z_{\pi,v}=
 \frac{L_v(1,\pi_v,\mathrm{std}\otimes\chi_{4,v})}
      {\zeta_v(2)L_v(2,\chi_{4,v})}.
 \tag{CW11}
```
The standard parameter is unchanged by this outer conjugation.
The same identity as a continued local zeta identity requires
matching the actual continued section, as in QA13; no separate
division by a central zero or pole is asserted here.

If $`z_{\pi,v}\ne0`$, CW10 implies the spherical line is in
the actual evaluation image. CW7 then reads
```math
 \langle\mathcal{T}_v q_e,q_e\rangle
                   =z_{\pi,v}|\mathcal{W}(u_0)|^2.
 \tag{CW12}
```
For the normalized local matrix of QA13 the factor
$`z_{\pi,v}`$ is removed. Thus no $`q^\delta`$ evaluation-frame
factor remains in this paired energy. The statement includes
the actual coefficient functional, not an arbitrary source
vector. Other places and source multiplicities may be retained
as tensor factors in CW6--CW12.

## 5. Whittaker transport does not bound its global Riesz mass

Let $`R_0=R\circ\tau_c^{-1}`$ on the same unitary Hilbert space.
A $`\psi_\delta`$-Whittaker functional for $`R`$ is a
$`\psi_0`$-Whittaker functional for $`R_0`$, with no change in
the vector or its Hilbert norm. This proves the local transport
identity without assuming a global $`GL_2`$ extension.
If such an extension is supplied, it can equivalently be
written by translating its spherical vector by
$`\mathop{\mathrm{diag}}(c^{-1},1)`$.

This local identity does not fix the global Whittaker
normalization, the number of automorphic copies, or the norm
of the global Fourier functional. In particular it does not
identify $`\|u_{\mathcal{W}}\|`$ with $`\|q_e\|`$. Their exact
relation involves $`EE^*`$:
```math
        \|q_e\|^2=\langle EE^*u_{\mathcal{W}},u_{\mathcal{W}}\rangle.
 \tag{CW13}
```

Here is the explicit cusp-width accounting. For a set of adapted
places put
$`\mathfrak d_S=\prod_{v\in S}\mathfrak p_v^{\delta_v}`$ and
$`D_S=N\mathfrak d_S`$. The principal adapted group has
upper translations $`\mathfrak d_S^{-1}`$ and lower-left
entries in $`\mathfrak d_S`$. Its translation covolume is
$`\sqrt{D_F}/D_S`$. The same [physical Parseval band](hilbert-km-curve-adjunction.md#9-the-explicit-coefficient-bound-and-remaining-curve-estimate), now in weight two,
therefore gives only
```math
 \|Q'_{\Psi,1}\|_{\rm phys}^2
       \le \|\Psi\|^2\,\frac{D_S}{\sqrt{D_F}}
                     \left(\frac{255}{j_2}\right)^d,\qquad
 j_2=\int_{1/(8\pi)}^{1/(2\pi)}e^{-4\pi v}\,dv .
 \tag{CW14}
```
This assertion uses the actual adapted full vector source or
a scalar subgroup containing all those translations.
The spherical projection appearing in CW12 is exactly the
Riesz vector of the same functional on the adapted spherical
subspace. Thus its norm is bounded by this full-space bound;
there is no need to identify the whole evaluation image with
that subspace.
For completeness the overlap count remains at most $`255^d`$:
the lower-left entries now lie in an integral ideal, so the
old $`51^d`$ boxes still contain at most one such entry.
The lower-right entries are integral and give $`5^d`$ boxes.
Two top rows over a fixed bottom row differ by a translation
in $`\mathfrak d_S^{-1}`$. Locally this follows because either
the lower-right entry is a unit or the lower-left entry
generates the local ideal; the determinant is one.
The half-open translation domain gives at most one image.
Parseval supplies its actual covolume, not that of $`O_F`$.

Always $`D_S\le D_F`$; the different at excluded bad places
is still retained. When all common-different places are
adapted, $`D_S=D_F`$.
Thus the crude adapted bound is larger by $`D_F`$ than the
standard weight-two coefficient bound. This is the same
arithmetic factor that a norm-only frame estimate would lose.
Local Whittaker transport has not made it disappear globally.

More explicitly, suppose CW11 has been matched on the actual
source blocks at the chosen places, and retain the norm
$`R'_{\max}`$ of the remaining actual global matrix, including
its standard L-value. Then CW8 and CW14 give only
```math
 \|\Omega(q_\Psi)\|_{\rm prob}^2
 \le \left(\frac{\pi}{2}\right)^{d-1}
 \frac{\rho_{\mathfrak m}D_S}
      {D_F^{3/2}\sqrt{R_3}\sqrt{D_E}}\,
       R'_{\max}\left(\frac{255}{j_2}\right)^d .
 \tag{CW15}
```
The [original NT auxiliary-adjoint prefactor](diagonal-auxiliary-plane-optimization.md#10-self-dual-scale-and-the-actual-new-norm) has
$`R_3D_F^{5/2}\sqrt{D_E}`$ in its denominator and uses
$`j_1`$. Relative to that prefactor, CW15 costs
$`D_SD_F\sqrt{R_3}(j_1/j_2)^d`$, before the remaining
matrix is estimated. This is an accounting comparison,
not a claimed lower bound on the actual Riesz energy.

The direct Riesz construction also does not automatically
retain the $`D_F\sqrt{R_3}`$ norm gain from the auxiliary
adjoint. In the notation of ST, that gain controls the
minimum-norm solution in the full source; CW6 selects a
particular exact solution. Recovering an adequate bound
requires either a stronger actual weighted Whittaker moment,
or control of $`T^*P_CT`$ and the energy of its minimum-norm
preimage. CW5 supplies the relevant single-Schwartz rank for
the former source's geometric frame. Neither route is
quantitatively completed here.

## Written-proof review

The tensor researcher derived and read CW1--CW15. The coordinating
and five-flow researchers independently read the complete actual
draft and passed its mathematical review, reopening the saved SH
identity, QA local and physical normalizations, NT adjunction and
HB coefficient bound. They checked the conjugate source, compact
probability average, exact orbit rank, Riesz energy, adapted twist,
source-domain restriction and retained cusp-width cost. The local
spherical specialization keeps its stated convergence and
continuation conditions; no new global spectral theorem is imported.

The author and coordinating reviewer read the complete saved proof
and passed it. No uniform energy bound or formal verification is claimed.
