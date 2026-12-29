# Harmonic periods select finite-tempered critical sources

**Reviewed research, 2026-12-01.** This is a reduction for
the actual Salem ternary KM construction. It keeps the marked
quotient, Schwartz family, measures and periods fixed. It removes
source blocks that are not tempered at some finite place from
the period problem, without asserting that their entire theta
lifts vanish. The remaining central-value and marked-volume
estimates are not supplied.

## 1. The actual source and compact target

Use the [Hilbert curve construction](hilbert-km-curve-adjunction.md)
and its [critical Rallis interface](critical-ternary-rallis-interface.md), with
```math
 W=(E,N_{E/F})\perp(F,u^2),\qquad H=SO(W)\simeq PB^\times.
 \tag{HT1}
```
Here $`F`$ is totally real, $`E/F`$ has exactly one split real
place, and $`B`$ is the even Clifford quaternion algebra. The
primary real factor is $`PGL_2(\mathbb R)`$; all other real
factors are compact. Since $`[F:\mathbb Q]\ge2`$, the quadratic
space and quaternion algebra are anisotropic over $`F`$.

Let $`\mathscr S`$ be the fixed, finite-dimensional holomorphic
parallel-weight-$`3/2`$ cuspidal source with its actual unitary
finite coefficient type. It can be the scalar-level source or
the full Weil-orbit source of WR. The classical map
$`\Omega:\mathscr S\to A^1(\mathcal X)`$ is the antilinear
closed-one-form theta lift on the finite union $`\mathcal X`$
of marked compact curves in the full special-orthogonal
quotient. Each component carries its physical hyperbolic metric;
the full probability norm has the positive component weights
specified in WR15. No equality of individual component norms
is assumed.

On every component use the orthogonal harmonic projection
$`\mathcal H`$. For orbifolds, take a normal torsion-free
finite cover, apply the usual projection, and descend. The
projection commutes with the finite deck group. For every
smooth closed form,
```math
 \omega-\mathcal H\omega=du,\qquad
 \int_c\mathcal H\omega=\int_c\omega,\qquad
 \|\mathcal H\omega\|^2\le\|\omega\|^2.
 \tag{HT2}
```
These are componentwise identities, hence also hold for any
positive weighted sum of the component norms. One direct proof
solves $`\Delta u=d^*\omega`$ with zero mean and uses the
orthogonality of exact and harmonic forms. This is the compact
Hodge argument already saved in the [compact-cycle adjunction](km-compact-cycle-adjunction.md#5-descent-and-the-compact-ternary-curve); it makes no assertion on
the earlier noncompact orthogonal quotient over $`\mathbb Q`$.

## 2. Which target representations can contain harmonic forms

A complex harmonic one-form on an oriented compact hyperbolic
curve is a sum of a holomorphic form $`f(z)\,dz`$ and an
antiholomorphic form. Their automorphic coefficients have,
on the identity component, respectively the lowest- and
highest-weight discrete series $`D_2^+`$ and $`D_2^-`$.
Indeed the differential transformation law gives weight two;
holomorphy annihilates the lowering operator. On the full
$`PGL_2(\mathbb R)`$ the two are exchanged by the other component
and belong to the same weight-two discrete-series representation.
This statement preserves both components rather than assuming
that a reflection fixes the odd Schwartz source.

At each other real place the KM coefficient is the definite
Gaussian and is invariant under the entire compact $`SO(3)`$.
Consequently every irreducible automorphic representation
$`\sigma`$ contributing to $`\mathcal H\Omega`$ has
```math
 \sigma_{\sigma_0}=D_2,\qquad
 \sigma_\tau=1\quad(\tau\ne\sigma_0).
 \tag{HT3}
```
No one-dimensional quaternionic automorphic character can
satisfy HT3: its primary restriction to the connected compact
rotation group is trivial, whereas the cotangent coefficient
has nonzero rotation weight.

This use of the automorphic spectrum can also be read directly
from forms. Finite Hecke correspondences are finite sums of
local isometries; pullback and its adjoint commute with the
Hodge Laplacian. Thus harmonic projection preserves the
underlying automorphic summands as the level varies. At the
primary infinite factor, the preceding holomorphic and
antiholomorphic description identifies the corresponding
summands. No claim that arbitrary right translations preserve
a fixed cotangent $`K_\infty`$ type is needed.

## 3. The global transfer and finite temperedness of the target

The precise global input is Badulescu--Renard, *Unitary dual
of GL(n) at archimedean places and global Jacquet--Langlands
correspondence*, Compositio 146 (2010), Theorem 18.1,
printed p. 1159, with the discrete-spectrum classification
on p. 1160. Its [primary PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EB6126218DA970DB2E95C55C0337150F/S0010437X10004707a.pdf/unitary_dual_of_gln_at_archimedean_places_and_global_jacquetlanglands_correspondence.pdf)
was actually read at those passages and at Section 9.3,
Remark 9.6, for the real local transfer.

Inflate $`\sigma`$ from $`PB^\times`$ to $`B^\times`$ with trivial
central character. The global theorem transfers it to a
discrete automorphic representation $`\Pi`$ of
$`GL_2(\mathbb A_F)`$, agreeing at split places. At the primary
place $`\Pi_{\sigma_0}=D_2`$. A residual discrete representation
of $`GL_2`$ is a character of the determinant: this is the
$`GL_2`$ specialization of the discrete-spectrum classification.
It cannot have this primary component. Hence $`\Pi`$ is
cuspidal.

The local real Jacquet--Langlands transfer of the trivial
representation of the compact projective quaternion group is
$`D_2`$. Thus $`\Pi`$ has parallel holomorphic weight two,
with trivial central character. The full real discrete series
contains its holomorphic weight-two vector at every place.

Blasius, *Hilbert modular forms and the Ramanujan conjecture*,
[arXiv:math/0511007v1](https://arxiv.org/pdf/math/0511007v1),
Theorem 1 on printed p. 1 and Section 2.2 on pp. 14--15, applies:
```math
              \Pi_v\ \text{is tempered at every finite }v.
 \tag{HT4}
```
The stated theorem includes ramified and dyadic places and
requires weights of the same parity and at least two, as here.
Those exact source passages were read; no independent audit
of the full proof of Ramanujan is claimed.

At a finite split quaternion place $`\sigma_v=\Pi_v`$.
At a finite nonsplit place the projective quaternion group is
compact, so every irreducible unitary $`\sigma_v`$ is tempered.
Therefore
```math
              \sigma_v\ \text{is tempered at every finite }v.
 \tag{HT5}
```
This is a qualitative assertion uniform in field and level.
No quantitative bound for the number, conductor or norms of
the occurring representations follows from it.

## 4. Local theta matching includes the dyadic places

Gan--Savin, *Representations of metaplectic groups I*,
Compositio 148 (2012), Theorem 5.1, printed p. 1669, identifies
the rank-one local Shimura correspondence and says that it
preserves temperedness in both directions. Its
[primary PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EB78E272B49563E482112C2F5C0BB8E4/S0010437X12000486a.pdf/representations-of-metaplectic-groups-i-epsilon-dichotomy-and-local-langlands-correspondence.pdf)
was actually read at Theorems 1.3 and 5.1--5.3.
The orthogonal extension is the extension that actually occurs;
it is not freely replaced by the other determinant extension.

To include residue characteristic two, use Gan--Takeda,
*On the Howe duality conjecture in classical theta
correspondence*, [arXiv:1405.2626v3](https://arxiv.org/pdf/1405.2626v3),
Theorems 1.2--1.3 and the paragraph immediately following
them on printed p. 2. These almost-equal-rank results hold
in all residual characteristics and explicitly remove the
odd-residue-characteristic assumption from the Gan--Savin
local Shimura results. The full theorem statements and that
scope paragraph were read.

The actual form $`W_v`$ need not have the discriminant-one
normalization used there. Multiplying its form by a square-class
representative of its discriminant makes the discriminant one,
and dividing the additive character by that scalar gives the
same Weil representation. This changes no orthogonal group or
temperedness assertion. Keep the actual additive character and
the actual orthogonal extension throughout. In particular this
argument does not change Wu's character in WR2 or identify its
standard $`L`$-function with a different normalization.

Suppose a cuspidal genuine source summand $`\pi`$ contributes
nontrivially to a target automorphic summand $`\sigma`$.
The nonzero global theta pairing, with all but one local
vector fixed, supplies the corresponding nonzero local theta
pairing at each place. This is the usual local occurrence
consequence of the global theta construction; all integrals
here have cuspidal source and compact target. Applying the
rank-one correspondence to HT5 gives
```math
 \mathcal H\Omega(\pi)\ne0
       \quad\Longrightarrow\quad
       \pi_v\ \text{is tempered for every finite }v.
 \tag{HT6}
```
Source conjugation and contragredients in the first-slot-linear
convention do not affect temperedness. Global irreducibility
of the theta lift is not used: it suffices to select any
nonzero harmonic target summand.

## 5. An actual period-preserving projection of the source

Decompose the conjugate adelic source realization into its
orthogonal irreducible cuspidal summands, retaining every
multiplicity copy as in WR5 and WR12. Let $`P_{\rm temp}`$
be the orthogonal projection onto the sum of the summands
tempered at every finite place, transported back to the
classical holomorphic source.

Each isotypic projection commutes with the source group
action. It consequently preserves the actual finite
covariant tensor condition, the holomorphic real type and
the original level. The physical/adelic conversion is one
common positive scalar, so this is also an orthogonal
projection for the physical Petersson norm. It neither
changes the finite Schwartz embedding nor averages over a
larger orthogonal compact subgroup.

By HT6 the harmonic projection of every omitted summand
is zero. Thus, for every source $`h`$,
```math
 \mathcal H\Omega(h)=\mathcal H\Omega(P_{\rm temp}h),
 \qquad
 \|P_{\rm temp}h\|_{\rm phys}\le\|h\|_{\rm phys}.
 \tag{HT7}
```
Both theta forms are closed. Applying HT2 on each marked
component gives the stronger period statement
```math
 \Omega(h)-\Omega(P_{\rm temp}h)=du_X\quad\text{on each }X,
 \qquad
 \int_c\Omega(P_{\rm temp}h)=\int_c\Omega(h)
 \tag{HT8}
```
for every closed curve $`c`$ in that component.
The primitives $`u_X`$ are allowed to differ between components.
No equality of the two one-forms or their full norms is asserted.

For the actual full-Weil source $`h_\Phi`$ of WR20 put
$`h_\Phi^{\rm temp}=P_{\rm temp}h_\Phi`$. Then
```math
 \|h_\Phi^{\rm temp}\|^2
       \le \|\Phi_{\mathfrak m}\|^2D_F^{-1}(255/j_1)^d,
 \qquad
 \int_\gamma\Omega(h_\Phi^{\rm temp})=2 .
 \tag{HT9}
```
The same $`K_W`$, curve, primitive unit, area and component
probability weight are retained. This projected source need
not satisfy the original pointwise adjoint equation
$`T^*h=Q_\Phi`$; HT8 is the independently proved replacement
for its period use.

In particular any exceptional or unary source contribution
that is not tempered at a finite place has zero periods on
all these compact target components. This does not classify
all unary representations, nor assert that every local odd
Weil representation is non-tempered.

## 6. Consequence for the remaining critical matrix

Let $`R_{\max}^{U,{\rm temp}}`$ be WR11 restricted to the
finite-tempered summands of the actual full-Weil source.
The original WR quadratic identity still applies to
$`h_\Phi^{\rm temp}`$. HT9 therefore gives, with unchanged
physical constants,
```math
 L_*\ge
 \frac{4A_2(1)(2\pi)^{1-d}D_F^{3/2}\sqrt{D_E}}
      {\mathcal V_X\rho_{\mathfrak m}
                     R_{\max}^{U,{\rm temp}}}
             \left(\frac{j_1}{255}\right)^d,
 \qquad 0\lt L_*\le1/10 .
 \tag{HT10}
```
The period two ensures that this projected source is not zero.
One can retain its actual Rayleigh quotient instead of the
supremum. Exact local kernels, finite levels, global
multiplicities and marked density have not been removed.

This reduction justifies applying finite-tempered local
estimates to a period-preserving source. The subsequent
[local matrix bound](tempered-ternary-local-matrix-bound.md)
controls every normalized bad-place matrix on the actual
coefficient space, including dyadic places, without a
coefficient-dimension factor. Its explicit finite product
retains the lattice depths and does not bound the global
central value or $`\mathcal V_X`$. The Salem signature, compact
ternary target and one primitive relative-unit direction
remain essential.

## Review status

The tensor researcher wrote this argument, read its complete
integrated proof and the cited primary theorem passages, and
checked the saved HA/KD/WR interfaces. The coordinating and three-flow researchers
each read this entire actual draft, reopened the cited primary
theorem passages and saved interfaces, and passed the complete
mathematical and source-scope review. The source theorems are
used at their stated scope; their complete external proofs
were not independently audited. No numerical test or Lean
verification is claimed.
The tensor and three-flow researchers also read the complete saved
proof and both navigation diffs and passed their final reviews.
The coordinating researcher checked whole-file equivalence with
the reviewed draft and read every integration and navigation
difference, passing the final saved-file review.
