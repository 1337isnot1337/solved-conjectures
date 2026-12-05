# Closed one-form periods on the actual Salem axis

**Partial research (2026-12-01).** Closedness gives an exact physical
$`L^2`$ period inequality on a hyperbolic cyclic tube, including
rotational holonomy. The actual odd KM source has the required
compact-cycle adjunction. The [actual KM norm continuation](km-one-form-norm-and-period-bound.md)
supplies its geometric operator bound and removes the scalar modular
index through the full finite Weil orbit. The physical quotient volume
and actual tube-overlap multiplicity remain in the period estimate.

The proof retains the finite source fixer, axis reversal and physical
quotient volume. No fixed-dimensional Margulis constant is used in
varying dimension, and no uniformly embedded radius is asserted.

## 1. The cyclic tube with rotational holonomy

Let $`N\ge2`$, and let $`g`$ be a loxodromic isometry of real
hyperbolic $`N`$-space with translation length $`\ell>0`$ and normal
holonomy $`R_0\in O(N-1)`$. Choose a unit-speed axis coordinate
$`s`$, radial distance $`r`$, and normal direction
$`u\in S^{N-2}`$. The hyperboloid parametrization
```math
 (\cosh r\cosh s,\ \cosh r\sinh s,\ \sinh r\,u)
```
has metric
```math
 dr^2+\cosh^2r\,ds^2+\sinh^2r\,du^2.
 \tag{TU1}
```
The radius-$`R`$ cyclic tube is the quotient under
```math
 (s,r,u)\sim(s+\ell,r,R_0u),\qquad 0\le r\lt R.
```

Let $`\omega`$ be a smooth complex closed one-form on the tube,
smooth at its core, and let $`P`$ be its oriented core integral.
Put $`a(s,r,u)=\omega(\partial_s)`$. Give the normal sphere physical
measure $`d\Omega`$ of total mass $`\sigma_{N-2}`$, and set
```math
 I(r)=\int_0^\ell\int_{S^{N-2}}a(s,r,u)\,d\Omega\,ds.
```
Closedness gives
$`\partial_ra=\partial_s\omega(\partial_r)`$. Integration in $`s`$
gives a difference of endpoint radial coefficients. Their sphere
integrals agree because the gluing is orthogonal. Hence $`I'(r)=0`$.
At $`r=0`$ the axis tangent is independent of $`u`$, so
```math
 I(r)=\sigma_{N-2}P.
 \tag{TU2}
```
Physical sphere measure is also invariant under orientation-reversing
normal holonomy. For $`N=2`$, the sphere $`S^0`$ has two points and
mass two, so the same argument applies.

Cauchy--Schwarz on $`[0,\ell]\times S^{N-2}`$ gives
```math
 \int_0^\ell\int_{S^{N-2}}|a|^2\,d\Omega\,ds
                     \ge\frac{\sigma_{N-2}|P|^2}{\ell}.
```
The pointwise squared norm is at least $`|a|^2/\cosh^2r`$.
Using the volume element from TU1 proves
```math
 \boxed{\quad
 \|\omega\|_{\rm tube,phys}^2
       \ge\frac{A_N(R)}{\ell}|P|^2,\qquad
 A_N(R)=\sigma_{N-2}\int_0^R
                  \frac{\sinh^{N-2}r}{\cosh r}\,dr.
 \quad}
 \tag{TU3}
```
The constant is sharp on the cyclic tube:
$`\omega=(P/\ell)\,ds`$ gives equality. No derivative norm or
global harmonic representative is required.

## 2. Actual quotient multiplicity

Let $`\Gamma`$ be a discrete group containing $`g`$, and let
$`X=\Gamma\backslash\mathbb H^N`$. Suppose the map from the cyclic
tube into $`X`$ has almost-everywhere multiplicity at most $`M_R`$.
This includes winding multiplicity, finite pointwise axis stabilizers
and intersections with other translated tubes. Pulling back a scalar
$`\Gamma`$-invariant closed form and integrating with multiplicity gives
```math
 \left|\frac P\ell\right|^2
 \le\frac{M_R}{\ell A_N(R)}
                    \|\omega\|_{X,\mathrm{phys}}^2.
 \tag{TU4}
```

For a fixed discrete group and finite $`R`$, this multiplicity is
finite. The closure of one tube fundamental segment is compact in
hyperbolic space, and proper discontinuity leaves only finitely many
translates meeting it. This qualitative argument supplies no uniform
arithmetic estimate for $`M_R`$.
An embedded cyclic tube has $`M_R=1`$; a finite degree-$`w`$ map to
an embedded orbifold tube has $`M_R=w`$. Neither value is asserted for
the actual Salem quotient.

For probability ambient norm, the right side of TU4 must be multiplied
by $`\mathop{\mathrm{vol}}_{\rm phys}X`$. If an element of $`\Gamma`$
reverses the oriented core, every invariant scalar closed form has
zero period there. A nonzero period therefore requires its actual
source fixer, or a specified local coefficient system, to prevent this
cancellation.

## 3. The rational axis stabilizer on the irreducible Salem space

Let $`E=\mathbb Q(\beta)`$ have degree $`2d`$, with
$`\iota(\beta)=\beta^{-1}`$ and $`\beta`$ a positive Salem unit.
For the intended source $`\alpha=\beta^k`$ generates $`E`$, which
already implies $`\mathbb Q(\beta)=E`$. Put $`F=E^\iota`$.
On $`V=E`$ take a rational trace form
```math
 Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(c\,x\iota(x))
 \quad(c\in F^\times)
```
of signature $`(2d-1,1)`$, as in the actual source. Multiplication
$`C=m_\beta`$ is a rational isometry; let $`W`$ be its primary
Lorentz plane.

Suppose a rational isometry $`a`$ preserves the chosen time component
and the oriented axis. Its restriction to $`W`$ is a boost, so it
commutes with $`C`$ there. The rational matrix $`aC-Ca`$ therefore
kills a primary $`\beta`$-eigenvector. The irreducible characteristic
polynomial of $`C`$ is separable, and the Galois conjugates of this
eigenvector span $`V`$ over a splitting field. Applying those
conjugations gives $`aC=Ca`$ on all of $`V`$.

The rational centralizer of multiplication by $`\beta`$ is
multiplication by $`E`$. Thus $`a=m_b`$ for $`b\in E^\times`$.
The isometry condition and the nondegenerate trace pairing imply
$`b\iota(b)=1`$. Preservation of the time component makes its primary
embedding positive.
If $`a`$ fixes the axis pointwise, that embedding of $`b`$ is one.
An embedding is injective, so $`b=1`$.
Hence the effective orientation-preserving rational axis stabilizer
has no nontrivial pointwise rotational kernel.
Intersections with other translates of the axis are not excluded.

If $`a`$ preserves the time component and reverses the axis, its
restriction to $`W`$ conjugates $`C`$ to $`C^{-1}`$.
The same Galois argument gives $`aC=C^{-1}a`$ on $`V`$, hence
$`a=m_b\iota`$ with $`b\iota(b)=1`$.
Membership in the actual finite source fixer remains a separate
condition. Adding a positive auxiliary space permits a separate
pointwise stabilizer on that space; this argument does not remove it.

## 4. The actual pairing and conditional geometric norm

Let $`h`$ be the [principal odd KM cusp form](odd-twisted-km-period.md),
of weight $`d`$, with coefficient $`2/L_*`$ at $`q^d`$.
Use its physical Petersson norm on the same actual modular quotient
as the source space. The
[compact-cycle adjunction](km-compact-cycle-adjunction.md#4-lifts-and-compact-cycle-pairing)
proves, for every cusp source $`f`$ in that space,
```math
 |\langle h,f\rangle_{\Gamma_{\rm mod},\mathrm{phys}}|
   =\frac1{L_*}
           \left|\int_\gamma\Omega_E(f)\right|.
 \tag{TU5}
```
Here $`\gamma`$ is parametrized for length $`L_*`$, including any
winding in the selected quotient, and $`\Omega_E(f)`$ is the scalar
closed one-form at its actual finite fixer. With first-slot-linear
Petersson product, the antilinear lift gives the pairing in TU5
without conjugation; the usual linear lift gives its complex
conjugate. Absolute values make the displayed statement the same.

Suppose the source-matched physical geometric operator bound is
```math
 \|\Omega_E(f)\|_{X,\mathrm{phys}}^2
       \le C_{\rm KM}\|f\|_{\Gamma_{\rm mod},\mathrm{phys}}^2.
 \tag{TU6}
```
The [source-matched KM calculation](km-one-form-norm-and-period-bound.md#3-convergent-doubling-for-this-actual-one-form-source)
supplies this norm input, with the physical quotient volume retained.
Its full-vector refinement removes the scalar modular index.
Applying TU4 and Hilbert-space duality gives
```math
 \|h\|_{\Gamma_{\rm mod},\mathrm{phys}}^2
       \le\frac{M_R C_{\rm KM}}{L_* A_{2d-1}(R)}.
 \tag{TU7}
```
Any use of a probability geometric norm in TU6 must first insert
the physical volume of $`X`$.

## 5. The band estimate and exact period target

For completeness, the needed band and overlap estimates are proved
here. Put
```math
 a=\frac1{8\pi},\qquad b=\frac1{2\pi},\qquad
 \mathcal B=[0,1)\times[a,b],\qquad
 \mathcal B_d(h)=\int_a^b\int_0^1|h(u+iv)|^2v^{d-2}\,du\,dv.
```
The actual CT source has integral support, so $`h(\tau+1)=h(\tau)`$.
Its Fourier series converges uniformly on the closed band. Parseval
and its leading coefficient therefore give
```math
 \mathcal B_d(h)
 \ge\frac4{L_*^2}J_d,\qquad
 J_d=\int_a^b v^{d-2}e^{-4\pi dv}\,dv
 =\frac{\Gamma(d-1,d/2)-\Gamma(d-1,2d)}
             {(4\pi d)^{d-1}}.
 \tag{TU9}
```
Here $`\Gamma(s,x)=\int_x^\infty t^{s-1}e^{-t}\,dt`$.
No estimate of the other Fourier coefficients is used.

For every weight-$`d`$ form with unitary multiplier on a subgroup
$`\Gamma_{\rm mod}\subset SL_2(\mathbb Z)`$,
```math
 \mathcal B_d(h)\le255\|h\|_{\Gamma_{\rm mod},\mathrm{phys}}^2.
 \tag{TU10}
```
To prove this, take $`z=x+iy\in\mathcal B`$ and an integral matrix
$`\gamma`$ with $`\gamma z\in\mathcal B`$. If its lower row is
$`(c,e)`$, then
```math
 |cz+e|^2=\frac{y}{\mathop{\mathrm{Im}}(\gamma z)}
                   \le\frac ya,\qquad
 |c|\le\frac1{\sqrt{ay}}\le8\pi,\qquad |cx+e|\le2.
```
There are at most 51 integer choices for $`c`$ and five for $`e`$
for each $`c`$. For a primitive lower row, all possible upper rows
differ by an integral translation of the image; at most one image
lies in the half-open width-one interval, apart from null boundaries.
The central identification only lowers this bound. Thus there are at
most $`255`$ orbit representatives in the band. Integrating the
invariant density $`|h|^2y^d\,d\mu`$ with that multiplicity proves
TU10. The physical target norm retains its actual finite level.

Combining TU7, TU9 and TU10 gives
```math
 \boxed{\qquad
 L_*\ge
       \frac{4J_d A_{2d-1}(R)}{255M_R C_{\rm KM}}.
 \qquad}
 \tag{TU8}
```
The function $`\log v-4\pi v`$ has its unique maximum
$`-\log(4\pi)-1`$ at $`v=1/(4\pi)`$ inside the band.
Writing the integrand as $`v^{-2}e^{d(\log v-4\pi v)}`$,
the maximum bounds it above, and any fixed neighborhood of the
maximum supplies a lower exponential bound. Hence
```math
 \lim_{d\to\infty}J_d^{1/d}=\frac1{4\pi e},\qquad
 \sigma_{2d-3}=\frac{2\pi^{d-1}}{\Gamma(d-1)}.
```
The sphere factor and radial integral in $`A_{2d-1}(R)`$ remain
explicit. TU8 alone gives no degree-independent positive lower
bound. The [explicit vector period inequality](km-one-form-norm-and-period-bound.md#7-the-period-bound-with-no-scalar-modular-index)
evaluates the one-form norm and cancels its gamma and sphere factors;
the physical quotient volume and tube overlap still require
quantitative control.

If the positive-auxiliary adjunction is used, its source norm and
all auxiliary stabilizer, curve-restriction and overlap costs must
also be retained. The actual KM source here is Salem-only;
no all-reciprocal compact one-cycle construction is asserted.

## Written-proof review

The coordinating researcher wrote the cyclic-tube, rational
centralizer and conditional duality proof. The tensor and three-flow
researchers independently read the complete TU1--TU8 draft and
passed its mathematical review. The band Fourier and overlap
arguments included here are the exact independently reviewed BD3--BD5
and DS10 arguments, now written in full so there is no off-repository
dependency. The actual source adjunction is proved in the linked KD
note. No external Margulis-tube theorem or uniform operator estimate
is imported. The coordinating researcher then read the complete saved proof and both
navigation changes and passed the final saved-file and navigation review.
No numerical tests or Lean verification are claimed.
