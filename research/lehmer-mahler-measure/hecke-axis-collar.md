# A Hecke quotient with axis zeros and a pole-free collar

**Supporting research (2026-11-30).** Starting from the
[compact ternary Salem curve](matrix-cusp-completion.md#a-compact-shimura-curve-retaining-the-salem-length),
a Hecke norm quotient has positive zero order on its Salem axis and
poles outside an explicit collar. This uses classical Borcherds and
Hecke constructions. The bounds retain the field, lattice and input
parameters; no uniform Salem gap or full Lehmer conclusion is claimed.

## Statement and global conventions

Let $`\alpha>1`$ be Salem of degree $`2d\ge4`$, with minimal polynomial
$`P`$. Put $`s=\alpha+\alpha^{-1}`$, $`F=\mathbb Q(s)`$, $`E=F(\alpha)`$,
and $`\iota(\alpha)=\alpha^{-1}`$. Use

```math
 V=E\oplus F,\qquad Q(x,u)=N_{E/F}(x)+(2-s)u^2,\qquad
 L=\mathcal O_E\oplus\mathcal O_F,
```

with the even trace form

```math
 B((x,u),(y,v))=\mathop{\rm Tr}_{E/\mathbb Q}(x\iota(y))
          +2\mathop{\rm Tr}_{F/\mathbb Q}((2-s)uv).
```

The primary signature of $`Q`$ is $`(1,2)`$; the others are positive
definite. Let $`H=\mathop{\rm Res}_{F/\mathbb Q}SO(Q)`$. Its compact
arithmetic curve is considered in the full, possibly disconnected form

```math
 X_K(\mathbb C)=H(\mathbb Q)^+\backslash
       (\mathcal D^+\times H(\mathbb A_f)/K),
```

where $`K`$ stabilizes $`\widehat L`$. The identity component is the
linked compact curve. The axis $`\mathcal A`$ is the positive
unit hyperbola in the primary $`E`$-plane. The lattice isometry
$`C(x,u)=(\alpha x,u)`$ translates it by $`\log\alpha`$.

Use the discriminant-invariant positive absolute Borcherds input from
the linked compact-curve construction. On each of the finitely many
components use that same input on the corresponding lattice in the
genus. The sections have the same weight and the prescribed complete
special-vector divisors. A common positive power clears their finite
characters; it does not replace $`C`$ by a power. Denote the resulting
section by $`\Psi`$. Since orthogonal weight one restricts to classical
weight two, $`\Psi`$ is an orbifold section of $`\omega_{X_K}^{\,k}`$,
with no remaining flat-character twist. This uses
$`SO^+(1,2)\cong PSL_2(\mathbb R)`$: the conic automorphy factor of
orthogonal weight one is the weight-two factor of a differential.

Its divisor is a positive finite sum of complete vector cycles with
relative norms $`m`$ in a finite set $`\mathcal S\subset F_{>0}`$.
It has a zero at the balanced axis point, from the normal $`(1,0)`$.
Choose a prime ideal $`\mathfrak q`$, of norm $`q`$, inert in $`E/F`$,
avoiding residue characteristic two, all lattice/coset bad primes, and
all numerator/denominator primes of the norms in $`\mathcal S`$.
Thus $`L_{\mathfrak q}`$ is unimodular and each $`m`$ is a local unit.
Such primes exist, since only finitely many inert primes are excluded.

Let $`p_1,p_2:X_{K,\mathfrak q}\to X_K`$ be the spherical Hecke
correspondence of degree $`q+1`$. Then

```math
 \mathcal{F}=\frac{\Psi^{q+1}}{N_{p_1}(p_2^*\Psi)}
 \tag{1}
```

is a meromorphic function on the full adelic curve whose restriction
to the identity component is nonconstant, using
the canonical orbifold identifications
$`p_2^*\omega_{X_K}\cong p_1^*\omega_{X_K}`$. Its divisor is

```math
 \mathop{\rm div}\mathcal{F}
   =(q+1)\mathop{\rm div}\Psi-T_{\mathfrak q}\mathop{\rm div}\Psi.
 \tag{2}
```

Every old axis zero has positive order in (2), and there are no axis
poles. The correspondence may move between connected components; all
those components are included in the norm. No principality of
$`\mathfrak q`$, nor a bounded component count, is assumed.

Suppose the old normals' $`u`$-coordinates lie in a fractional ideal
$`I\subset F`$, and $`\mathop{\rm Tr}_{F/\mathbb Q}m\le M`$ for all
$`m\in\mathcal S`$. Every pole in the identity component has distance
at least

```math
 \mathop{\rm arsinh}\!\left(
  \frac{N(I)}q\sqrt{|P(1)|}\left(\frac dM\right)^{d/2}\right)
 \tag{3}
```

from the entire projected Salem geodesic. Fractional ideal norms can
be less than one; writing $`I=\mathfrak a^{-1}`$ makes the denominator
in (3) equal to $`qN(\mathfrak a)`$.

For the actual trace-lattice theta-over-$`\Delta^d`$ input,

```math
 M=d,\qquad I=\bigl(2(2-s)\mathfrak d_F\bigr)^{-1},
 \qquad
 N(I)=\frac1{2^d|\mathop{\rm Disc}(F)|\,|P(1)|}.
```

Consequently the explicit collar is

```math
 \mathop{\rm dist}(\mathop{\rm poles}\mathcal{F},\mathcal A)
 \ge \mathop{\rm arsinh}
 \left(\frac1{q\,2^d|\mathop{\rm Disc}(F)|\sqrt{|P(1)|}}\right).
 \tag{4}
```

Here $`\mathfrak d_F`$ denotes the different ideal.

## Complete cycles, raw versus primitive, and the local identity

A cycle $`Z(m,\varphi)`$ sums all rational vectors $`v\in V(F)`$ with
$`Q(v)=m`$, weighted by a finite-adelic Schwartz function $`\varphi`$,
modulo $`H(\mathbb Q)`$. The positive primary line of $`v`$ defines its
CM point. Use a half-sum over $`v,-v`$, or equivalently sum over the
unordered pair, consistently throughout. Retain orbifold stabilizer
multiplicities. At the chosen prime

```math
 \varphi=\varphi^{(\mathfrak q)}
                   \otimes\mathbf{1}_{L_{\mathfrak q}}.
```

The Borcherds restriction decomposes into precisely these complete
cycles: split the absolute trace-norm condition by its finitely many
totally positive relative norms, keeping the coset function away from
$`\mathfrak q`$. It is not a selection of individual CM points or
ideal classes.

Write $`D_0=Z(m,\varphi)`$. Let $`D_1`$ replace the local characteristic
function by $`\mathbf{1}_{\mathfrak q^{-1}L_{\mathfrak q}}`$, with all other
local data unchanged. This is the raw nested cycle; $`D_1-D_0`$ is the
positive primitive new-denominator cycle. Put

```math
 \chi_m=\left(\frac{-\det(Q)m}{\mathfrak q}\right)\in\{-1,1\},
```

with determinant understood modulo squares. Then

```math
 T_{\mathfrak q}D_0=D_1+\chi_m D_0
             =(D_1-D_0)+(1+\chi_m)D_0.
 \tag{5}
```

Here is a direct multiplicity check. The $`q+1`$ neighboring
unimodular ternary lattices are parametrized by isotropic lines of
$`L_{\mathfrak q}/\mathfrak qL_{\mathfrak q}`$. For a vector $`v`$ of
unit norm $`m`$, the number of neighbors containing it is:

* $`1+\chi_m`$ when $`v\in L_{\mathfrak q}`$, since the possible lines
  are the isotropic lines in the nondegenerate binary space
  $`\bar v^\perp`$;
* one when $`v\in\mathfrak q^{-1}L_{\mathfrak q}\setminus L_{\mathfrak q}`$: the line generated by a uniformizer times $`v`$
  determines the unique neighbor;
* zero otherwise.

Thus on this norm shell,

```math
 T_{\mathfrak q}\mathbf{1}_{L_{\mathfrak q}}
 =\mathbf{1}_{\mathfrak q^{-1}L_{\mathfrak q}}
                  +\chi_m\mathbf{1}_{L_{\mathfrak q}},
```

proving (5) with the away-prime cosets and all multiplicities intact.
An individual split CM point can have horizontal neighbors in other
ideal classes. No individual-point eigenvector assertion is used.

For comparison with the classical conductor notation, [Disegni, *p-adic heights of Heegner points on Shimura curves*](https://disegni-daniel.perso.math.cnrs.fr/pr-ord.pdf), §6.1, printed
p.47, defines the ideal-indexed Hecke correspondence. Proposition
6.3.1(1–2), printed p.49, gives
$`T_{\mathfrak q}\eta=\eta_{\mathfrak q}+(1+\chi_m)\eta`$.
Its $`\eta_{\mathfrak q}`$ is primitive, unlike our nested $`D_1`$.
The local proof above gives the version with arbitrary fixed
away-prime coset conditions.

## Axis orders and pole distance

A normal $`v=(x,u)`$ meets the primary axis only when its primary
$`u`$-coordinate is zero. The embedding of $`F`$ is injective, so
$`u=0`$ in $`F`$. In the unramified inert quadratic extension at
$`\mathfrak q`$, a unit norm $`N(x)=m`$ forces $`x`$ to be a unit.
Consequently no new-denominator normal meets the axis, and
$`D_1|_{\mathcal A}=D_0|_{\mathcal A}`$, with multiplicities. Formula
(5) now gives

```math
 ((q+1)D_0-T_{\mathfrak q}D_0)|_{\mathcal A}
        =(q-\chi_m)D_0|_{\mathcal A}.
 \tag{6}
```

The original coefficients are nonnegative and the balanced zero is
present. Therefore (1) is nonconstant and has no poles on the axis.

Every pole lies on a new-denominator normal, with
$`Q(x,u)=m`$, $`u\ne0`$, and $`u\in\mathfrak q^{-1}I`$.
This last assertion follows from the Hecke lattice neighbors:
conditions at other places are unchanged, and a neighboring lattice
at $`\mathfrak q`$ is contained in $`\mathfrak q^{-1}L_{\mathfrak q}`$.
It is an assertion about the actual vector/coset supports.

In the curvature-minus-one positive hyperboloid, the perpendicular
distance satisfies

```math
 \sinh\rho=\sqrt{\frac{s_1-2}{m_1}}\,|u_1|.
```

At every other embedding,
$`(2-s_j)|u_j|^2\le m_j`$. Also
$`|N_{F/\mathbb Q}u|\ge q^{-1}N(I)`$. Multiplying gives

```math
 \sinh\rho\ge\frac{N(I)}q
   \sqrt{\frac{|N_{F/\mathbb Q}(2-s)|}{N_{F/\mathbb Q}m}}
 =\frac{N(I)}q\sqrt{\frac{|P(1)|}{N_{F/\mathbb Q}m}}.
 \tag{7}
```

AM–GM gives $`N(m)\le(M/d)^d`$. The pole set pulled back to the
primary domain is invariant under the original arithmetic group, so
(7) applies to every lift when taking the distance in the quotient.
This proves (3), including a multiply traversed or self-intersecting
projected axis.

Trace duality gives exactly

```math
 L^*=\mathfrak d_E^{-1}\oplus
       \bigl(2(2-s)\mathfrak d_F\bigr)^{-1}.
```

The existing theta input has negative absolute index at most $`d`$.
This establishes $`I,M`$ in (4); in particular the dual denominators
have not been replaced by integral-normal bounds.

## Algebraic and arithmetic scope

The same discriminant-invariant absolute input applies to each genus
lattice, so its divisor family is compatible with the adelic
Schwartz description. Constants chosen to normalize sections on
different connected components change (1) only by nonzero
componentwise constants, not (2), (6), or the collar. A common finite
power clearing characters multiplies all orders equally and leaves
the original Salem isometry unchanged.

The finite-order-character and adelic multiplicative-lift statements
can be read in [Bruinier–Yang, *CM values of automorphic Green functions on orthogonal groups over totally real fields*](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/shim-cm7b.pdf), Theorem 7.4(i–ii),
printed p.43; here apply the absolute ground-field-$`\mathbb Q`$
case to the trace lattice and then restrict. No relative harmonic
Whittaker input is asserted to be weakly holomorphic without checking
its cusp obstruction.

The orbifold correspondence becomes unramified after a common finite
level refinement. Its canonical-bundle norm gives (1), followed by
descent. On integral arithmetic models, however, the norm of the
Hodge bundle can have an additional vertical ideal/scalar
normalization. Disegni, Proposition 6.3.1(3) and proof, printed
pp.49–50, explicitly retains that term. We have neither bounded it nor
proved that values of (1) are arithmetic units. The construction does
not yet compare the divisor, collar, weight, or restriction height
uniformly with $`\log\alpha`$.

## Positive input supported on integral normals

The classical principal-part obstruction theorem also permits all
special-divisor normals in this construction to be integral. This
consequence does not bound the required pole depth or modular weight.

Let $`L`$ be an even integral lattice of signature $`(n,2)`$, $`n>2`$,
and let $`m_0>0`$ be an
integer represented by $`Q(v)=B(v,v)/2`$ on $`L`$. There exists a
weakly holomorphic input of weight $`1-n/2`$ for $`\rho_{L^-}`$,
where $`L^-=(L,-Q)`$, whose principal part is

```math
 c_{m_0}q^{-m_0}\mathbf{e}_0+
       \sum_{m\in S}c_mq^{-m}\mathbf{e}_0,\qquad
 c_{m_0}>0,\quad c_m\in\mathbb Z_{\ge0},\quad
 S\subset\{m_0+1,m_0+2,\ldots\}\ \text{finite}.
 \tag{8}
```

After multiplication by a positive integer its constant coefficient is an even
integer. The input is invariant under every discriminant
automorphism. Its Borcherds product is holomorphic, vanishes on
$`Z(m_0,0)`$, and all its special-divisor normals belong to $`L`$.

To prove this, use the rational structure of
$`S_{1+n/2}(\rho_L)`$, and let $`b_m`$ be the rational functional
extracting its $`\mathbf{e}_0q^m`$ coefficient. Work on the quotient by
cusp forms whose zero component vanishes identically. Any nonzero
real zero component $`g_0(q)=\sum_{m>0}a_mq^m`$ has infinitely many
positive and negative coefficients. Indeed modularity under $`S`$
and cusp decay imply that $`g_0`$, and every derivative with respect
to $`q`$, tend to zero as $`q\to1^-`$. If its coefficients were
eventually nonnegative, differentiating beyond the finite exceptional
head would leave a nonzero series with nonnegative coefficients.
It is positive at some $`q_0\in(0,1)`$ and nondecreasing thereafter,
contradicting that zero limit. A finite nonzero coefficient sequence
is also impossible by the same flatness. Apply the argument to
$`-g_0`$ for the other sign.

Thus every nonzero real linear functional on
$`U=\mathop{\rm span}_{\mathbb R}\{b_m:m>0\}`$ is strictly negative
on some $`b_m`$ with $`m>m_0`$. Compactness of the unit sphere in
$`U^*`$ supplies finitely many such $`b_m`$ whose convex hull has zero
in its interior. Their positive cone is $`U`$. In particular
$`-b_{m_0}`$ is a finite nonnegative rational combination of them;
rational coefficients may be chosen because this is a feasible
linear system with rational data. If $`U=0`$, no combination is
needed. Clearing denominators gives (8) orthogonal to every cusp
form, so the principal-part obstruction theorem gives the desired
input. It may be chosen rational by the rational structure theorem.

Negative weight implies that a holomorphic input is zero. The
principal part therefore determines this input uniquely.
Discriminant automorphisms fix $`\mathbf{e}_0`$, commute with the Weil
representation, and hence fix the input. Clearing remaining
rational denominators and the constant coefficient preserves (8).
For the assertion about all Fourier denominators, use the integral
basis of weakly holomorphic forms cited in Bruinier's proof of
Proposition 3.1: the rational input has finitely many rational basis
coordinates, so one integer clears all coefficients at once.
Nonnegative integral principal coefficients give a holomorphic
Borcherds product; only the zero discriminant component occurs in
its divisor.

The precise classical dependency is [Bruinier, *Borcherds products with prescribed divisor*](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/bpdiv.pdf), Proposition 3.2, printed pp.5–6,
together with the rational/integral coefficient structure used
immediately afterwards in the proof of Proposition 3.1. That
paper's Lemma 3.5 and Theorem 3.7 supply positive products more
generally, but do not explicitly impose the zero-component-only
support used here. A bounded source search did not locate this
exact support formulation; no priority claim is intended.

In the ternary Salem trace model take $`m_0=d`$, with the normal
$`(1,0)`$. The resulting section still has the explicit balanced-axis
zero and retains $`C`$ itself. For its maximum principal index $`M`$,
the Hecke collar construction can take $`I=\mathcal O_F`$, giving

```math
 \rho\ge\mathop{\rm arsinh}\!\left(
   q^{-1}\sqrt{|P(1)|}\left(\frac dM\right)^{d/2}\right).
```

The existence argument controls neither $`M`$, the coefficients,
the weight, nor the least usable inert prime. This removes the
dual-normal denominator from that construction, without giving a
uniform lower bound for the Salem length.

For the preceding Hecke and integral-normal sections, on 2026-11-30
the coordinating agent and an independent review agent checked the
saved proof and both navigation summaries. The independent
reviewer read the primary Disegni and Bruinier--Yang statements; the
coordinator read Disegni's relation and Bruinier's obstruction theorem.
Their reviews covered
complete-cycle multiplicities, adelic components and canonical-bundle
norms, axis positivity, the exact dual ideal and pole collar, and the
arithmetic normalization limits. A second independent agent checked
the integral-normal subsection and both summaries against Bruinier's
principal-part obstruction and integral coefficient structure; the
first review agent also checked that subsection in the final
repository file. The scoped Markdown and diff checks passed. No
numerical test, Lean verification, or uniform gap is claimed for this
symbolic supporting construction.

## Trace splitting removes the relative cusp obstruction

The following trace transfer applies the classical principal-part
obstruction to the actual absolute inputs above. It produces relative
weakly holomorphic Whittaker inputs, without equating individually
normalized CM values.

Let $`F`$ be totally real of degree $`d`$, with different
$`\mathfrak d_F`$. Let $`(V,Q)`$ be ternary over $`F`$, with signatures
$`(1,2),(3,0),\ldots,(3,0)`$. Let $`\Lambda`$ be an
$`\mathcal O_F`$-lattice satisfying $`Q(\Lambda)\subset\mathfrak d_F^{-1}`$,
in the even-lattice convention of Bruinier--Yang. Set

```math
Q_{\mathbb Q}=\mathop{\rm Tr}_{F/\mathbb Q}Q,\qquad
 \Lambda^\vee=\{x:B_F(x,\Lambda)\subset\mathfrak d_F^{-1}\},
 \qquad A=\Lambda^\vee/\Lambda.
```

Because $`\Lambda`$ is an $`\mathcal O_F`$-module, this $`\Lambda^\vee`$
is exactly its integral dual for
$`B_{\mathbb Q}=\mathop{\rm Tr}_{F/\mathbb Q}B_F`$. Thus the relative
and absolute finite Weil modules have the same basis $`\mathbf{e}_\mu`$,
$`\mu\in A`$. The relative quadratic value lies in
$`F/\mathfrak d_F^{-1}`$; its trace is the absolute value in
$`\mathbb Q/\mathbb Z`$.

Suppose an absolute weakly holomorphic form for
$`\overline{\rho_{\Lambda_{\mathbb Q}}}`$, of weight $`2-3d/2`$,
has principal part

```math
\mathcal{P}_{\mathbb Q}=\sum_{\mu\in A}\sum_{n>0}
                  c(n,\mu)e^{-2\pi i n\tau}\mathbf{e}_\mu.
```

Here $`n\in\mathbb Z+Q_{\mathbb Q}(\mu)`$, and only finitely many
coefficients are nonzero. Define the relative principal part

```math
\mathcal{P}_F=\sum_{\mu\in A}
  \sum_{\substack{m\in Q(\mu)+\mathfrak d_F^{-1}\\m\gg0}}
  c(\mathop{\rm Tr}_{F/\mathbb Q}m,\mu)
          e^{-2\pi i\mathop{\rm Tr}(m\boldsymbol\tau)}\mathbf{e}_\mu.
 \tag{D1}
```

Then $`\mathcal{P}_F`$ is a finite principal part for the relative
harmonic Whittaker space of weight

```math
k=(1/2,3/2,\ldots,3/2),
```

whose shadow space has parallel weight $`(3/2,\ldots,3/2)`$.
It is weakly holomorphic in the Bruinier--Yang sense:

```math
\xi(\mathcal{P}_F)=0.
 \tag{D2}
```

Integral, rational, nonnegative, or zero-component-only principal
coefficients are retained without division. A trace bound on the
absolute support remains the identical trace bound in (D1).

### Weil representation and the diagonal map

For $`\widetilde\gamma=(\gamma,\phi)\in Mp_2(\mathbb Z)`$, with
$`\phi(\tau)^2=c\tau+d`$, the diagonal lift is

```math
\Delta(\widetilde\gamma)=
 \left((\gamma,\ldots,\gamma),
                \prod_{j=1}^d\phi(\tau_j)\right).
```

It lands in the Hilbert metaplectic cover used by Bruinier--Yang,
where the square of the second coordinate is
$`N(c\boldsymbol\tau+d)`$. The group law is compatible with the
product of the square roots. For even $`d`$ this homomorphism kills
the central element $`(1,-1)`$; that is consistent with the absolute
rank $`3d`$, whose Weil representation is then nongenuine.

The relative representation restricted along $`\Delta`$ is precisely
the absolute trace-lattice representation. This follows directly
from the generator formulas in Bruinier, *Regularized theta lifts
for orthogonal groups over totally real fields*, (3.5)--(3.7):

```math
\rho(T_1)\mathbf{e}_\mu=e(Q_{\mathbb Q}(\mu))\mathbf{e}_\mu,\qquad
 \rho(S_\Delta)\mathbf{e}_\mu=
 \frac{e(-(3d-4)/8)}{\sqrt{|A|}}
 \sum_{\nu\in A}e(-B_{\mathbb Q}(\mu,\nu))\mathbf{e}_\nu.
 \tag{D3}
```

The sum of the real signatures is $`3d-4`$.
Choose the product branch for $`S_\Delta`$; changing the lift changes
both the Weil and weight factors consistently. The Hilbert central
element acts by $`(-1)^3`$, so the diagonal central element acts by
$`(-1)^{3d}`$, again exactly as the absolute representation.

For a Hilbert cusp form

```math
g\in S_{(3/2,\ldots,3/2),\rho_\Lambda},\qquad
 g(\boldsymbol\tau)=
 \sum_{\mu,m\gg0}b(m,\mu)e^{2\pi i\mathop{\rm Tr}(m\boldsymbol\tau)}
                         \mathbf{e}_\mu,
```

the diagonal restriction $`g_\Delta(\tau)=g(\tau,\ldots,\tau)`$
therefore belongs to

```math
S_{3d/2,\rho_{\Lambda_{\mathbb Q}}}.
```

Indeed the Hilbert factor is $`\phi_{\rm Hilbert}^{\,3}`$, which
on the diagonal becomes $`\phi^{3d}`$, the absolute weight-$`3d/2`$
factor. Its coefficient at $`q^n\mathbf{e}_\mu`$ is

```math
b_\Delta(n,\mu)=
  \sum_{\substack{m\gg0\\\mathop{\rm Tr}m=n}}b(m,\mu).
 \tag{D4}
```

The sum is finite: in each affine codifferent lattice, positive
vectors of fixed trace lie in a bounded simplex. There is no
constant term, and the diagonal Fourier series converges on the
upper half-plane. This proves cusp decay at infinity. Every rational
cusp is $`\gamma\infty`$ for some $`\gamma\in SL_2(\mathbb Z)`$;
(D3) then proves the same decay after its slash action. Thus no
cusp is lost in the diagonal restriction, including when its finite
Weil representation is regarded as scalar congruence-level data.
The diagonal restriction is allowed to be identically zero.

### Obstruction pairing

If the absolute support has $`n\le M`$, each term in (D1) has
$`m_j>0`$ and $`\sum m_j\le M`$; hence (D1) is finite. Using (D4),

```math
\sum_{\mu,m\gg0}
 c(\mathop{\rm Tr}m,\mu)b(m,\mu)
 =
 \sum_{\mu,n>0}c(n,\mu)b_\Delta(n,\mu)=0.
 \tag{D5}
```

The last equality is the ordinary principal-part obstruction,
because the absolute form is weakly holomorphic.

Bruinier--Yang (3.19)--(3.21) identifies the left side with the
Petersson pairing of $`g`$ and $`\xi(\mathcal{P}_F)`$. Nondegeneracy on
the cusp space gives (D2). Thus the central-derivative correction
$`L'(\xi(\mathcal{P}_F),W,0)`$ is zero for this specific family of
relative principal parts. This is not an inference from incoherence,
from a vanishing value $`L(g,W,0)`$, or merely from matching weights.

### Consequences and limits for the current construction

For the ternary Salem lattice in the Hecke note, the trace splitting
of the actual theta-over-$`\Delta^d`$ input, or of the new integral-
normal input, satisfies (D2). Its relative special divisor is the
restriction of the absolute special divisor, with the same
$`v,-v`$ convention. Therefore the relative multiplicative lift of
Bruinier--Yang Theorem 7.4 is available for this explicit divisor
on the corresponding $`GSpin`$ cover of the adjoint curve.
This does not assert that $`C`$ belongs to its chosen compact-level
arithmetic group, or replace $`C`$ by a power.

Finite $`F`$-linear finite-adelic orthogonal translates can be treated
on their translated
$`\mathcal O_F`$-lattices, and a finite sum of them on a common
$`\mathcal O_F`$-sublattice. To see that no modularity is lost in this
refinement, if $`\Lambda_0\subset\Lambda_1`$, the isotropic subgroup
$`\Lambda_1/\Lambda_0`$ gives the usual map

```math
\mathbf{e}_{\mu+\Lambda_1}\longmapsto
   \sum_{\nu\in\Lambda_1/\Lambda_0}\mathbf{e}_{\mu+\nu+\Lambda_0}.
```

It intertwines the finite Weil representations: this is immediate
for $`T_b`$, and for $`S`$ the character sum over the isotropic
subgroup gives its order and cancels the discriminant-size factor.
It preserves integral coefficients. Apply (D1)--(D5) to the refined
absolute weakly holomorphic form. Consequently finite Hecke norm
products and integer quotients also have relatively obstruction-free
principal parts. No uniform bound on the refinement index follows.

This establishes the missing cusp-obstruction condition. It does
not by itself identify the absolute and relative Green functions,
their componentwise constants, metrics, or arithmetic normalizations.
In particular an individual CM value cannot be copied from one
normalization to the other without that additional work. Disjointness
of the divisor and the CM cycle, required by Bruinier--Yang Theorem
7.2 / Corollary 7.5, also remains a separate condition.

The source conventions are [Bruinier–Yang, §§2–3 and §7.3](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/shim-cm7b.pdf):
the trace dual is on printed p.6, the metaplectic cover and finite
module on pp.8–9, the coefficient obstruction in (3.19)–(3.21)
on p.11, and the principal-part/lift conventions in (7.4) and
Theorems 7.2/7.4 on pp.40–43. The explicit generator formulas
are [Bruinier, (3.5)–(3.7), pp.11–12](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/shim9.pdf).
This is supporting use of those classical dependencies; it gives
no uniform coefficient, weight, or Salem-length bound.

On 2026-11-30 the coordinating agent and an independent review agent
checked the saved trace-splitting section and README summary. Both
checked the primary dual-lattice, metaplectic and coefficient-pairing
conventions. Their reviews covered parity, all rational cusps,
finite trace grouping, integral common-lattice refinement, and the
separate adjoint/GSpin and CM-normalization scopes. The scoped
Markdown and diff checks passed. This is a symbolic supporting
argument; no numerical test, Lean verification, or uniform gap is
claimed.

## Separating the paired CM cycle by two Hecke primes

The complete-cycle Hecke identity and trace splitting can remove
both the CM-intersection and relative cusp-correction conditions.
The construction below retains the original Salem axis when the
two specified CM fields differ. The arithmetic normalization and
uniform height estimate remain uncontrolled.

Keep the ternary Salem model

```math
F=\mathbb Q(s),\quad s=\alpha+\alpha^{-1},\quad
 E=F(\alpha),\quad V=E\oplus F,\quad
 Q(x,u)=N_{E/F}(x)+(2-s)u^2,
```

with $`\deg\alpha=2d\ge4`$. Work first on the full adjoint $`SO(Q)`$
curve of the Hecke note, so that the original isometry
$`C(x,u)=(\alpha x,u)`$ has its unchanged axis length $`\log\alpha`$.
Let $`\Psi`$ be the positive absolute Borcherds section already
constructed there, after a finite character-clearing power. Write
$`D=\mathop{\rm div}\Psi`$. Its relative norm support is a finite
totally positive set $`\mathcal S`$, with $`\mathop{\rm Tr}m\le M`$.
The normal $`a_0=(1,0)`$ gives a zero at the balanced axis point.

The two positive rational lines

```math
W_0=F(1,0),\qquad W_1=F(1+\alpha,0)
```

define complete CM cycles, denoted $`\mathcal Z_0,\mathcal Z_1`$.
Their quadratic CM fields are respectively

```math
K_0=F(\sqrt{-(s+2)}),\qquad K_1=F(i).
```

Indeed $`W_0^\perp`$ is diagonal with coefficients proportional to
$`(2-s)(s+2),2-s`$, while $`W_1^\perp`$ has basis
$`(1-\alpha,0),(0,1)`$, both of norm $`2-s`$.
The primary points are the centers of the half-turns $`J`$ and $`CJ`$;
their distance is $`(\log\alpha)/2`$.

Assume $`K_0\ne K_1`$, equivalently $`s+2\notin F^{\times2}`$.
Then there are two distinct good prime ideals $`\mathfrak q,\mathfrak r`$
such that the following weight-zero Hecke quotient is defined:

```math
\Psi_1=N_{T_{\mathfrak q}}\Psi,\qquad
 \mathcal F=
 \frac{\Psi_1^{\,r+1}}{N_{T_{\mathfrak r}}\Psi_1},
 \qquad q=N\mathfrak q,\quad r=N\mathfrak r.
 \tag{C1}
```

It has a positive zero at the balanced axis point, has no pole on the
axis, and its zero and pole divisors are both disjoint from the entire
CM cycle $`\mathcal Z_1`$. If the original normals have their second
coordinate in the fractional ideal $`I`$, its poles satisfy

```math
\rho\ge
 \mathop{\rm arsinh}\left(
 (qr)^{-1}N(I)\sqrt{|P(1)|}(d/M)^{d/2}
 \right)
 \tag{C2}
```

from the projected axis. The original $`C`$, not a power, still acts
on the adjoint curve.

The trace-split relative principal part for this quotient is weakly
holomorphic. Its corresponding relative lift has weight zero and is
eligible for Bruinier--Yang Corollary 7.5 on the complete CM cycle
$`\mathcal Z_1`$, after the usual finite character-clearing power.
The group and normalization qualifications are given below.

For the omitted equality case, use the classical square-root Salem
criterion of [Emery–Ratcliffe–Tschantz, Lemmas 7.4–7.5](https://arxiv.org/html/1506.03727v3#S7).
If $`t^2=s+2`$ in $`F`$, choose $`t>0`$ at the primary place and set
$`\beta=(1+\alpha)/t`$. Then $`\beta^2=\alpha`$,
$`\beta+\beta^{-1}=t`$, and $`\mathbb Q(\beta)=\mathbb Q(\alpha)`$.
The positive square root is an integral Salem unit of the same degree.
Iterating only while this square condition holds must terminate:
the distinct resulting Salem units have fixed degree and uniformly
bounded conjugates, so their monic integral minimal polynomials lie
in a finite set. A lower bound for the eventual nonsquare input
would therefore bound the original input as well. This changes the
Salem number; it does not make the original pair of CM fields distinct.

### Compatible prime characters

The extensions $`K_0/F`$ and $`K_1/F`$ are distinct quadratic CM
extensions. Their compositum is biquadratic, and its third quadratic
subfield $`F(\sqrt{s+2})`$ is totally real. The extension $`E/F`$ is
split at the primary real place and imaginary at every other real
place. Since $`d\ge2`$, it is neither CM nor totally real. Thus $`E`$
is none of the three quadratic subfields of $`K_0K_1`$.

Consequently the three quadratic characters are independent.
Chebotarev supplies infinitely many primes with

```math
\chi_E(\mathfrak q)=-1,\qquad
 \chi_{K_0}(\mathfrak q)=+1,\qquad
 \chi_{K_1}(\mathfrak q)=-1.
 \tag{C3}
```

Exclude residue characteristic two, all lattice/level/coset bad primes,
and the numerator and denominator primes of every $`m\in\mathcal S`$
and of $`s+2`$. Thus every relevant norm and $`Q(a_1)=s+2`$ is a
$`\mathfrak q`$-unit, and $`a_1=(1+\alpha,0)`$ is an integral local
normal of unit norm. No principal-prime hypothesis is used.

Choose $`\mathfrak r\ne\mathfrak q`$, inert in $`E/F`$, outside the
same finite set and outside all newly introduced bad primes.
There is no uniform bound on $`q`$ or $`r`$.

### Removing the whole CM cycle

At a good prime, the already proved complete-cycle identity is

```math
T_{\mathfrak q}D_0=(D_1-D_0)+(1+\chi_m(\mathfrak q))D_0,
 \tag{C4}
```

where $`D_1-D_0`$ is the primitive new-denominator shell:
its local vectors lie in $`\mathfrak q^{-1}L_{\mathfrak q}
\setminus L_{\mathfrak q}`$, with unchanged norm $`m`$.
The away-prime test function is arbitrary and remains unchanged.

At any point of the complete CM cycle attached to $`W_1`$, a rational
normal must lie in $`W_1`$. This follows already at the primary real
embedding: the normal line is the primary image of $`W_1`$, and
injectivity of that embedding makes its defining $`F`$-linear
equations hold over $`F`$. Thus the normal is $`t a_1`$, $`t\in F`$.
The CM torus fixes $`W_1`$ pointwise, so this description and the
following local test hold on the full adelic cycle, including its
ideal-class translates. They are not statements about a single CM
point being a Hecke eigenvector.

If $`Q(t a_1)=m`$, then

```math
t^2(s+2)=m.
```

Both sides' fixed factors are local units, hence $`t`$ is a
$`\mathfrak q`$-unit. It follows that $`t a_1`$ cannot lie in the
primitive shell. Also the orthogonal-plane quadratic character for
such a normal is exactly $`\chi_{K_1}`$; multiplication of a normal
by $`t`$ changes its norm by a square. By (C3), the horizontal
coefficient in (C4) is $`1+\chi_{K_1}(\mathfrak q)=0`$.
Therefore $`T_{\mathfrak q}D`$ is disjoint from all of
$`\mathcal Z_1`$.

The second Hecke operator acts at $`\mathfrak r`$, so it does not
alter this $`\mathfrak q`$-local vanishing. Hence
$`T_{\mathfrak r}T_{\mathfrak q}D`$ is also disjoint from
$`\mathcal Z_1`$. Both effective divisors used in the numerator and
denominator of (C1) are disjoint from that cycle. Using the same
prime a second time would not give this argument: it could return
the primitive shell to the old local lattice.

### The axis zero and collar

At an axis point, a rational normal has second coordinate $`u=0`$.
Inertness in $`E/F`$, together with the unit norm condition, excludes
new-denominator axis normals just as in the Hecke note. Therefore
$`T_{\mathfrak q}D`$ has nonnegative axis orders
$`(1+\chi_m(\mathfrak q))\mathop{\rm ord}D`$. The balanced
$`a_0`$-zero has character $`\chi_{K_0}(\mathfrak q)=1`$, so its
positive order is doubled. Not every other old axis zero must survive.

At the second prime, the quotient (C1) has axis orders

```math
(r-\chi_m(\mathfrak r))\mathop{\rm ord}(T_{\mathfrak q}D)>0
```

whenever the latter order is positive. Thus the balanced zero
survives and there are no axis poles. New possible poles have
second coordinate in $`\mathfrak q^{-1}\mathfrak r^{-1}I`$;
the trace norm support remains $`\mathcal S`$. The exact collar
argument in the Hecke note then gives (C2). For the integral-normal
input one may take $`I=\mathcal O_F`$, without changing $`M`$.

### Relative lift and the group convention

All translates used above are $`F`$-linear finite-adelic isometries.
Refine to a common $`\mathcal O_F`$-sublattice and sum the induced
absolute inputs. Their signed principal part corresponds exactly to
$`((r+1)-T_{\mathfrak r})T_{\mathfrak q}D`$.
The trace-diagonal lemma gives a relative principal part
$`\mathcal P`$ with $`\xi(\mathcal P)=0`$, retaining integral
coefficients and the same complete vector divisor.

Bruinier--Yang uses $`GSpin`$, whereas (C1) lives on the adjoint
$`SO`$ curve. Pull both the divisor and the absolute function (C1)
to a suitable compact $`GSpin`$-level cover. The relative
multiplicative lift has the same divisor, using consistent
$`v,-v`$ multiplicities. Its degree is zero on each compact
component. Since the automorphic line has positive degree,
the relative weight $`-B(\mathcal P)/2`$ is zero. After a common
positive power clears finite characters, the ratio of that lift
and the pulled-back absolute function is a nowhere vanishing
holomorphic function on each compact component, hence constant.

This recovers the original $`C`$-periodicity analytically on the
universal disc of the chosen component, as well as its axis zeros
and pole collar: it does not assume that $`C`$ lies in the chosen
compact-level $`GSpin`$ arithmetic group, and it does not replace
$`C`$ by a power. Constants can vary between components.

The local disjointness proof is unchanged on the $`GSpin`$ cover
and on the archimedean conjugate curves in the full
Bruinier--Yang CM formula. Thus Corollary 7.5 applies to the
canonically normalized relative lift at the complete CM cycle.
Its Rankin--Selberg cusp derivative is zero and its value is
finite and nonzero.

No equality of individually normalized absolute and relative
CM values is asserted. Bruinier--Yang's discussion after Corollary
7.5 and Corollary 7.6 explicitly retains componentwise constants
when passing from the analytically normalized lift to an
$`F`$-rational function. Nor does the construction bound the
weight, principal mass, auxiliary primes, arithmetic height, or
the original Salem length.

This uses the complete-cycle Hecke identity proved above and the
[Bruinier–Yang lift and CM-value formula, Theorem 7.4 and Corollary 7.5](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/shim-cm7b.pdf),
including the arithmetic-normalization qualifications following
Corollary 7.5 on printed pp.43–44. It is a supporting construction
toward the Salem case; it gives neither a uniform Salem gap nor a
reduction of the unrestricted complex-trace Lehmer case.

On 2026-11-30 the coordinating agent and an independent review agent
checked the saved paired-CM section and README summary. The independent
reviewer read the cited Bruinier–Yang and Emery–Ratcliffe–Tschantz
statements. Both reviews covered the compatible prime characters,
complete-cycle local vanishing, distinct-prime preservation, axis
orders and collar, classical square-root descent, and the GSpin
weight/constant comparison. The scoped Markdown and diff checks
passed. No numerical test, Lean verification, arithmetic-normalization
identity, or uniform gap is claimed.

## Positive input with prescribed good primes

The positive-component obstruction argument also permits selecting
the good Hecke primes before the modular input. This controls local
divisor support; it does not control principal depth or weight.

Let $`L=\mathcal O_E\oplus\mathcal O_F`$ be the ternary Salem lattice
with $`Q(L)\subset\mathcal O_F`$, and let $`\mathcal T`$ be any finite
set of odd good prime ideals. Put

```math
\mathfrak a=\prod_{\mathfrak p\in\mathcal T}\mathfrak p,\qquad
 \Lambda=\mathfrak a L.
```

The trace lattice of $`\Lambda`$ is even integral of the same rank and
signature as that of $`L`$. Let $`x_0\in L`$ have totally positive
norm, a unit at every prime in $`\mathcal T`$, and put

```math
n_0=\mathop{\rm Tr}_{F/\mathbb Q}Q(x_0),\qquad
 \mu=x_0+\Lambda\in L/\Lambda\subset\Lambda^\vee/\Lambda.
```

Here $`\mu`$ is isotropic for the absolute discriminant form, since
the original trace lattice $`L`$ is integral.

There is an absolute weakly holomorphic input of weight $`2-3d/2`$
whose principal part has positive integral coefficient at
$`q^{-n_0}(\mathbf e_\mu+\mathbf e_{-\mu})`$, nonnegative integral
coefficients only at these two components and indices $`n>n_0`$,
and no other principal coefficients. If $`\mu=-\mu`$, use the
single component instead. The proof is precisely the saved
positive-cone argument with the zero component replaced by the
symmetric component $`\mu,-\mu`$:

* A nonzero real cusp component has both coefficient signs beyond
  every cutoff. Its Fourier series has integer exponents because
  $`\mu`$ is isotropic. Under $`S`$ it is flat, with every derivative,
  at $`q\to1^-`$. Eventual one-sided coefficients contradict that
  after differentiating past the finite head.
* The finite-dimensional cusp coefficient functionals therefore
  positively span their real span after every cutoff. The rational
  cusp structure gives a finite rational nonnegative combination
  annihilating the prescribed coefficient functional.
* Clear denominators, apply the ordinary principal-part obstruction,
  and then clear all Fourier denominators using finite rational
  coordinates in an integral basis, exactly as in the saved proof.

Every divisor normal $`x`$ of this input lies in
$`\pm x_0+\mathfrak a L`$. Consequently

```math
Q(x)\equiv Q(x_0)\pmod{\mathfrak p}
 \qquad(\mathfrak p\in\mathcal T),
```

so its relative norm is a local unit at all selected primes,
regardless of how large the later principal indices are. Empty
relative norm shells make no contribution.

Let $`K`$ be the original full finite-adelic $`F`$-linear stabilizer
of $`L`$. It stabilizes $`\Lambda`$ and acts through a finite group
on $`\Lambda^\vee/\Lambda`$. Take the unnormalized finite sum of the translates of the input
by the finite image of $`K`$. These are discriminant-form
automorphisms, so they commute
with the absolute Weil representation and preserve weak holomorphy.
The sum retains integral nonnegative principal coefficients and
the prescribed $`x_0`$-divisor. Its local support still consists
only of integral normals of unit norm at every prime in
$`\mathcal T`$.

This invariant sum has the local standardness needed for the previously
proved Hecke identity. At an odd good $`\mathfrak p`$, the compact
group $`SO(L_{\mathfrak p})`$ acts transitively on residue vectors
of any fixed nonzero norm. Indeed the orthogonal group over the
residue field is transitive by Witt extension; a determinant-minus
isometry can be corrected in the orthogonal complement of the
target vector. Smoothness lifts the resulting special orthogonal
isometry to the local stabilizer. Hence on each fixed supported
norm shell $`Q=m`$, the summed local Schwartz coefficient is a
scalar multiple of $`1_{L_{\mathfrak p}}`$. It is zero on all
nonunit norm shells. The scalar can depend on $`m`$, which causes
no problem because the raw-cycle Hecke identity is applied at
fixed norm.

Thus the primes may be prescribed before the positive product,
while retaining the degree-$`N\mathfrak p+1`$ neighbor identity.
The finite-adelic $`K`$-invariance also retains the original
integral isometry $`C`$; finite character-clearing and, if needed,
descent from the discriminant-kernel level use powers of the
section rather than powers of $`C`$.

For example, in the two-prime paired-CM construction one can choose
both primes first with its stated character conditions and take
$`x_0=(1,0)`$. All later principal indices remain locally admissible.
For a separate two-cycle variant, assume the paired CM fields are
distinct and choose $`\mathfrak q`$ inert in $`E,K_0,K_1`$, using
the already checked independent-character argument. Then $`s+2`$
is a local square. Choose $`x\in\mathcal O_E`$ with totally positive
norm that is a nonsquare unit at $`\mathfrak q`$, and a unit at a
second chosen good prime $`\mathfrak r`$, inert in $`E`$. Such
residues exist because the unramified inert norm map on residue-field
units is onto; the Chinese remainder theorem realizes them, and
adding a sufficiently large positive integer in the chosen ideals
makes both primary real embeddings positive. Put $`x_0=(x,0)`$.

Every divisor normal in the resulting positive product has a
nonsquare unit norm at $`\mathfrak q`$, whereas the two CM normal
lines have norms $`t^2`$ and $`(s+2)t^2`$, locally squares. Hence
the divisor is already disjoint from both complete CM cycles.
There is no first $`\mathfrak q`$-Hecke norm. A weight-zero quotient
at the distinct $`\mathfrak r`$ preserves this local exclusion and
retains a positive zero at the axis point belonging to $`x_0`$.
Its only new denominator is at $`\mathfrak r`$, so the integral-normal
collar uses $`r^{-1}`$, not $`(qr)^{-1}`$. No cancellation of
componentwise arithmetic normalization constants, or uniform height
conclusion, is included here.

The modular dependencies are the same principal-part obstruction and
integral coefficient structure cited in the
[integral-normal construction](#positive-input-supported-on-integral-normals).
No uniform coefficient, prime, depth, or height bound is obtained.

**Written review (2026-11-30).** The coordinating reviewer and an
independent mathematical reviewer checked this saved prescribed-prime
section and its README summary. Both reviews passed the symmetric-component
input, finite unnormalized sum, unit-shell standardness, retention of
$`C`$, and the nonsquare-support two-cycle variant with its single-prime
denominator. The supporting modular sources were checked in the preceding
construction and in the independent review. This is a symbolic written
proof; no numerical test or Lean verification is claimed.
