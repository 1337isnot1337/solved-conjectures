# Auxiliary-label cancellation isolates one integral norm shell

**Supporting construction (2026-11-30).** The classical full
principal-part obstruction theorem can move every unwanted polar
coefficient into nonzero auxiliary discriminant components. Thin
transverse chains exclude all physical normals in those components.
The resulting normalized period is exactly a finite count of integral
original-field vectors of norm $`d`$; neither genus coefficients nor
partition coefficients occur. The correction depth and the remaining
integral-shell count are not uniformly bounded.

## Minimal even-index padding and the prescribed slice

Keep the [full reciprocal setup](rankin-cohen-auxiliary.md#the-full-reciprocal-lattice-and-the-direct-input): $`P`$ is a
monic irreducible reciprocal algebraic-unit polynomial of degree
$`2d\ge4`$ with $`M(P)>1`$, $`E=\mathbb Q(\alpha)`$,
$`F=\mathbb Q(\alpha+\alpha^{-1})`$, and $`\iota`$ is reciprocal
inversion. Put

```math
 L_E=O_E,\qquad Q_E(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota x),
 \qquad \mathop{\mathrm{sig}}L_E=(p,q)=(2d-q,q).
```

Here $`1\le q\le d`$ and $`p\ge2`$. Choose $`k=1`$ when $`q`$
is odd and $`k=2`$ when $`q`$ is even, and put

```math
 L=L_E\oplus\langle-2\rangle^k,
 \quad Q(x,v)=Q_E(x)-\|v\|^2,
 \quad q'=q+k\in2\mathbb Z,
 \quad w=2-d-k/2<0.
 \tag{S1}
```

Write $`A_E=L_E^\vee/L_E`$ and $`A_U=(\mathbb Z/2\mathbb Z)^k`$
for the discriminant modules of the original and negative auxiliary
lattices. The input representation is $`\rho_{L^-}`$; its dual is
$`\rho_L`$. The central law in this weight is symmetric because
$`q'`$ is even. Thus the polar monomial $`q^{-d}\mathbf e_{(0,0)}`$
is admissible.

There is a weakly holomorphic input $`f`$ of weight $`w`$ for
$`\rho_{L^-}`$ with integral Fourier coefficients and some integer
$`c>0`$ such that

```math
 f_{\mu,0}(n)=c\,\mathbf1_{\mu=0,\ n=-d}\quad(n\le0),
 \qquad f_{\mu,\eta}(0)=0\quad\text{for all }\mu,\eta.
 \tag{S2}
```

All further negative-index coefficients lie in $`\eta\ne0`$; they
can be signed. The input can be chosen invariant under $`O(A_E)`$
acting on the first factor, so it is invariant under the action of
the original $`C=(\alpha,I_k)`$. Its characteristic polynomial
remains $`P(z)(z-1)^k`$. This obtains modular-input invariance under
$`C`$ itself.

## Full obstruction space and the nonzero-label tail

Use the holomorphic obstruction space

```math
 V=M_{2-w}(\rho_L),\qquad \kappa=2-w=d+k/2>0.
```

For every cutoff $`B`$, the positive coefficient functionals
$`b_{\mu,\eta}(n)`$, with $`\eta\ne0`$ and admissible $`n>B`$,
span $`V^*`$. Here coefficients and functionals are restricted to
the symmetric central-law subspace, so paired labels are interpreted
accordingly.

To prove spanning, suppose $`G\in V`$ is annihilated by all of
these functionals. Every nonzero-auxiliary component
$`G_{\mu,\eta}`$ is then a finite $`q`$-polynomial, with exponents
in a fixed $`N^{-1}\mathbb Z`$. In particular $`G_{\mu,\eta}(iy)`$
is real-analytic in $`y`$ at $`y=0`$ and bounded there. The
$`S`$-transformation and holomorphy of $`G`$ at infinity give,
componentwise,

```math
 G_{\mu,\eta}(iy)
  =y^{-\kappa}a_{\mu,\eta}
       +O\bigl(y^{-\kappa}e^{-c_0/y}\bigr)
       \qquad(y\downarrow0),
 \tag{S3}
```

where fixed unit complex phases have been absorbed into $`a`$
and $`c_0>0`$ is the smallest positive allowable Fourier increment.
Boundedness forces $`a_{\mu,\eta}=0`$ since $`\kappa>0`$. The
finite exponential polynomial is consequently flat at $`y=0`$,
hence identically zero. This argument includes holomorphic forms
with nonzero constant term: boundedness removes the possible
Eisenstein constant before flatness is used.

Therefore $`G=H\otimes\mathbf e_0`$ is supported entirely in
auxiliary label $`0`$. But the auxiliary Weil $`S`$-matrix sends
$`\mathbf e_0`$ to a nonzero scalar times
$`\sum_{\eta\in A_U}\mathbf e_\eta`$. The tensor-product $`S`$-law
then implies $`H=0`$, since $`|A_U|>1`$. Thus $`G=0`$, proving
spanning. Finite dimensionality reduces the spanning family to a
finite subfamily, even after any chosen cutoff $`B`$.

The exact classical source for the obstruction is
[Borcherds, The Gross–Kohnen–Zagier theorem in higher dimensions](https://math.berkeley.edu/~reb/papers/gkz/gkz.pdf),
corrected author version dated March 4, 2000, Section 3, pp.4–5,
Theorem 3.1. Its definition $`\mathrm{Sing}=\mathrm{Laur}/(q\mathrm{PowSer})`$
includes constants;
the dual obstruction is the full holomorphic space, not only its
cusp subspace. The theorem applies to finite-image metaplectic
representations and half-integral weights. The tensor-product Weil
S-matrix is the generator formula in Section 2 of that same source.

## Rational construction, all denominators, and invariance

The rational structure of $`V`$ makes all its coefficient
functionals rational. Express minus the coefficient functional at
$`(d,0,0)`$ as a finite rational linear combination of the
nonzero-auxiliary functionals just proved to span. Use the
coefficients of this combination as polar coefficients at the
corresponding negative indices, together with
$`q^{-d}\mathbf e_{(0,0)}`$, and prescribe the entire constant vector
to be zero. Symmetrize paired labels if necessary. The resulting
finite nonpositive part annihilates $`V`$, so Borcherds's
Theorem 3.1 produces a weakly holomorphic $`f_0`$ with exactly this
nonpositive part.

For precision about rationality and common denominators, use
McGraw's integral-basis theorem for holomorphic Weil modular forms,
as also explicitly used in
[Bruinier, Borcherds products with prescribed divisor, proof of
Proposition 3.1, printed p.6](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/bpdiv.pdf).
Choose an integer $`H`$ large enough that $`\Delta^H f_0`$ is
holomorphic. Multiplication by $`\Delta^{-H}`$, whose Fourier
coefficients are integral, gives an integral-coefficient basis for
the finite pole-bounded input space. Prescribing its finitely many
coefficients at indices $`\le0`$ is a consistent linear system with
rational entries,
so it has a rational solution in this basis. Its finitely many
rational basis coordinates have a common denominator. Thus one
positive integer clears every Fourier coefficient, not just the
principal part. This also explains the rational structure used for $`V`$.

Before final denominator clearing, take the unnormalized finite sum
of this input over $`O(A_E)`$, acting trivially on $`A_U`$. It preserves the
vanishing conditions (S2), keeps all corrections outside auxiliary
label $`0`$, and gives a positive leading coefficient $`|O(A_E)|`$.
The final cleared input has leading coefficient $`c>0`$ and is
invariant under $`O(A_E)`$. This separate sum preserves the two
factors; the full $`O(A_L)`$ could mix them. The arithmetic
stabilizer of the input has finite index and contains $`C`$. Negative weight also
makes an input with a prescribed full principal part unique.

## Thin chains remove every correction

Let $`H\ge d`$ be an integer bounding the actual polar depth of
$`f`$, so all contributing positive cycle normals have norm at most
$`H`$. Set $`u=f/c`$. The weakly holomorphic input and zero constant vector give
the classical Bruinier–Funke identity

```math
 d[\Phi(u,\psi)]+\delta_{Z(u)}=0.
 \tag{S4}
```

This uses the [classical current and excision conventions](higher-index-linking.md#the-classical-current-and-transverse-chains).
The negative index $`q'`$ is even. If $`C`$ reverses its orientation,
use $`C^\varepsilon`$ with $`\varepsilon=2`$; otherwise
$`\varepsilon=1`$. The Cartan parameter period is
$`\mathcal L=\varepsilon\log M(P)`$. This orientation quotient is
explicit and does not identify $`M(P)`$ with the measure of a power.

At a Cartan point $`Z=Z_E\perp Z_U`$, for a positive unit direction
$`a\in Z^\perp`$, use the projective ellipsoid

```math
 \Omega_H(t,a)=\left\{[a+z]:
       \frac{\|z_E\|^2}{r^2}
       +\frac{\|z_U\|^2}{s_H^2}\le1\right\},
 \qquad r=\frac12,
 \qquad s_H=\frac{\sqrt{1-r^2}}{4\sqrt H}.
 \tag{S5}
```

Norms on negative spaces use $`-B/2`$. As in
[(A2)](anisotropic-linking.md#excluding-all-physical-nonzero-auxiliary-coordinates),
a transverse intersection by $`b=(x,v)`$ with $`0<Q(b)\le H`$
has projected positive coordinate $`\xi`$ satisfying
$`|\xi|^2\le H/(1-r^2)`$. If $`v\ne0`$, then
$`v\in\tfrac12\mathbb Z^k`$ gives $`\|v\|\ge1/2`$, forcing

```math
 \|z_U\|\ge\frac{\sqrt{1-r^2}}{2\sqrt H}=2s_H,
```

which contradicts (S5). A contained cycle with $`v\ne0`$ is
impossible as well. Every remaining physical normal has $`v=0`$. By (S2), the only
such contributing normals are exactly

```math
 x\in O_E,\qquad Q_E(x)=d,
 \tag{S6}
```

and every oriented vector has normalized coefficient $`1`$. This removes
both the nonzero original discriminant components and every other
original norm index. Positive same-label physical auxiliary
translates are also excluded; label $`0`$ alone is not being confused
with physical coordinate $`0`$.

Even-index orientation gives nonnegative transverse intersections.
The compact-family, null-sphere-boundary, excision and bounded-count
[averaging proof](anisotropic-linking.md#well-defined-averaged-periods-and-the-balanced-lower-bound)
applies with $`H`$ in the thin width. It uses finite local cycle
counts, not an absolute integral of the singular form. Arbitrarily
large $`H`$ leaves the longitudinal radius $`r`$ unchanged.

## Exact integral-shell period and the surviving lower bound

Let $`H_p(v)`$ denote the absolute-coordinate spherical tail from
[(A6)](anisotropic-linking.md#an-exact-finite-counting-interface), and
put $`R_t(x)=-Q_E(x_{Z_E})`$. The normalized period is now exactly

```math
 \mathcal B_{\rm shell}
 =-\mathbb E_{t,a}\int_{\partial\Omega_H(t,a)}\Phi(u,\psi)
 =\frac1{2\mathcal L}\int_0^{\mathcal L}
       \sum_{\substack{x\in O_E\\Q_E(x)=d}}
       H_p\left(\sqrt{\frac{R_t(x)}{r^2(d+R_t(x))}}\right)dt.
 \tag{S7}
```

The oriented-vector half-sum is retained. This is a uniformly finite
sum on the compact period: a nonzero probability forces
$`Q_{Z_E}(x)<5d/3`$. All balanced translates
$`C^{\varepsilon j}1`$ belong to (S6), with coefficient $`1`$. Their translated windows therefore give

```math
 \mathcal B_{\rm shell}
 \ge\frac{\mathop{\mathrm{artanh}}(r/\sqrt{2p})}
              {6\varepsilon\log M(P)}
 \ge\frac1{48\sqrt d\,\log M(P)}.
 \tag{S8}
```

The unknown polar depth and all correction coefficients have
disappeared from the exact positive count (S7). This is not an
upper bound: the integral-shell multiplicity and its Cartan-period
average remain uncontrolled. There is no claim that the arithmetic
norm-shell count is uniformly bounded, that the transverse boundary
form has a uniform norm, or that the full Lehmer gap follows.
The classical obstruction and rationality theorems are dependencies,
not new modular theorems or a novelty claim.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file proof and
source comparison, including the full holomorphic obstruction
space, rational denominator clearing, separate discriminant
invariance, zero constant vector and exact norm-shell count.
Both reviewers also passed the final repository proof, dependency
links and README summary. The obstruction and
integral-basis theorems are classical dependencies. This is a
symbolic written argument; no numerical test, Lean verification,
uniform correction-depth bound or Lehmer gap is claimed.
