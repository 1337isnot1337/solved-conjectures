# Anisotropic linking selects the physical auxiliary-zero sector

**Supporting analysis (2026-11-30).** Continue the
[first-bracket construction](rankin-cohen-auxiliary.md#the-full-reciprocal-lattice-and-the-direct-input). The construction below
changes only the transverse chains. It removes every physical
nonzero-auxiliary normal from their intersection counts while keeping
a degree-independent longitudinal radius. It gives an exact finite
positive counting formula, not an analytic upper bound or a Mahler gap.

## Projective ellipsoids

Keep $`L_M=L_E\oplus\langle-2M\rangle^k`$,
$`M=4d+1`$, $`k=4d+3q`$, $`p_+=2d-q\ge2`$ and
$`q_-=q+k`$. At a Cartan point $`Z=\gamma(t)`$, split its negative
space orthogonally as
```math
 Z=Z_E\oplus Z_A,
 \qquad \dim Z_E=q,\qquad \dim Z_A=k.
```
Norms on the negative space use $`-B/2`$. Let $`a\in Z^\perp`$ be
a positive unit vector. The space $`W_a=\mathbb Ra\oplus Z`$ has
signature $`(1,q_-)`$. Its negative-plane domain is parametrized by
the positive lines $`[a+z]`$, with $`z\in Z`$, $`\|z\|<1`$;
the corresponding negative plane is $`(a+z)^\perp\cap W_a`$.

Choose
```math
 r=\frac12,
 \qquad s=\frac{\sqrt{1-r^2}}{4\sqrt{Md}},
 \qquad
 \Omega(t,a)=
 \left\{[a+z]:
       \frac{\|z_E\|^2}{r^2}
       +\frac{\|z_A\|^2}{s^2}\le1\right\}.
 \tag{A1}
```
This is a compact smooth $`q_-`$-chain with boundary. Since $`s<r<1`$,
its projective coordinates have $`\|z\|\le r`$. Orient it so that
its intersection with the cycle $`D_a`$ at the centre is positive.
As in the [positive-ball orientation argument](higher-index-linking.md#positive-hyperbolic-balls-and-their-averaged-boundary-periods), every transverse
intersection with a positive normal cycle then has positive sign:
the normal-coordinate determinant changes by a scalar to the even
power $`q_-`$.

## Excluding all physical nonzero auxiliary coordinates

Let $`b=(x,w)\in L_M^\vee`$ be a contributing positive cycle
normal, with total norm $`0<m=Q_M(b)\le d`$. At $`Z`$ write
$`b=b_++b_-`$, and put $`\xi=\langle a,b_+\rangle`$.
If its cycle meets $`W_a`$ transversely, it meets at the unique
positive projected line
```math
 [\xi a+b_-]=[a+z],\qquad z=b_-/\xi.
```
The projected positive norm is
$`m_H=\xi^2(1-\|z\|^2)>0`$ and satisfies $`m_H\le m`$,
because $`W_a^\perp`$ is positive definite. At a point in (A1),
```math
 |\xi|^2\le\frac{d}{1-r^2}.
 \tag{A2}
```
If the physical auxiliary coordinate $`w`$ is nonzero, then
$`w\in(2M)^{-1}\mathbb Z^k`$ gives
```math
 \|(b_-)_A\|=\sqrt M\,\|w\|
       \ge\frac1{2\sqrt M}.
```
Combining this with (A2) would give
```math
 \|z_A\|\ge\frac{\sqrt{1-r^2}}{2\sqrt{Md}}=2s,
```
contrary to (A1). A contained-cycle case also cannot occur when
$`w\ne0`$, because then $`b_-\ne0`$. Thus **no contributing normal
with physical auxiliary coordinate nonzero meets any chain (A1)**.
This excludes more than nonzero auxiliary discriminant labels.

All remaining normals have $`w=0`$, hence auxiliary label zero and
nonnegative coefficient by
[(RC5)](rankin-cohen-auxiliary.md#exact-coefficient-signs-and-the-fixed-radius-exclusion). Therefore every transverse
intersection in these chains is nonnegative, without using a
separate coefficient-sign estimate for nonzero auxiliary labels.

## Well-defined averaged periods and the balanced lower bound

Use $`u=f/c`$ and the orientation factor $`\varepsilon\in\{1,2\}`$
from the direct construction. Average centres over
$`0\le t\le\mathcal L=\varepsilon\log M(P)`$ and positive unit
directions over their spheres. The family (A1) is equivariant under
$`C^\varepsilon`$: this isometry preserves the original and
auxiliary summands and the majorant inner products.

The union of these chains is compact. Only finitely many
contributing normals meet it, by the same majorant/discreteness
argument used for the round balls. At a fixed $`t`$, a boundary
intersection of a given normal requires the sphere equation
```math
 |\langle a,b_+\rangle|^2
  =\frac{\|(b_-)_E\|^2}{r^2}
     +\frac{\|(b_-)_A\|^2}{s^2}.
 \tag{A3}
```
This is a null sphere level when $`p_+\ge2`$; the contained-chain
case requires $`b_-=0`$ and $`\langle a,b_+\rangle=0`$, also a
null sphere set. Ordinary bounded Fubini for finitely many such
exceptions suffices. No analyticity assertion about the Cartan
parameter is needed.

For almost every parameter,
[excision and the current identity](higher-index-linking.md#the-classical-current-and-transverse-chains) give
```math
 -\int_{\partial\Omega(t,a)}\Phi(u,\psi)
       =\frac{I(\Omega(t,a),Z(f))}{c}\ge0.
```
These periods are bounded intersection counts on the compact
parameter set. Define their average by
```math
 \mathcal B_\Omega
   =-\mathbb E_{t,a}
        \int_{\partial\Omega(t,a)}\Phi(u,\psi).
 \tag{A4}
```
This does not interchange absolute integrals of the singular form.
The chains in the cyclic quotient remain parametrized immersed
chains, and their multiplicities are retained.

Every balanced translate $`C^{\varepsilon j}a_0`$ has auxiliary
coordinate zero and coefficient at least $`c`$. Put
```math
 w_r=\mathop{\mathrm{artanh}}\frac{r}{\sqrt{2p_+}}.
```
The [Cartan estimate](higher-index-linking.md#a-lower-bound-retaining-every-translated-balanced-cycle) bounds the ratio of its
negative and positive norms by
$`\tanh|t-j\mathcal L|`$. On the positive-direction spherical cap
of measure at least $`1/12`$, its intersection is therefore in
(A1) whenever $`|t-j\mathcal L|<w_r`$. The thin auxiliary width
does not affect this condition because its auxiliary coordinate is
exactly zero. Summing all translated windows gives
```math
 \mathcal B_\Omega
 \ge\frac{w_r}{6\varepsilon\log M(P)}
 \ge\frac1{48\sqrt d\,\log M(P)}.
 \tag{A5}
```
Here $`r=1/2`$, $`p_+\le2d`$ and $`\varepsilon\le2`$; overlapping
windows contribute their full multiplicities. The longitudinal
radius is fixed, while the auxiliary widths do depend on degree.

## An exact finite counting interface

The same geometry expresses (A4) using only the original
$`E`$-dual lattice. Put $`\mathfrak g=g/h_E`$, so its coefficient at
$`q^{-d}\mathbf e_0`$ is one. For $`x\in L_E^\vee`$ with
$`0<m=Q_E(x)\le d`$, write $`\mu=x+L_E`$ and
```math
 R_t(x)=-Q_E(x_{Z_E})\ge0,
 \qquad Q_{Z_E}(x)=m+2R_t(x).
```
Let $`H_p(v)`$ be the probability that the absolute first coordinate
of a uniform unit vector in $`\mathbb R^p`$ exceeds $`v`$, with
$`H_p(v)=0`$ for $`v\ge1`$. Averaging over $`a`$ in (A1), the exact
intersection probability is
```math
 H_{p_+}\left(
       \sqrt{\frac{R_t(x)}{r^2(m+R_t(x))}}\right).
```
By [(RC5)](rankin-cohen-auxiliary.md#exact-coefficient-signs-and-the-fixed-radius-exclusion), the normalized coefficient of this physical normal is
$`(m/d)\mathfrak g_\mu(-m)`$. Consequently
```math
 \mathcal B_\Omega
 =\frac1{2\mathcal L}
   \int_0^{\mathcal L}
   \sum_{\substack{x\in L_E^\vee\\0\lt Q_E(x)\le d}}
    \frac{Q_E(x)}d\,\mathfrak g_{x+L_E}(-Q_E(x))
    H_{p_+}\left(
      \sqrt{\frac{R_t(x)}{r^2(Q_E(x)+R_t(x))}}\right)dt.
 \tag{A6}
```
The factor $`1/2`$ is the usual oriented-vector half-sum; opposite
normals contribute the same cycle orientation. The integrand is a
finite nonnegative sum, uniformly finite on the compact period:
a nonzero probability forces
```math
 R_t(x)<\frac{r^2}{1-r^2}Q_E(x),
 \qquad
 Q_{Z_E}(x)<\frac{1+r^2}{1-r^2}Q_E(x)
            =\frac53Q_E(x)\le\frac53d.
 \tag{A7}
```
The bounded majorant gives the required local finiteness directly.
Coincident cycles and points still contribute their coefficients.

Formula (A6) is compatible with replacing $`\mathfrak g`$ by the
[normalized genus Eisenstein input](genus-coefficient-bound.md#application-to-the-direct-input-and-the-remaining-pairing) divided by $`\Delta^d`$. It
removes physical auxiliary translates from the counting problem,
but does not bound that remaining positive sum uniformly. In
particular its factor $`1/\mathcal L`$ has not been canceled, and no
analytic upper estimate or Lehmer gap is asserted.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file proof. Both reviewers then independently reread the final repository proof,
dependency links and README summary and passed them. The reviews
covered physical auxiliary-coordinate exclusion, positive
intersection orientation, null exceptional parameter sets,
excision and bounded-count averaging, translated-window
multiplicities, the lower-bound constant, and the exact finite
formula (A6), including its oriented-vector factor, spherical
probability and majorant cutoff. The current normalization and
orientation reuse the linked, reviewed Bruinier–Funke dependency.
This is a symbolic written argument. No numerical test, Lean
verification or uniform analytic upper bound is claimed.
