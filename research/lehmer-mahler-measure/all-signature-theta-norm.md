# A signature-uniform norm for the harmonic theta channel

**Partial research (2026-11-30).** The adjoint theta-norm estimate
extends to every reciprocal signature with at least three compact
trace embeddings. The squared Haar-probability norm of the exact
theta-channel projection satisfies an explicit exponentially decreasing
bound at a fixed Mahler ceiling. This does not identify the channel
with the slowest mixing channel in higher rank or bound a Cartan period.

Use $`n=2d`$, signature $`(p,q)`$, $`p+q=2d`$, $`q\ge1`$, and
$`k=(p-q)/2=d-q\ge3`$. Keep the trace lattice
$`L=\mathcal O_E`$, determinant $`D`$, relative torsion order
$`\omega`$, and [normalized Cartan speed](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test)
$`\nu`$. Thus $`d\ge4`$, $`p\ge q+6`$ and $`p>3`$.
Let $`C_d`$ be the raw shell in
[AS11](all-signature-theta-channel.md#5-exact-positive-shell-coefficient-in-every-covered-signature),
and set $`F_d=\sqrt d\,\nu C_d/\omega`$.
Write $`\Pi_\theta`$ for orthogonal projection onto the geometric
Laplacian eigenvalue $`q(p-2)`$, in the
[boost metric of AS3](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity).
Put
```math
 \mathcal B_d=
 \frac{C_0(1+8\pi^2d)}{2\omega^2\sqrt{2\pi(d-2)}}\,
 n^{21}M(P)^{42}(2\pi e)^dD^{-1/2},
 \qquad C_0=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.
```
Then
```math
 \boxed{
 \|\Pi_\theta F_d\|_2^2\le\nu^2\mathcal R_{d,q}\mathcal B_d,
 \qquad
 \mathcal R_{d,q}
 =\frac{\Gamma(d-2)}
        {\Gamma(d-q-1)(2d^2)^{q-1}}
 \le(2d)^{-(q-1)}.}
```
For $`q=1`$ the empty product is one and $`\nu=1`$, giving the
[Salem estimate GN11](slow-theta-norm.md#5-the-uniform-slow-projection-bound).
The unconditional Odlyzko bound replaces
$`(2\pi e)^dD^{-1/2}`$ by
$`e^{35}(2\pi e/21.8)^d`$, uniformly in signature.
The extra factor is at most $`(2d)^{-(q-1)}`$, since
$`1/q\le\nu^2\le1`$.

## 1. Extending the adjoint norm

The [genus-two envelope](all-signature-theta-channel.md#2-square-integrability-from-the-genus-two-convergence-criterion)
is square-integrable for every fixed geometric derivative, on every
connected arithmetic component and finite cover. Consequently the
classical adjoint
```math
 \mathcal Bf(z)=
 \int_{SL_2(\mathbb Z)\backslash\mathbb H}
       \langle\Theta_L(\tau,z),f(\tau)\rangle
                                  v^k\,\frac{du\,dv}{v^2}
```
is absolutely convergent for $`f\in S_k(\rho_L)`$; it and all
fixed geometric derivatives are square-integrable. The saved
compact-cutoff argument puts it in the Laplacian domain.
AS3 and integration by parts give
```math
 \Delta_G\mathcal Bf=q(p-2)\mathcal Bf.
```
The exact adjoint identity with $`H_\varphi`$ from AS8 is unchanged.
These claims use source cuspidality only; the target lift need not
be cuspidal.

The [doubled-kernel component argument](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component)
extends as follows. For an ordered pair $`(x,y)`$, classify its
rational span $`W`$.

- A nondegenerate span has a pointwise-stabilizer orthogonal factor
  of dimension $`n-\dim W\ge n-2`$.
- A degenerate rank-two span with one-dimensional radical has an
  orthogonal Levi factor of dimension $`n-3`$, plus a unipotent radical.
- A rank-one null span has orthogonal Levi dimension $`n-2`$.
- A totally isotropic rank-two span has pointwise-stabilizer Levi
  $`O(W^\perp/W)`$ of dimension $`n-4`$, plus a unipotent radical.
  There is no $`GL_2`$ factor, since the two vectors are fixed pointwise.

The last case requires $`q\ge2`$, whence $`d\ge5`$ and
$`n-4\ge6`$. In every case the indicated nondegenerate complement
has dimension at least five over every finite completion. It is
isotropic there and has full determinant/spinor image.
Every nontrivial real-genus component character is therefore
nontrivial on the adelic point stabilizer. The stabilizer is
unimodular with finite-volume adelic quotient; its orthogonal Levi
and unipotent radical give this directly. Its character integral
vanishes. The zero pair uses character orthogonality on the full group.
Absolute genus-two convergence
$`n-\mathop{\mathrm{Witt}}_{\mathbb Q}\ge p>3`$
permits orbitwise unfolding. Thus the doubled kernel has the same
probability mean on each connected component, exactly as in GN4,
including finite covers and the full real compact group.

The remaining [open-cell doubling argument](slow-theta-norm.md#3-doubling-and-the-source-measure)
is unchanged. The genus-two Eisenstein parameter is
$`d-3/2>3/2`$, in the same absolute convergence range.
The finite matrix is exactly
[MC2](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression).
At infinity the Gaussian has compact weight $`k=d-q`$, but still
satisfies
```math
 \langle\omega(a_t)\varphi_\infty,\varphi_\infty\rangle
                          =(2\cosh t)^{-d}.
```
Indeed its physical majorant is the ordinary positive Gaussian in
$`n`$ real coordinates, and the dilation formula and self-dual
measure depend only on $`n`$. Its compact character has modulus one.
Hence the absolute real integral from MC10 remains
$`2^{3-d}\pi/(d-2)`$. The central source normalizations GN6 are
unchanged:
$`\theta(g_\tau)=v^{k/2}\Theta`$ and
$`\rho_L(-I)e_0=(-1)^k e_0`$. We obtain
```math
 \|\mathcal Bf\|_2^2
 \le\frac{2^{4-d}\pi C_0}{d-2}\,
       D^{-1/2}n^{21}M(P)^{42}\|f\|_{\rm Pet}^2.
 \tag{AN1}
```

## 2. The coefficient representative

Use the same index-$`d`$ Poincare series, now of weight
$`k=d-q\ge3`$, whose identity-cell coefficient is one.
As in [GN8](slow-theta-norm.md#4-one-positive-index-coefficient-without-a-dimension-loss), put
```math
 c_{d,k}=\frac{\Gamma(k-1)}{(4\pi d)^{k-1}},
 \qquad
 \mathcal Q_{d,k}=\mathcal P_{d,k}/c_{d,k}.
```
Then $`\langle f,\mathcal Q_{d,k}\rangle=a_f(0,d)`$, and
```math
 \|\mathcal Q_{d,k}\|_{\rm Pet}^2
 \le(1+8\pi^2d)\frac{(4\pi d)^{k-1}}{\Gamma(k-1)}.
 \tag{AN2}
```
The Bessel/Kloosterman proof of GN9 only needs $`k-1\ge2`$:
split at $`\lceil2\pi d\rceil`$, use $`|J_{k-1}|\le1`$ on
the initial segment and the Poisson-integral bound on the tail.
In particular $`k`$ need not equal $`d-1`$. There is still no
discriminant-representation dimension factor. The same $`L^-`$
convention for Bruinier's dual Weil representation and the same
central parity apply.

AS11 and the adjoint identity give exactly
```math
 \Pi_\theta F_d
 =\frac{\sqrt d\,\nu}{2\omega}
       \left(\frac{2\pi}{d}\right)^{q/2}
                              \mathcal B\mathcal Q_{d,k}.
 \tag{AN3}
```
The discriminant-automorphism invariant seed descends to the full
integral quotient, preserving probability $`L^2`$ norm.

## 3. Comparing with the Salem constant

Multiply AN1, AN2 and the square of the scalar in AN3. The raw
upper bound is
```math
 \frac{d\nu^2}{4\omega^2}\left(\frac{2\pi}{d}\right)^q
 \frac{2^{4-d}\pi C_0}{d-2}
 D^{-1/2}n^{21}M(P)^{42}(1+8\pi^2d)
       \frac{(4\pi d)^{d-q-1}}{\Gamma(d-q-1)}.
 \tag{AN4}
```
Divide this expression by the first, pre-Stirling right-hand side
of GN11 at the same $`d,D,M(P),\omega`$. The ratio is exactly
```math
 \nu^2\left(\frac{2\pi}{d}\right)^{q-1}
          (4\pi d)^{-(q-1)}
          \frac{\Gamma(d-2)}{\Gamma(d-q-1)}
       =\nu^2\mathcal R_{d,q}.
 \tag{AN5}
```
For $`q\ge2`$, the gamma ratio is the product of $`q-1`$
positive integers $`d-q-1,\ldots,d-3`$, each less than $`d`$.
This proves the displayed bound for $`\mathcal R_{d,q}`$.
The $`q=1`$ empty product also satisfies it.
Apply the already checked GN11 Stirling estimate and
[Odlyzko bound](null-free-shell.md#6-a-uniform-continuum-level-volume-in-every-signature)
exactly as before. This proves the claimed result.

## Scope and written-proof review

This proof gives norm control in unbounded positive and negative
indices provided $`k\ge3`$. The saved AS result separately gives
zero positive-shell projection for $`k=0`$. The
[low-weight completion](low-weight-theta-norm.md) proves that the
weight-one pairing is cuspidal and supplies a coefficient estimate
for weights one and two without a low-weight Poincare-series
convergence argument. Together these estimates cover every
reciprocal signature in degree at least ten.
More fundamentally, $`\Pi_\theta`$ is only this exact
geometric eigenprojection; no spectral dominance or period bound
is inferred in higher rank.

The coordinating researcher wrote the proof, and two independent
reviewers read the actual corrected draft; both mathematical reviews
passed. The primary source normalizations are those checked in the
linked AS, MC and GN proofs. The coordinating researcher and an
independent reviewer also read the final integrated file and navigation;
both final reviews passed. No numerical verification, Lean check or
Mahler gap is claimed.
The coordinating researcher and an independent reviewer also passed
the final saved low-weight scope and navigation update.
