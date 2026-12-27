# A local packing estimate from the two principal radii

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Consider three-dimensional convex bodies $`K`$ of constant width two.
Use the unit ball $`B`$, probability area measure $`\sigma`$ on the unit
sphere and the support function $`1+f`$ of $`K`$. Put

```math
d=1-(|K|/|B|)^{1/3},\qquad A_f=\nabla^2_{S^2} f+f I .
```

Here $`I`$ acts on the tangent plane. The eigenvalues of $`I+A_f`$ are
the two principal radii in normal coordinates. For nonsmooth bodies
use this matrix definition almost everywhere. The support function
is $`C^{1,1}`$ and $`-I\le A_f\le I`$ almost everywhere by constant
width. Translation adds a linear function on the sphere to the
support and leaves the matrix unchanged.

**Theorem.** There exist absolute constants $`\epsilon,c>0`$ such that
if

```math
0<d\le\epsilon,\qquad
\int_{S^2}|\det A_f|\,d\sigma\le\epsilon ,
\tag{1}
```

then the supremal double-lattice packing density satisfies

```math
\delta_{\rm DL}(K)\ge\frac{\pi}{\sqrt{18}}(1+cd).
\tag{2}
```

The allowed packings use translations on one lattice coset and point
inversions on the other. The integrand in (1) is the product of the
two absolute deviations of the principal radii from one. In particular
it suffices for the smaller absolute deviation to have sufficiently
small mean. The choice of the closer radius can vary from point to
point. No rotational symmetry or bound on the larger deviation beyond
that from constant width is assumed.

The proof uses two-dimensional developability in the limiting tangent
planes. The condition on the absolute determinant matters. A signed
average alone does not give the argument.

## 1. The limiting Hessian

If the assertion fails, take both constants tending to zero and
obtain $`K_l`$ with $`d_l\to0`$, $`d_l>0`$ and $`\int|\det A_{f_l}|\to0`$
such that

```math
\limsup_l\frac{\delta_{\rm DL}(K_l)/(\pi/\sqrt{18})-1}{d_l}\le0.
\tag{3}
```

Remove the degree-one harmonic of each $`f_l`$ by translation. The
centered bodies converge to $`B`$, by the volume and spectral argument
in Section 1 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/AXIS.md>.
Use the limiting law in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
In particular $`\|f_l\|_\infty=O(d_l)`$,
$`\|\nabla f_l\|_\infty=O(\sqrt{d_l})`$, and the spherical Hessians
are uniformly bounded.

At each oblique contact $`u=Rx_i`$, using the basis obtained by
rotating a fixed orthonormal basis of $`x_i^\perp`$, the rescaled
field is

```math
\phi_l(z)=d_l^{-1}f_l(\exp_u(\sqrt{d_l}\,z)),\qquad z\in\mathbb R^2.
```

Write $`y=\exp_u(\sqrt{d_l}\,z)`$. On each fixed disk $`|z|\le M`$,
the Euclidean Hessian $`D^2\phi_l(z)`$ differs from $`A_{f_l}(y)`$
in the parallel transported basis by a matrix of norm $`O_M(d_l)`$
almost everywhere. Indeed in spherical normal coordinates the first
differential of the exponential map differs from parallel transport
by $`O_M(d_l)`$ at radius $`O_M(\sqrt{d_l})`$. This follows from the
radial and transverse factors one and $`\sin r/r`$. Its covariant
second differential is $`O_M(\sqrt{d_l})`$ by smoothness and vanishing
at zero. The two factors of $`\sqrt{d_l}`$ cancel the division by
$`d_l`$ in the second derivative formula. The second differential
term uses $`\|\nabla f_l\|_\infty=O(\sqrt{d_l})`$, and adding $`f_l I`$
also costs $`O(d_l)`$. The charts are nonsingular on these disks for
all sufficiently large $`l`$.

Each fixed $`z`$ gives a uniform point $`y`$ under the random $`R`$ by
rotation equivariance. By Fubini and the uniform Hessian bound,

```math
\mathbb E\int_{|z|\le M}|\det D^2\phi_l(z)|\,dz
\ \le\ \pi M^2\int_{S^2}|\det A_{f_l}|\,d\sigma+O_M(d_l)
\ \longrightarrow\ 0 .
\tag{4}
```

For a planar $`C^{1,1}`$ function $`v`$ the distributional identity

```math
\det D^2v=\partial_{12}(v_1v_2)
-\tfrac12\partial_{11}(v_2^2)-\tfrac12\partial_{22}(v_1^2)
\tag{5}
```

uses $`v_i=\partial_i v`$. It follows by differentiation for smooth
functions and then by local mollification, since the Hessians
converge locally in $`L^2`$. Thus testing the determinant against
a smooth compactly supported function is continuous for local $`C^1`$
convergence. By (4) every such test is zero almost surely in the
limiting law. A countable dense family of tests on increasing disks
and (5) imply that simultaneously for all six limiting fields,

```math
\det D^2\phi_i=0\quad\text{almost everywhere on }\mathbb R^2
```

almost surely.

## 2. A bounded entire developable function

For completeness let $`\phi`$ be any bounded $`C^{1,1}`$ function on
the plane with Hessian determinant zero almost everywhere. By
Theorem 2 as stated by Jerrard and Pakzad at
<https://arxiv.org/pdf/1405.4765#page=3>, on every open disk, at
each point where the gradient is not locally constant there is
a chord through that point joining the boundary in both directions
on which the gradient is constant. The required local $`W^{2,2}`$
regularity follows from the Lipschitz gradient.

Take disks centered at such a point with radii tending to infinity.
Passing to a subsequence of chord directions and using continuity
gives a complete straight line through the point on which the
gradient is constant. Along this line $`\phi`$ is affine, hence
constant by boundedness. Its gradient is therefore perpendicular
to the line.

Every gradient value occurs at a point where the gradient is not
locally constant unless the gradient is constant globally. Indeed,
otherwise the nonempty closed level set of that value is also open.
If the gradient is constant globally, boundedness gives zero. If
two nonparallel nonzero gradients occurred, the two corresponding
straight lines would intersect and the gradient there would have
to take both values. This is impossible. Hence the gradients span
a space of dimension at most one.

## 3. Conclusion

The six limiting fields from Section 1 are bounded by the limit
argument. By Section 2 they are all one-dimensional almost surely.
This contradicts the rank-one obstruction at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RANK-ONE.md>.
Thus (2) holds under (1). Whether the density comparison holds
with no restriction on the two principal radii remains open here.
