# Polynomial recovery of the positive period on the binary theta orbit

In the even-degree finite-split construction, the absolute squares of the
binary forms can have common zeros. A bounded polynomial test still
recovers the positive genus period on every individual field. Its cost
can be expressed through one real coordinate and the Petersson evaluation
norm. A uniform estimate for this cost would imply the required bound.

Use the [actual norm-one orbit and product operator](norm-one-toric-lower-bound.md)
on its specified determinant fiber. Write $`A`$ for the compact orbit
with probability Haar, $`h`$ for the number of binary classes,
$`L=\log\beta`$, $`D=D_F`$, and $`\mathcal E`$ for the translated genus
Eisenstein section with the discriminant factor removed. The angular
character $`\lambda`$ has modulus one. The known coefficient is
$`P=\int_A\mathcal E\lambda>0`$.
In the probability-orthonormal character basis, the multiplication
operator satisfies $`Se_\nu=b_\nu\mathcal E`$ and
$`\|T_{\rm m}\|=D^{-1}\|S\|`$. Let $`Y`$ be the actual translated
finite-dimensional Petersson space of TP9 containing these products.
Define on the torus

```math
K(t)=\sum_\nu |b_\nu(t)|^2,\qquad
\kappa(t)=\|\mathrm{ev}_t:Y\longrightarrow\mathbb C\|^2.
```

The Petersson norm uses determinant-one probability measure. Direct
evaluation, including all binary phases in the original forms, gives

```math
|\mathcal E(t)|\sqrt{K(t)}
=\|\mathrm{ev}_t S\|\le\|S\|\sqrt{\kappa(t)}.
\tag{1}
```

Indeed, the squared norm of a row on a Hilbert space is the sum of
squared moduli of its entries in any orthonormal basis. This estimate
costs no factor $`\sqrt h`$. Different evaluation points may attain
their row norms on different unit vectors.

## The zero set on the specified torus

Each character-basis form $`F_{\chi\nu}`$ has principal coefficient $`2/(hL)`$
by [AC2](all-binary-genus-covariance.md). After the different shift
and real signs the corresponding form remains nonzero on the specified
determinant fiber. To see this for an individual form, apply the common
output change of variables in [AB9–10](all-binary-compact-fiber.md)
to the binary factor itself. The shift by the different is undone
at the original fiber, and rational left invariance, right translation
on the determinant-one quotient and a central scalar of modulus one
preserve nonvanishing. The translation by $`M_s`$ will be applied to
the points of evaluation.

Fix any finite torus component. The binary section on this classical
component is nonzero. Indeed its finite right stabilizer in
$`\mathrm{SL}_2(\mathbb A_{F,f})`$ is open. The diagonal
$`\mathrm{SL}_2(F)`$ is dense in the finite adelic group. For this last
fact, additive finite-adelic approximation gives both finite adelic
root subgroups in the closure. Their groups at each individual place
generate the local special linear group by row reduction, and the
finite-support product is dense in the restricted product. Thus every
finite component is obtained from the chosen one by a rational change
and a right stabilizer, which proves the claim.

At that finite point the archimedean arithmetic group contains the
upper and lower unipotents of an integral ideal $`\mathfrak a\ne0`$.
In fact the stabilizer is open and, after conjugation by the finite
point, contains a principal congruence neighborhood of the identity.
The projection of $`\mathfrak a`$ to the $`d-1`$ real coordinates
other than the primary one is dense. Otherwise a nontrivial real
character would annihilate that projection. Extending its coefficient
vector by zero at the primary place gives an element of the Euclidean
dual of the full Minkowski lattice of $`\mathfrak a`$. That dual is
the embedded trace-dual fractional ideal. Its only element with a zero
embedding is zero. The density of both projected root subgroups now
gives dense projection of the arithmetic group to the other real
special linear factors.

At the definite real places the translated torus fixes the point of
the symmetric space and acts on each binary section by a weight phase,
as in TP9. At the primary real place it traverses a nonconstant
geodesic. If a binary section vanished identically on this geodesic,
the one-variable identity theorem for a holomorphic or antiholomorphic
form would make it vanish on the entire primary half-plane with the
remaining coordinates fixed. Translating this slice by the arithmetic
group, the other coordinates form a dense orbit by the preceding
paragraph. The automorphy factors are invertible. Continuity would
give zero on the whole classical component, a contradiction.

The common finite stabilizer cuts the compact torus into finitely many
archimedean branches modulo finite compact units. More explicitly the
image of the archimedean identity component and the finite open
stabilizer is open, hence of finite index by compactness. On each branch
the definite angles preserve $`K`$. Modulo the units the remaining
primary logarithm runs over a compact interval with its endpoints
identified up to angles or a finite stabilizer action. Passing to a
finite multiple of the period removes the finite action. Thus $`K`$
is a nonnegative real-analytic function of a circle coordinate on each
branch. Nonvanishing on a whole geodesic excludes an identically zero
branch. There are finitely many common zeros in these circle
coordinates, and $`K>0`$ almost everywhere for torus probability Haar.

## A bounded polynomial and its exact cost

Take a real $`M\ge\max_A K>0`$. For any positive integer $`N`$ put

```math
p_N(x)=M^{-1}\sum_{j=0}^{N-1}(1-x/M)^j,\qquad
xp_N(x)=1-(1-x/M)^N .
```

These are genuine polynomial tests in the binary squared norm.
In particular $`0\le xp_N(x)\le1`$ on $`[0,M]`$. Define

```math
\Delta_N=\int_A|\mathcal E|(1-K/M)^N,\qquad
J_N=\int_A\sqrt{\kappa K}\,p_N(K).
```

All integrals here use probability Haar. Split the period using the
exact polynomial identity and apply (1) to its recovered part. This
gives the operator bound

```math
 P\le \Delta_N+\|S\|J_N,\qquad
 hL\|T_{\rm m}\|^2\ge
 hLD^{-2}\frac{(P-\Delta_N)^2}{J_N^2}
 \quad\text{if }\Delta_N\lt P .
\tag{2}
```

In this case $`J_N>0`$ by the first inequality. Dominated convergence
and $`K>0`$ almost everywhere give $`\Delta_N\to0`$ for each fixed
field. Consequently some finite polynomial recovers any prescribed
fraction of $`P`$. This uses no inverse at a common zero.

For a fixed field one can bound the rate. At a common zero let $`m_j`$
be the least vanishing order of the binary functions of the primary
real coordinate. A sum of squared moduli then gives $`K(s)`$ bounded
above and below by positive multiples of $`|s-s_j|^{2m_j}`$ locally.
All torus Haar weights in that coordinate are constant on the branches.
If there is at least one common zero, put $`m=\max_j m_j`$. Then

```math
\Delta_N=O_{\rm src}(N^{-1/(2m)}),\qquad
J_N=
\begin{cases}
 O_{\rm src}(\log(2N)) & m=1,
 \\ O_{\rm src}(N^{(m-1)/(2m)}) & m>1 .
\end{cases}
\tag{3}
```

Here the constants include all chosen source data. Indeed
$`(1-K/M)^N\le\exp(-NK/M)`$, and integration after scaling by
$`N^{-1/(2m_j)}`$ gives the first bound near each zero. For the
second use boundedness of $`\kappa`$ on the compact torus and

```math
 \sqrt K\,p_N(K)\le\min\{N\sqrt K/M,1/\sqrt K\}\quad(K>0).
```

Splitting the integral at distance $`N^{-1/(2m_j)}`$ gives the
logarithm for a simple zero and the indicated power for higher order.
Off these neighborhoods $`K`$ is bounded below. If there are no common
zeros, $`\Delta_N`$ decays exponentially and $`J_N`$ is bounded on that
field.

## Removing the common zeros from the evaluation norm

There is a global choice of test space which removes every singularity
in the inverse-weight integral. Refine the finite branches above to a
common finite stabilizer of the binary forms, the genus form, and the
whole finite-dimensional space $`Y`$. At one set of definite angles
on each branch take the real primary parameter $`s`$ and a local
analytic trivialization of the weight line. At every common zero
$`s_j`$, let $`A_j`$ record derivatives of orders zero through
$`m_j-1`$ along the primary parameter. Combine these maps into
$`A_0:Y\longrightarrow\mathbb C^q`$ and put $`Y_Z=\ker A_0`$.
The kernel is independent of the local trivialization and regular
parameter, since multiplication by a nonvanishing factor and a
regular coordinate change preserve order of vanishing.

Every product $`b_\nu\mathcal E`$ and every linear combination of
them lies in $`Y_Z`$. The real angular types of $`Y`$ are fixed, so
the same vanishing applies at every choice of definite angles. Let
$`\kappa_Z(t)`$ be the squared norm of evaluation on this new global
Petersson subspace. For an orthonormal basis $`g_i`$ of $`Y_Z`$ it
equals $`\sum_i|g_i(t)|^2`$. Along each branch, near $`s_j`$,
its numerator therefore factors as $`|s-s_j|^{2m_j}`$ times a
continuous function. The denominator $`K`$ has the same factor and
a strictly positive residual value there. Consequently $`\kappa_Z/K`$
extends continuously in the circle coordinate and is bounded on each
fixed source. Both squared norms are independent of the definite
angles. This proves unconditionally that the integral below is finite.

```math
\mathcal J=\int_A\sqrt{\kappa_Z(t)/K(t)}\,d{\rm prob}(t),
\qquad
P\le\|S\|\mathcal J,\qquad
hL\|T_{\rm m}\|^2\ge hLD^{-2}P^2/\mathcal J^2.
\tag{4}
```

Indeed (1) holds with $`Y_Z`$ because it contains the multiplication
image with the original norm. Divide at the points with $`K>0`$ and
integrate; the excluded set has Haar measure zero. Positivity of $`P`$
also gives $`\mathcal J>0`$.

This subspace can be constructed from the full cusp space, the
binary restrictions and their zeros without determining any singular
value of $`S`$. If $`v_t`$ is the original evaluation Riesz vector,
orthogonal projection to $`\ker A_0`$ gives the explicit formula

```math
\kappa_Z(t)=\kappa(t)
 -(A_0v_t)^*(A_0 A_0^*)^\dagger(A_0v_t).
```

Here the dagger denotes the Moore–Penrose inverse, so redundant jet
conditions cause no problem. All adjoints use the actual probability
Petersson metric. The expression follows from the orthogonal projection
$`I-A_0^*(A_0A_0^*)^\dagger A_0`$. The formula retains global
evaluation data even though its vanishing conditions are one-dimensional.

One can retain the angular and class phases inside the dual estimate.
Write $`v_{Z,t}`$ for the evaluation Riesz vector in $`Y_Z`$ and, with
the first-slot-linear inner product of TP9, define an operator $`W:X\to Y_Z`$
by its columns

```math
 We_\nu=\int_{K>0}\frac{b_\nu(t)\overline{\lambda(t)}}{K(t)}
                              v_{Z,t}\,d{\rm prob}(t).
```

At each point, the map given by those columns before integration
has rank at most one and trace norm $`\sqrt{\kappa_Z/K}`$.
It is therefore integrable. Pairing its columns against $`Se_\nu`$
gives the exact identity

```math
 \mathrm{tr}(W^*S)=P,\qquad
 P\le\|S\|\|W\|_1,\qquad \|W\|_1\le\mathcal J,
```

where $`\|\cdot\|_1`$ denotes the sum of singular values. This follows
from $`\sum_\nu |b_\nu|^2/K=1`$ almost everywhere and the operator
norm–trace norm inequality. Thus (5) below also suffices with
$`\|W\|_1^2`$ in place of $`\mathcal J^2`$. This version allows
cancellation in the matrix integral before taking its norm.

## Numerical threshold along the Salem family

Let $`u,H,C`$ have the meaning of the
[varying-strip estimate](toric-bound-with-varying-strip-width.md).
By (4), a single sufficient estimate in the projected space is

```math
\boxed{\mathcal J^2\le hL D^{-3}\pi^{2d}
           \exp(-2CdH(u)+o(d)).}
\tag{5}
```

With the original full space, an alternative sufficient test is to find
a fixed $`0<\theta<1`$ and an integer $`N=N_F`$ such that

```math
\Delta_N\le\theta P,\qquad
J_N^2\le(1-\theta)^2hL D^{-3}\pi^{2d}
         \exp(-2CdH(u)+o(d)).
\tag{6}
```

Indeed substitute $`P\ge D^{-1/2}(\pi/4)^d\exp(-CdH(u))`$ into
(4) or (2), respectively. This yields
$`hL\|T_{\rm m}\|^2\ge16^{-d}\exp(-o(d))`$ on the
specified fiber. Pointwise evaluation preserves the factor $`h`$ in
both budgets. Using a Hilbert–Schmidt upper estimate for $`S`$ before
integrating would lose this factor.

There is also a test allowing an arbitrary measurable cutoff. If
$`U\ge|\mathcal E|`$ and $`\|S\|\le\tau`$, (1) forces

```math
P\le\int_A\min\{U,\tau\sqrt{\kappa/K}\},
```

with integrand $`U`$ where $`K=0`$. The minimum chooses the less costly
bound separately at every point. This form makes explicit that an
estimate on the mass of the small values of the binary family can
replace a uniform pointwise lower bound.

The polynomial adapts the auxiliary-function idea used by [Cohn, Kumar,
Miller, Radchenko and Viazovska](https://arxiv.org/abs/1902.05438) on
the actual binary family. Projection removes the local singularities.
The size of the projected global evaluation norm relative to the
binary family, with the uniformity in (5), remains open.

The author and an independent reviewer checked the full argument,
including the specified determinant fiber, the jet projection and the
trace-norm identity. A second reviewer checked the binary nonvanishing
argument, polynomial estimates and numerical threshold for the full space.
