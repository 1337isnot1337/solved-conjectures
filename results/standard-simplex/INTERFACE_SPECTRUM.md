# Two tests for instability of the Gaussian simplex

**Written partial result, 14 December 2026.** [Issue 212](https://github.com/1337isnot1337/solved-conjectures/issues/212)
continues [ProofAtlas 402](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-plurality-is-stablest-balanced-positive-correlation-clause),
the balanced positive-correlation clause of Plurality Is Stablest.
We work on the Gaussian side of [Isaksson–Mossel, Conjectures 1.4 and 1.9 and Theorems 1.10–1.11](https://arxiv.org/pdf/0903.3362v3).
The [four-cell application](TETRAHEDRAL_STABILITY.md) proves local optimality.
The global inequality remains open here.

## Result

Fix $`q\ge3`$ and $`0<\rho<1`$. In the minimal simplex dimension $`q-1`$,
we split the second variation at the regular simplex into two tests.
In the first sector, the **unconstrained** second variation has precisely
$`q-1`$ positive directions, the translations. Its kernel consists exactly
of infinitesimal rotations. On the orthogonal complement of these two spaces
in the weighted metric below there is a strict spectral gap. In higher
dimensions the only additional zero modes are rotations into the added
directions, with no additional positive modes.

The other sector consists of the span of fields alternating under three
labels and, simultaneously, under a disjoint pair of labels. It is absent
for three and four cells. It preserves volumes to first order automatically.
We do not determine the sign on that sector. Thus for any number of
cells a possible additional instability has a specific five-label symmetry.

A translation has nonzero first volume variation. Simply deleting the
translation eigenspace does **not** impose the volume constraints, because
the natural metric has a nonconstant weight. We give an exact test for the
constrained Hessian on the first sector. It involves a compact Markov operator $`P`$ on a
**single facet**, with invariant probability $`\nu`$ and ordinary normalized
Gaussian surface measure $`\mu`$. Put $`b=d\mu/d\nu-1`$ and define

```math
D_q(\rho)=(1-\rho)\langle b,(\rho I-P)^{-1} b\rangle_\nu ,
```

where the inverse is taken on the mean-zero subspace in $`L^2(\nu)`$.
We prove that it exists. The constrained Hessian on the first sector is nonpositive exactly
when $`D_q(\rho)\le1`$. Strict inequality gives a gap modulo rotations,
equality gives $`q-1`$ additional null directions in the completed space,
and a value above one gives genuine better balanced partitions.
We have not determined the sign of $`D_q(\rho)-1`$ in general. Even a
strict gap would leave the global comparison to prove.

## The form and its normalization

Use the Euclidean space $`E=\{x\in\mathbb R^q:\sum_i x_i=0\}`$ with
standard Gaussian law, and award each point to its largest coordinate.
Write $`F_{ij}`$ for the facet $`x_i=x_j=\max_k x_k`$. A speed
$`f_{ij}=-f_{ji}`$ is positive out of cell $`i`$ towards $`j`$. Write
$`d\eta`$ for standard Gaussian density on $`E`$ times Euclidean surface
area on any facet. Let $`s^2=1-\rho^2`$. Write $`K(x,y)`$ for the density
of a standard Gaussian pair of correlation $`\rho I`$ divided by both
marginal densities, evaluated at the indicated points of $`E`$. In particular,

```math
K(x,y)=s^{-\dim E}
\exp\left(\frac{\rho x\cdot y-\rho^2(|x|^2+|y|^2)/2}{s^2}\right).
```

Define the signed response on $`F_{ij}`$ by

```math
(Rf)_{ij}(x)=
\sum_{\ell\ne i}\int_{F_{i\ell}} K(x,y)f_{i\ell}(y)\,d\eta(y)
-\sum_{\ell\ne j}\int_{F_{j\ell}} K(x,y)f_{j\ell}(y)\,d\eta(y).
```

On the same facet put $`d_k(x)=x_i-x_k`$ for $`k\notin\{i,j\}`$,
$`K_0=K|_{F_{ij}\times F_{ij}}`$, and set

```math
K_k(x,y)=K_0(x,y)e^{-\rho d_k(x)d_k(y)/s^2},
\qquad W=2K_0+\sum_{k\ne i,j}K_k,
\qquad w(x)=\int W(x,y)\,d\eta(y).
```

Indeed $`K_k(x,y)=K(x,(jk)y)=K(x,(ik)y)`$ for transpositions of
coordinates. Thus both adjacent facets indexed by $`k`$ are integrated on
our facet, with the same kernel. We use the same symbols on relabeled facets.

Set $`T=w^{-1}R`$ with inner product summed once over each unordered
edge and integrated against $`w\,d\eta`$. The half second variation is

```math
Q(f)=\langle f,(T-\rho I)f\rangle,
\qquad
m_i(f)=\sum_{j\ne i}\int f_{ij}\,d\eta
```

with $`m_i`$ the first volume variations. For the variation formula see
[Heilman, Lemma 4.5](https://arxiv.org/pdf/2209.11216v1)
and the [normal form in this campaign](https://github.com/1337isnot1337/solved-conjectures/blob/0b0b1fcc79fdda4f4069bd75d494df4caba398fc/research/standard-simplex/TENSORIZATION_BARRIER.md).
For clarity, on $`F_{ij}`$ the difference of the two smoothed indicators
is zero by reflection, so the simplex is stationary even without multipliers.
Its outward derivative equals $`-\rho w`$ by Gaussian integration by parts.
Indeed the outward normals are $`(e_j-e_i)/\sqrt2`$. The shared facet
occurs twice with coefficient one, and each adjacent facet has coefficient
$`1/2`$ from the corresponding normal dot product. This proves the local
term, while summing the signed responses gives the two-surface term.
One can first take smooth speeds supported away from all junctions.
We analyze the continuous extension to all square-integrable speeds.

A constant field $`f_{ij}=a_i-a_j`$ satisfies $`Tf=f`$ since the two
adjacent contributions for each $`k`$ add to $`a_i-a_j`$. These are the
translation fields. If $`A`$ is skew-symmetric with $`A\mathbf1=0`$,
then $`f_{ij}(x)=(Ax)_i-(Ax)_j`$ satisfies $`Tf=\rho f`$. Indeed, rotate
the entire partition and the point on the facet together. The smoothed
difference remains zero. Differentiating gives $`Rf-\rho wf=0`$ after
the common normalization of the speed. Differentiation over the rotating
polyhedra follows by a change of variables and Gaussian integration by
parts, with the codimension-two intersections of zero surface measure.

## A contraction on a single facet

Let $`H=E\cap\{x_i=x_j\}`$ and $`F=F_{ij}\subset H`$. Normalize
$`d\mu=d\eta/\eta(F)`$ and $`d\nu=w\,d\mu/\int w\,d\mu`$. Define

```math
Ph(x)=\frac{1}{w(x)}\int_F W(x,y)h(y)\,d\eta(y).
```

**Lemma.** The self-adjoint Markov operator $`P`$ has norm strictly
smaller than $`\rho`$ on $`L^2_0(\nu)`$.

The following change of variables is useful because $`W`$ is a **sum**
of different kernels. For $`z\in H`$ let
$`u(z)=\max(0,\max_{k\ne i,j}(z_k-z_i))`$. Let $`Lz=z`$ inside $`F`$.
In the region where $`z_k>z_i`$ is the unique largest coordinate,
set $`(Lz)_i=(Lz)_j=z_k`$, $`(Lz)_k=2z_i-z_k`$, and leave other
coordinates alone. Null sets can be assigned arbitrarily. This map
sends each such region bijectively onto the facet interior. Its inverse
projects $`(jk)y`$ orthogonally onto $`H`$, with absolute Jacobian
$`1/2`$ from the dot product of the hyperplane normals. The removed
normal component has squared length $`2u(z)^2`$. Consequently, with
$`\phi_{s,H}`$ the centered Gaussian density of variance $`s^2 I`$ on $`H`$,

```math
w(x)Ph(x)=\frac{2}{\sqrt{2\pi}\,s}
\int_H h(Lz)\,\phi_{s,H}(z-\rho x)\exp(-u(z)^2/s^2)\,dz. \tag{1}
```

Taking $`h=1`$ shows that $`w`$ is bounded above and away from zero on
$`F`$ since $`\rho x+F\subset F`$. This also proves that $`P`$ and
$`T`$ are compact. Indeed $`K^2`$ times the two Gaussian densities has a
strictly negative definite quadratic exponent even before restriction to
any two hyperplanes, so the kernels are Hilbert–Schmidt. Symmetry gives
self-adjointness.

Write $`\pi_x`$ for the probability in (1) after normalization. Its
potential has Hessian at least $`s^{-2}I`$ by convexity of $`u^2`$.
In fact $`\mathop{\mathrm{Cov}}_{\pi_x}(z)\prec s^2 I`$.
To see strictness, use the Brascamp–Lieb variance bound on each linear
functional. In the chamber of winner $`k`$ outside $`F`$, the Hessian
has the extra term $`2s^{-2}\nabla(z_k-z_i)\otimes\nabla(z_k-z_i)`$.
These gradients in $`H`$ span $`H`$, so for any nonzero test vector there
is an open ball on which the inverse Hessian gives a strict saving in that
direction. Mollifying $`u^2`$ by a smooth compactly supported probability
kernel preserves convexity and this Hessian on a smaller ball, and Gaussian
domination gives the stated bound in the limit.

By log-concavity of marginals in (1), $`w`$ is log-concave on $`H`$.
Hence $`\nu`$ on the convex facet satisfies the Poincaré inequality
with constant at most one. These uses of Prékopa and Brascamp–Lieb
are the marginal and variance bounds in
[Saumard–Wellner](https://arxiv.org/pdf/1404.5886).
For the latter bound on the facet one can approximate the convex
constraint by adding a large multiple of the squared distance to $`F`$
to the potential, smoothing that penalty first and then passing to the limit.

Differentiation of (1) gives

```math
\nabla Ph(x)=\frac{\rho}{s^2}\mathop{\mathrm{Cov}}_{\pi_x}(z,h(Lz)).
```

By Cauchy–Schwarz and the strict covariance bound,

```math
\lvert\nabla Ph(x)\rvert^2
\lt \frac{\rho^2}{s^2}\big(P(h^2)(x)-(Ph(x))^2\big)
```

for every nonconstant $`h`$ in $`L^2(\nu)`$. The conditional law has
positive density on the entire facet from the identity branch. These
differentiations hold by Gaussian domination locally in $`x`$, or by
truncation in the resulting integrated Sobolev estimate.
For mean-zero $`h\ne0`$, integrating and using Poincaré gives

```math
\|Ph\|_\nu^2\le\int\lvert\nabla Ph\rvert^2d\nu
\lt \frac{\rho^2}{1-\rho^2}(\|h\|_\nu^2-\|Ph\|_\nu^2).
```

This proves the lemma by compactness.

## A bound without volume constraints

We have $`0\le T\le I`$, and only translations give equality at the
upper end. Positivity follows from the original cell sum, since $`K`$
is a positive definite kernel on all of $`E`$ by the power series of
its exponential dot product. One may first restrict to compact supports
and then use boundedness.

For the upper bound, regard a field as a function of a list of $`q`$
distinct labels and of the $`m=q-2`$ gaps $`d_1,\ldots,d_m`$ below
the tied score. The labels in the first two positions are tied, in order,
and each other position carries one gap. Here gap indices label **slots**.
The list is a uniform permutation. The function is antisymmetric in the
two tied positions and invariant under simultaneous permutation of the
other labels and gaps. Averaging over lists and integrating one reference
facet just divides all forms by the same number of edges.

On the reference facet the dot product at gap vectors $`d,e`$ is
$`\sum_l d_l e_l-(\sum_l d_l)(\sum_l e_l)/q`$. Factor $`K_0`$ as
$`B(d,e)\prod_l(1+p_l)`$, where $`p_l=\exp(\rho d_l e_l/s^2)-1`$
and $`B`$ is positive, separately symmetric in the two lists of gaps.
In $`K_k`$ the factor $`1+p_k`$ is omitted. Expand the products.
For every subset $`U`$ of gap slots the coefficient of
$`B\prod_{l\notin U}p_l`$ in $`W`$ is $`N=2+|U|`$. In the response
$`R`$ the operator coefficient on the label list is

```math
2I+\sum_{l\in U}\big(S_{1l}+S_{2l}\big),
```

where $`S_{al}`$ exchanges tied slot $`a`$ with gap slot $`l`$.
This follows directly by pulling each adjacent integral back to the
reference facet. In this term we may average the input over permutations
of the labels in $`U`$, by changing the integration variables $`e_l`$
there. Fix the labels on gap slots outside $`U`$, so that
the $`N`$ remaining labels are free. This average is now an antisymmetric
array $`h_{ij}`$ of the two tied labels. The operator returns

```math
2h_{ij}+\sum_{k\ne i,j}(h_{ik}-h_{jk})=r_i-r_j,
\qquad r_i=\sum_{k\ne i}h_{ik},
```

where the indices run among the free labels. Division by $`N`$ gives the
orthogonal projection onto arrays of differences, since it preserves
row sums and the zero-row-sum arrays are orthogonal to differences.
Thus the integrated expansion of $`R`$ uses orthogonal projections
with exactly the nonnegative scalar weights of $`W`$. Apply
$`2\langle a,\Pi b\rangle\le\|a\|^2+\|b\|^2`$ to each projection
and integrate to obtain $`T\le I`$. In the term with every gap in
$`U`$ the scalar weight is positive everywhere. Equality forces the
field at almost every pair of gap vectors to be identical and in the
range of the full difference projection. This proves the assertion.

## Alternating three labels

Permutations act by relabeling the cells and permuting the corresponding
coordinates together. They commute with $`T`$. Consider fields alternating
under permutations of labels $`1,2,3`$ and invariant under permutations
of all the remaining labels $`O`$. On this subspace we claim that

```math
T\le\rho I,
```

with just a one-dimensional eigenspace at equality.

There are two types of independent data. The first is $`a=f_{12}`$ on
$`F_{12}`$. The second, present if $`O`$ is nonempty, is $`g=f_{1k}`$
on $`F_{1k}`$ for one fixed $`k\in O`$. This function is odd under
swapping 2 and 3, so we retain it only on $`x_2>x_3`$. Both functions
are symmetric in the unused outside labels. Speeds between two outside
labels vanish because swapping them fixes their facet pointwise.
The inherited measure in these two spaces includes positive multiplicity
factors from the orbits and the folded half of the second facet.

In these coordinates $`T`$ has a strictly positive integral kernel
almost everywhere on every available block. Here are the signs, before
the positive normalizing weights.

* From $`a`$ to $`a`$ the kernel is $`2(K_0-K_3)`$, positive in the
  interior. The two adjacent speeds at label 3 have opposite sign to
  $`a`$ after relabeling.
* Into $`a`$ from the two edges involving an outside label $`k`$, the
  terms add to $`2K_k(x,y)g((2k)y)`$ under the integral on $`F_{12}`$,
  using the corresponding relabeling for each $`k`$. Fold the integration
  by swapping $`y_k,y_3`$. On the retained side $`y_k>y_3`$, the
  difference of the kernels has the sign of
  $`e^{c d_3(x)d_3(y)}-e^{c d_3(x)d_k(y)}`$, where $`c=\rho/s^2`$.
  It is positive. The reverse block follows by self-adjointness.
* Into $`g`$ from $`g`$, the pulled-back kernel on $`F_{1k}`$ before
  folding is
  $`2K_0-K_2-K_3+\sum_{l\in O\setminus\{k\}}K_l`$.
  Indeed each of 2 and 3 contributes one negative copy, while an outside
  neighbor contributes one positive copy. Let $`u=d_3(x)>v=d_2(x)`$
  and $`r=d_3(y)>t=d_2(y)`$. Put $`M(z,h)=e^{czh}`$ and write
  $`\Delta M=M(u,r)M(v,t)-M(u,t)M(v,r)`$. The folded $`K_l`$ terms
  for outside neighbors have sign $`\Delta M>0`$. After removing common
  positive factors, the first three terms fold to
  $`\Delta M+\Delta(M-1)`$. The latter determinant is nonnegative
  by expanding the exponential minus one. Pairing powers $`a>b\ge1`$
  gives positive multiples of
  $`(u^av^b-u^bv^a)(r^at^b-r^bt^a)`$.

There is a positive eigenfunction at $`\rho`$. Take the skew matrix
with $`A_{12}=A_{23}=A_{31}=1`$ and all other independent entries zero.
The rotation field has $`a=2(x_1-x_3)`$ and $`g=x_2-x_3`$, positive
on the indicated interiors. For a symmetric nonnegative kernel $`J`$
and positive eigenfunction $`v`$ at $`\rho`$, the form of
$`\rho I-J`$ at $`h`$ is the integral of

```math
\frac12 J(x,y)v(x)v(y)
\left(\frac{h(x)}{v(x)}-\frac{h(y)}{v(y)}\right)^2
```

against the two reference measures. This identity follows by expansion
using the eigenfunction equation. It gives both the claimed bound and
simplicity by strict positivity. The same proof with only the first
block works for $`q=3`$.

## Which modes are left?

Let $`\mathcal B`$ be the span of the ranges of the commuting products
$`\mathrm{Alt}_{ijk}\mathrm{Alt}_{lm}`$ over five distinct labels.
Here $`\mathrm{Alt}`$ means the orthogonal projection by signed averaging
over permutations of the listed labels. The span is closed, since the
range of the sum of these projections is closed by finite-dimensionality
of the group algebra (the sum has finite spectrum). This is the second
sector in the statement. All its volume variations vanish by equivariance,
since a vector with one entry per label has zero alternating projection
on a triple. Rotations are perpendicular to $`\mathcal B`$ as well.
Indeed in a skew matrix the alternating projection on a triple can only
retain entries with both indices in the triple, fixed by any disjoint swap.

In the first sector $`\mathcal B^\perp`$, suppose an eigenvector at
$`\lambda\ge\rho`$ is orthogonal to translations and rotations.
Its alternating projection on any triple must be invariant under every
swap outside the triple by the definition of $`\mathcal B^\perp`$.
The preceding result therefore forces that projection to vanish.
On a facet $`F_{ij}`$ this says exactly that the cyclic sum for each
triple is zero after aligning the tied labels and keeping all other
coordinates fixed. Indeed the signed average reduces to one third of
this sum because a swap of the two tied labels fixes the point and
reverses the speed.

It follows directly in $`R`$ that the two adjacent contributions for
each $`k`$ combine to the integral of $`K_k f_{ij}`$. Thus
$`Tf`$ on each facet is just $`P f_{ij}`$. By the contraction lemma the
eigenvector must be constant on each facet. Its cyclic sums vanish, so
it is a translation, a contradiction. This proves the unconstrained
claim by compactness. This argument uses the vanishing cyclic sums
only after symmetry projection. In general the individual cross kernel
$`K_k`$ need not be positive semidefinite. Its bilinear form in the
exponent has eigenvalue $`-1/2`$ after removing the factor $`\rho/s^2`$
in the direction with coordinates $`(1,1,-2)`$ on $`i,j,k`$.

In higher dimensions expand in orthonormal Hermite polynomials of the
extra coordinates. [The product formula](https://github.com/1337isnot1337/solved-conjectures/blob/0b0b1fcc79fdda4f4069bd75d494df4caba398fc/research/standard-simplex/TENSORIZATION_BARRIER.md)
replaces $`T`$ by $`\rho^d T`$ in degree $`d`$ and leaves the subtraction
of $`\rho I`$ unchanged. The upper bound by one already proved on
the whole space handles every $`d\ge1`$. Equality occurs only in degree
one times translations, exactly the rotations mixing the simplex span
with the extra coordinates. Only degree zero enters the volume constraints.

## The exact volume correction

Use the subspace of fields $`f_{ij}=h_i-h_j`$, where each $`h_i`$ is a
symmetric function of the list of gaps and $`\sum_i h_i=0`$ pointwise.
This subspace is closed by
$`\sum_{i<j}(h_i-h_j)^2=q\sum_i h_i^2`$. Its triple alternations are zero,
and $`T`$ acts on each $`h_i`$ by the same $`P`$. It contains translations.
Its orthogonal complement is automatically volume preserving, because
the representing fields for linear combinations of the $`m_i`$ are
$`(a_i-a_j)/w`$, in this subspace. Rotations lie in the complement since
the triangle rotations above span the skew matrices annihilating
$`\mathbf1`$ (eliminate each entry off the first row and column with
a triangle through label 1).

Consequently within the first sector the remaining test is just
$`\langle h,(\rho I-P)h\rangle_\nu\ge0`$ for symmetric $`h`$ with
$`\int h\,d\mu=0`$. Write $`h=z-\langle b,z\rangle_\nu`$, where
$`\int z\,d\nu=0`$. The form becomes

```math
\langle z,(\rho I-P)z\rangle_\nu
-(1-\rho)\langle b,z\rangle_\nu^2.
```

The inverse in the statement is bounded on this mean-zero space.
Cauchy–Schwarz in its inverse metric gives the exact test stated above,
since $`z=(\rho I-P)^{-1}b`$ is symmetric. At equality there is one
null direction per independent coefficient vector of sum zero. Above
one there are exactly $`q-1`$ positive directions on this constrained
sector by the same rank-one formula. Equivalently the test quantity is
an absolutely convergent series

```math
D_q(\rho)=\frac{1-\rho}{\rho}
\sum_{n\ge0}\rho^{-n}\langle b,P^n b\rangle_\nu.
```

Any strict positive value of the constrained second variation can be
realized by actual volume-preserving competitors. Approximate the speeds
in the weighted space by smooth compactly supported speeds on the facet
interiors. Correct their first volume errors by fixed bumps of unit
surface integral on the edges of a spanning tree. Their incidence vectors
form a basis of the sum-zero volume space, so corrections tend to zero.
The resulting positive second variation persists. Realize the speeds
by local normal graphs, adding the same bumps with independent parameters.
The implicit function theorem adjusts these parameters to keep all
volumes exactly fixed, with zero first derivatives of the adjustments.
Stationarity leaves the computed second variation unchanged.

## Scope and checks

This gives two separate ways a second-order counterexample could occur.
One can test a single scalar in each $`(q,\rho)`$, or seek a field alternating
on a triple and a disjoint pair. For the latter assertion, if the form is
positive anywhere on $`\mathcal B`$, compactness supplies an eigenvector
above $`\rho`$ there. Some product of the two alternating projections
is nonzero on it and preserves the eigenvalue. For $`q=3,4`$ only the
scalar test remains. No local test rules out a remote better partition.

Self-checks included the angular sign of the cross kernel, the Jacobian
in (1), the folded two-by-two determinants, the volume functional in
the weighted metric and the exact rotation eigenfunctions. The argument
has no independent mathematical review or Lean verification.
