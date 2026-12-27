# A positive-measure rigidity lemma for triples on the sphere

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Let $`x_0,y_0,z_0`$ be linearly independent unit vectors in three
dimensions. Suppose all three pairwise scalar products are nonzero.
At each of the three points project the other two to the tangent plane
and suppose these projections are not orthogonal. For a rotation $`R`$
write $`(x,y,z)=(Rx_0,Ry_0,Rz_0)`$.

**Lemma.** Let $`F,G,H`$ be measurable tangent vector fields on the
unit sphere. On the set of rotations where

```math
F(x)+G(y)+H(z)=0,
\tag{1}
```

all three vectors vanish almost everywhere for Haar measure.

The set on which (1) is assumed need not contain an open set.
The first step below extracts enough regularity on a subset of
positive measure to justify differentiating a fixed-angle incidence
relation. This step is needed when the vectors are measurable choices
from countable sets of possible frequencies.

## 1. Two scalar incidence relations

Suppose there is a positive-measure set $`E`$ of rotations satisfying
(1) with $`F(x)\ne0`$. We can assume the three fields are bounded on
the relevant points by restricting $`E`$. Truncate them elsewhere at the same
bound if needed. All sets can be taken Borel
up to null sets. The hypotheses are symmetric, so this case suffices.

Write $`J_x p=x\times p`$. Since the three vectors are independent,
we can write

```math
z=a x+b y+c\,x\times y
```

with constants and $`c\ne0`$. Taking the scalar product in (1) with
$`z`$ gives

```math
U(x)\cdot y+V(y)\cdot x=0,\qquad
U=(bI-cJ)F,\qquad V=(aI+cJ)G .
\tag{2}
```

Let $`\gamma`$ be the oriented angle in $`x^\perp`$ from the projection
of $`y`$ to that of $`z`$. It is constant on the orbit. The map
$`L_1=bI-cJ`$ on this plane is a positive scalar times rotation
by $`-\gamma`$, by projecting the formula for $`z`$.
Interchanging $`y,z`$ gives a second relation

```math
U'(x)\cdot z+V'(z)\cdot x=0,\qquad U'=L_2 F,
\tag{3}
```

where $`L_2`$ is a positive scalar times rotation by $`\gamma`$, and $`V'`$
is a fixed linear combination of $`H`$ and $`JH`$. In particular
$`L_2 L_1^{-1}`$ has no real eigenvector since $`\gamma`$ is neither zero
nor a right angle modulo $`\pi`$. Both $`L_1`$ and $`L_2`$ are parallel
bundle maps for the spherical connection.

## 2. Extracting a Lipschitz restriction

We show that after restricting $`E`$ to a set of positive measure, $`F`$
is Lipschitz on the corresponding set of first coordinates. This
argument uses boundedness and the two scalar relations only.

Work in a smooth coordinate disk with a smooth oriented orthonormal
frame. Use planar coordinates $`p`$ for $`x`$ and two components $`f(p)`$
for $`F(x)`$. By taking a smaller disk we can use bounded coordinate
derivatives and uniformly nonsingular changes between planar and
tangent coordinates. Write $`D_p`$ for the differential from planar
to tangent coordinates expressed in this frame. In the chart let
$`\theta`$ parametrize the azimuth of the projection of $`y`$ about $`x`$,
and $`E_p`$ be the set of azimuths with the corresponding rotation
in $`E`$. Haar measure is the product of spherical area and uniform
azimuth.

For fixed $`y`$ rotate $`x,z`$ through a small signed angle $`t`$ about
$`y`$. Let $`q`$ be the new first coordinate. When both rotations are in
$`E`$, subtraction in (2) gives

```math
|(U(x(q))-U(x(p)))\cdot y|\le C|q-p|.
```

The projected $`y`$ in the first tangent plane is perpendicular to
$`D_p(q-p)`$ up to an angular error $`O(|q-p|)`$, by differentiating
the rotation at zero. Its length is fixed and positive. Comparing
the frames at $`p,q`$ costs $`O(|q-p|)`$ by boundedness. Thus, with
$`\widehat v=v/|v|`$,

```math
\left|(J D_p\widehat{q-p})\cdot L_1(f(q)-f(p))\right|\le C |q-p|.
\tag{4}
```

Here $`J`$ is the quarter turn in the frame. The same estimate with
$`L_2`$ holds on rotating about $`z`$ with both rotations in $`E`$.
Call these two choices of an edge types 1 and 2, respectively.

For almost every $`p`$ and almost every $`\theta\in E_p`$, zero is a
density point of the times $`t`$ keeping the rotated configuration in
$`E`$, for both choices. This follows by the one-dimensional density
theorem along the two circle actions on the rotation group, or by
Fubini and invariance of Haar measure. Let $`\mathcal A_p`$ and
$`\mathcal B_p`$ be the corresponding sets of limiting unoriented
directions of $`q-p`$ as $`t\to0`$, for the first and second choice.
They are the directions of $`D_p^{-1}(y\times x)`$ and
$`D_p^{-1}(z\times x)`$, in frame coordinates, for the good azimuths.
In particular they both have positive angular measure whenever
$`E_p`$ does, outside a null set of $`p`$.

We give the precise small-scale consequence used below. For either
type and any bounded disk $`V`$ in the plane, the proportion in area
units of exceptions satisfies

```math
\limsup_{r\downarrow0}
\left|\{v\in V:(4)\text{ fails for }q=p+r v\}\right|
\le \left|\{v\in V:[v]\notin\mathcal D_p\}\right|.
\tag{5}
```

Here $`[v]`$ is the unoriented direction of $`v`$, and $`\mathcal D_p`$
denotes the corresponding angular set. For fixed $`p`$, map
$`(\theta,t)`$ to $`q`$ by the chosen rotation about the second or third
point. The first displacement is $`t`$ times a nonsingular linear image
of the unit direction of azimuth $`\theta`$, with a fixed scale and
angular offset. For positive small $`t`$ this map gives polar coordinates
about $`p`$, with Jacobian bounded by $`Ct`$. Indeed its angle map at
$`t=0`$ is a circle diffeomorphism and its radial derivative is bounded
below. The same holds for negative small $`t`$ with the direction reversed.
For each sign the portion with good azimuth and bad rotated point has
area $`o(r^2)`$ in a disk of radius $`O(r)`$ by the density point property
and dominated convergence. For each sign the image of the good azimuths
in rescaled coordinates converges in measure on bounded disks to its
limiting cone. This follows by approximating the angular set in measure
by finite unions of intervals, using the uniform Jacobian bounds in
polar coordinates. The union over the two signs has directions
$`\mathcal D_p`$. This proves (5).

We explain how a finite set of edges turns (5) into a Lipschitz
estimate. First fix a good $`p`$ with positive angular measures. Use
coordinates changed by $`D_p`$ in the following planar construction.
Both angular sets still have positive measure. There are four distinct
planar points $`a_1,\ldots,a_4`$ with the following properties.

* The directions of all edges among the four points except $`a_1a_2`$
  are density directions of the first angular set. The same holds
  for the edges from zero to $`a_3,a_4`$.
* The direction of $`a_1a_2`$ is a density direction of the second set.
* The triangles $`a_1a_3a_4`$, $`a_2a_3a_4`$, $`0a_3a_4`$ are noncollinear.

For existence, take a density direction of the first set as horizontal.
Choose $`a_3,a_4,a_1`$ independently with first coordinates uniform in
$`[1,1.1],[2,2.1],[3,3.1]`$ respectively, and second coordinates uniform
in $`[-s,s]`$. Put $`a_2=a_1+s v`$ for a fixed unit vector $`v`$ in a density
direction of the second set. Every required direction of the first
type lies within $`Cs`$ of horizontal and has a density bounded by $`C/s`$,
by conditioning on first coordinates and one of the second coordinates
when needed. The probability of missing the density directions is $`o(1)`$
as $`s\downarrow0`$. Noncollinearity holds with probability one.
Changing back by $`D_p^{-1}`$ preserves the density point assertions.

Consider the finite linear system given by the left sides of (4)
before absolute values, with $`D_p`$ fixed and the chosen edges.
The unknowns are two real components at each vertex. Its only kernel
is simultaneous translation. Indeed, in the changed coordinates and
with the unknowns multiplied by $`L_1`$, the first type says that
differences of unknowns are parallel to their edges. On a noncollinear
triangle this forces a common dilation plus translation. The triangles
sharing $`a_3a_4`$ have the same dilation. The second type on $`a_1a_2`$
then kills the dilation because $`L_2L_1^{-1}`$ has no real eigenvector.
The same conclusion holds with two labeled vertices at zero, each
joined just to $`a_3,a_4`$, with no edge between the two labels.

This full rank modulo translations is stable. Allow each anchor $`a_k`$
to move in a small disk of radius $`\lambda`$, and both initial labels
to move within distance $`\lambda`$ of zero. Allow also the differentials
at the various starting points of edges to vary slightly from $`D_p`$.
If the variations are small enough, the maximum of the differences of
the unknowns is bounded by a fixed multiple of the maximum of the left
sides in absolute value. This follows by compactness after fixing one
unknown to be zero and normalizing the maximum difference to one.

In the original chart choose disks of radius $`\lambda`$ sufficiently
small. For each directed edge used above take the disk of radius
$`4\lambda`$ about its displacement vector. By the density direction
property, the right side of (5) for each of these disks is
$`o(\lambda^2)`$ as $`\lambda\downarrow0`$. Indeed the relevant angular
window has length $`O(\lambda)`$ and each radial slice has length
$`O(\lambda)`$. Choose $`\lambda`$ so that the bound is less than
$`\pi\lambda^2/1000`$ on all edges. We can perturb the anchor coordinates
and $`\lambda`$ to rational data, retaining stability and a bound of
$`\pi\lambda^2/500`$ by continuity of area under these changes.

We may now choose a single configuration, $`\lambda>0`$, a uniform
bound in the rank estimate, and a positive number $`r_0`$ on a measurable
set $`P`$ of first coordinates of positive area, so that for every
$`p\in P`$, every $`0<r<r_0`$ and every directed edge, the exceptional
area on the left in (5) is at most $`\pi\lambda^2/100`$.
Indeed (5) and the preceding choices give a countable cover of almost
all first coordinates with positive fibers. Use rational configurations
and scales, and a countable family of neighborhoods of matrices on
which the uniform rank estimate holds for arbitrary choices from the
same neighborhood. The exceptional areas can be tested at rational $`r`$
and extended to all $`r>0`$ by continuity, since for fixed $`p`$ they
are integrals of a fixed measurable indicator in $`q`$ over varying disks
divided by $`r^2`$. Take $`P`$ inside the set of positive fibers.

Restrict further to a positive-measure subset $`P_0`$ of density points
of $`P`$ for which, uniformly at sufficiently small $`r`$, the area outside
$`P`$ in a disk of radius $`C_*r`$ is at most $`\pi\lambda^2r^2/100`$, with
$`C_*`$ large enough to include all the anchor disks at scale $`r`$.
For $`p,p'\in P_0`$ close and distinct take $`r=2|p-p'|/\lambda`$.
Choose the four anchors independently and uniformly in the disks
about $`p+r a_k`$ of radius $`\lambda r`$. With positive probability all
lie in $`P`$ and all required inequalities (4) hold, with the two labels
now $`p,p'`$. Each anchor misses $`P`$ with probability at most $`1/100`$.
For each edge, conditional on a starting point in $`P`$, the probability
that (4) fails at the independent target anchor is at most $`1/100`$,
since its disk is contained in the corresponding displacement disk
of radius $`4\lambda r`$ after translation. Direct edges from the labels
toward the anchors. A union bound suffices for all the edges. The
rank estimate now gives $`|f(p)-f(p')|\le C r\le C'|p-p'|`$.
Larger separations are harmless by boundedness.

Restricting $`E`$ to these first coordinates leaves positive measure.
Repeat for the other two coordinates in turn. We have thus obtained
a positive-measure subset of (1) on which all three fields admit
Lipschitz restrictions on their respective coordinate sets. We use
Lipschitz extensions of their components in local frames below.

## 3. Recovering a derivative from a positive set of azimuths

Use local charts small enough for the Lipschitz extensions above.
Write $`d=x\cdot y`$, $`s=\sqrt{1-d^2}`$, $`y=d x+s t`$ for a unit tangent
$`t`$, and $`p=t\times x`$. In this section $`p`$ denotes a tangent vector.
The field $`U`$ is differentiable at almost every relevant $`x`$ by
Rademacher's theorem. Differentiate (2) along rotation around the fixed
$`y`$. At time zero the velocity of $`x`$ is $`s p`$. The derivative vanishes
at almost every configuration in the restricted $`E`$, since zero is
a density point of admissible times. Writing $`A=\nabla U`$ for the
covariant derivative gives

```math
s^2 t\cdot A p-ds\, U\cdot p+s V(y)\cdot p=0.
\tag{6}
```

The normal part of the ambient derivative of $`U`$ is $`-s(U\cdot p)x`$.
There is a corresponding identity for (3) with the analogous constants,
$`t',p'`$ and $`A'=\nabla U'`$. In a common frame
$`A=L_1 M`$ and $`A'=L_2 M`$ where $`M=\nabla F`$.

The two families of scalar measurements of $`M`$ in (6) determine it
even on a set of azimuths of any fixed positive measure. Indeed a
matrix in the kernel satisfies

```math
t\cdot L_1 M p=t'\cdot L_2 M p'=0
```

on that set. These are trigonometric polynomials in the azimuth, so
they vanish everywhere. Thus $`L_1 M`$ and $`L_2 M`$ are each scalar
matrices, since they send every vector into its own span. This forces
$`M=0`$. The inverse bound for the supremum of the two measurements is
uniform over sets of measure at least $`\beta>0`$. Otherwise a sequence
of unit matrices would have a limiting unit matrix with measurements
arbitrarily small simultaneously on sets of measure at least $`\beta`$.
By uniform convergence their common zero set would have measure at
least $`\beta`$.

Discard null sets so both derivative identities hold on the retained
configurations. By restricting the first coordinates to a further
positive-measure set, we may assume each two azimuth fibers intersect
in measure at least $`\beta>0`$. Indeed first bound their measures below
by $`2\beta`$ and then use separability in the integral norm of the fiber
indicators to bound their pairwise distance by $`\beta`$. At common
azimuths the two right-hand data for $`M`$ differ by at most $`C|x-\tilde x|`$
between points $`x,\tilde x`$ of this restriction, by the Lipschitz
bounds and smooth variation of the frames and of $`y,z`$. The measurements
of the matrix components use the same $`t,p,t',p'`$ in those frames.
The inverse bound proves that the components of $`M`$ on this set are
Lipschitz. Extend those components as Lipschitz functions to the chart,
keeping $`A=L_1 M`$ and $`A'=L_2 M`$.

## 4. A second differentiation

Along the rotation about $`y`$, write $`v`$ for the velocity and $`a`$ for
the covariant acceleration of $`x`$. They equal $`s p`$ and $`ds t`$ at the
given point. Differentiate the first derivative identity once more,
using the extensions of $`A`$ and $`U`$. This is valid almost everywhere
in the latest restricted set, again by the density of admissible times
and Rademacher's theorem for the extensions. At the base point the
actual covariant derivative of $`U`$ is $`A`$. No differentiability of
the original fields outside the chosen sets is used.

Explicitly, the first derivative vector for $`U`$ is represented along
the curve by $`A v-(U\cdot v)x`$. Its ambient derivative at the base
point is

```math
(\nabla_v A)v+A a-(U\cdot v)v
  -\big(2v\cdot A v+U\cdot a\big)x.
```

Dot with $`y`$ and add the second derivative of $`V(y)\cdot x`$, which
is $`V(y)\cdot(d y-x)=U\cdot y`$ by tangency and (2). We obtain

```math
s^3\big(t\cdot(\nabla_p A)p+U\cdot t\big)
+ d s^2\big(t\cdot A t-2p\cdot A p\big)=0.
\tag{7}
```

For almost every retained $`x`$ this holds for positive measure of
azimuths, hence for all azimuths by the trigonometric polynomial
identity. Taking the even part under $`t\mapsto-t`$ and using $`ds\ne0`$
gives $`t\cdot A t=2p\cdot A p`$. Interchanging the perpendicular
directions shows both quadratic forms vanish. Thus $`A`$ is skew.
The same argument from (3) gives skewness of $`A'`$. Since in dimension
two the skew matrices are multiples of $`J`$ and $`L_2L_1^{-1}`$ is not
scalar, both matrices must vanish.

The Lipschitz extension of $`A`$ has zero derivative at almost every
point of this positive-area zero set, by differentiability and the
density theorem. Consequently $`\nabla A=0`$ there. The odd part in
(7) now gives $`U\cdot t=0`$ for every tangent direction. This contradicts
$`F(x)\ne0`$ and proves the lemma.
