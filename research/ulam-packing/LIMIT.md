# Dependencies forced by a constant-width counterexample

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Consider three-dimensional bodies of constant width two converging to
the unit ball $`B`$. The six oblique contacts of a hexagonal close packing
are the unit vectors

```math
x_i^\pm=y_i\pm \sqrt{2/3}\,e_3,\qquad i=1,2,3,
```

where $`y_1,y_2,y_3`$ form a horizontal equilateral triangle of side one
centered at zero. Enumerate the six vectors in any order as
$`x_1,\ldots,x_6`$. No two are parallel. At each of these contacts we
will magnify the support function in its tangent plane. A failure to
improve on the density of the sphere forces specific correlations
between the six resulting functions.

Write $`\delta_{\rm DL}`$ for supremal packing density using translations
and point inversions on two cosets of a lattice, and put
$`\delta_0=\pi/\sqrt{18}`$. Translate each body $`K_n`$ to remove the
degree-one harmonic of its support function $`1+w_n`$. Then $`w_n`$ is odd.
Use the scale

```math
d_n=1-\left(\frac{|K_n|}{|B|}\right)^{1/3}.
```

**Theorem.** Suppose $`K_n\to B`$ in Hausdorff distance, $`d_n>0`$, and

```math
\limsup_{n\to\infty}
\frac{\delta_{\rm DL}(K_n)/\delta_0-1}{d_n}\le0.
\tag{1}
```

With $`R`$ a uniform rotation and $`u_i=Rx_i`$, take the six random functions
on $`u_i^\perp`$ defined by

```math
\phi_{n,i}(z)=d_n^{-1}w_n(\exp_{u_i}(\sqrt{d_n}\,z)).
\tag{2}
```

Here $`\exp`$ is the spherical exponential map. The joint laws, including
$`R`$, are relatively compact for convergence in distribution with local
$`C^1`$ convergence of the functions. Every limit is invariant under
simultaneously translating the six arguments by

```math
z_i\longmapsto z_i+h\times u_i,\qquad h\in\mathbb R^3,
\tag{3}
```

with $`R`$ fixed. In its ergodic decomposition under (3), the six functions
are pairwise independent in almost every component. But **on a set of
components of probability at least $`2/5`$ their joint law is not the
product of the six marginals**.

In each of those nonproduct components, up to a null set, there is a
subset $`I`$ of at least three indices and a nonzero frequency
$`\xi_i\in u_i^\perp`$ of each corresponding marginal translation action
such that

```math
\sum_{i\in I}u_i\times\xi_i=0.
\tag{4}
```

A frequency means that some nonzero square-integrable function of the
whole random field is multiplied by $`\exp(\mathrm i\,\xi_i\cdot v)`$
under translation by $`v`$. This is a condition on the field's translation
action. The value of the field at the origin need not itself have a
spectral atom there.

The conclusion excludes, for instance, a sequence satisfying (1) whose
limit has almost surely weakly mixing marginal translation actions in
the ergodic components. It leaves open correlated oscillations. We do
not prove the comparison for all nearby constant-width bodies.

## 1. Uniform bounds from the contacts

Use the constructions in Sections 1 and 2 of
<https://github.com/1337isnot1337/solved-conjectures/blob/b6dc31590a17b768130c38a576412df5da54568f/research/ulam-packing/UNIFORM.md>
and Section 4 of
<https://github.com/1337isnot1337/solved-conjectures/blob/123986467d5a52b954063ab65606d0bc00b9dc55/research/ulam-packing/RADIAL.md>.
For now omit the index $`n`$. Put $`W(R)=\sum_i w(Rx_i)`$. The horizontal
contact values average to one by constant width. The construction using
supports therefore gives density at least

```math
\delta_0\left(\frac{1-d}{1+W(R)/12}\right)^3.
```

A half turn about the original vertical axis sends the six oblique
vectors to their negatives as a set. Hence both signs of $`W`$ are
available. By (1),

```math
\|W\|_\infty\le (12+o(1))d,\qquad \|w\|_\infty\le Cd .
\tag{5}
```

For the second inequality use the same inverse argument as in Section 1
of the first reference, now on continuous odd functions with degree
one removed. Conditional expectation of $`W`$ given one oblique direction
is $`Sw=(I+A)w`$ there, since the omitted horizontal terms cancel.
The square of $`A`$ is compact in the uniform norm. Its integrable
zonal kernels can be approximated in operator norm by continuous ones,
using the integral norm of the kernel error. Continuous kernels send
the unit ball to uniformly bounded equicontinuous functions. If $`S`$
were not bounded below, a sequence of unit vectors $`w`$ with $`Sw\to0`$
would have a uniformly convergent subsequence by
$`w-A^2w=(I-A)Sw`$. The limit would be a unit vector killed by $`S`$,
excluded by the nonvanishing of the harmonic multipliers away from
degrees one and two cited there.

Since $`1\pm w`$ are support functions, in the sense of quadratic forms

```math
-I\le \nabla^2 w+w I\le I.
\tag{6}
```

The gradient and Hessian here are spherical. The bounds hold almost
everywhere and $`w`$ is $`C^{1,1}`$. Indeed one can smooth by convolution
on rotations with a smooth probability approximate identity. This
preserves both support conditions and gives (6) for smooth functions
by convexity of their homogeneous extensions. Their bounded values
and Hessians give bounded gradients along geodesics, hence compactness
in $`C^1`$ and a Lipschitz bound on the gradient of the limit. Combining
(5) and (6) on geodesic intervals of length $`\sqrt d`$ gives
$`\|\nabla w\|_\infty\le C\sqrt d`$.

By the volume formula for constant width, Theorem 2 of Anciaux and
Guilfoyle at <https://arxiv.org/pdf/0906.3217>, with probability
measure $`\sigma`$ on the sphere,

```math
(1-d)^3=1+3\int\left(w^2-\frac12|\nabla w|^2\right)d\sigma .
```

Consequently

```math
d^{-1}\int|\nabla w|^2\,d\sigma\ \longrightarrow\ 2.
\tag{7}
```

## 2. The limiting action and the inequalities on the fields

For a fixed ambient space, extend each function in (2) to all of
$`\mathbb R^3`$ by projecting the argument to $`u_i^\perp`$. On bounded
sets these functions and first derivatives are uniformly bounded and
the derivatives are equicontinuous, by (5), (6) and the gradient bound.
Indeed in the rescaled exponential coordinates the first differential
of the chart divided by $`\sqrt d`$ tends to the tangent inclusion on
compact sets, and the second differential is $`O(d)`$ there. The latter
contributes $`O(\sqrt d)`$ to the Hessian after division by $`d`$.
The diagonal compactness criterion gives relative compactness of
the laws. Each limiting field is bounded and has gradient Lipschitz
constant at most one, by (6). By (7) it satisfies

```math
\mathbb E|\nabla\phi_i(0)|^2=2.
\tag{8}
```

For fixed $`h`$, replace $`R`$ by $`\exp(\sqrt d\,[h]_\times)R`$, where
$`[h]_\times z=h\times z`$. The new base directions differ from the old
ones by $`\sqrt d\, h\times u_i+O(d)`$. At bounded $`z`$, the point used
by the new chart and the point used by the old chart at $`z+h\times u_i`$
are at distance $`O(d)`$, uniformly in $`R`$. The rescaled value error
tends to zero by the gradient bound. The new rotation has the same law
and converges in distance to the old one. This proves invariance under
(3), since point evaluations on countable dense sets determine the
laws. The conditional law of the individual ambient field $`\phi_i`$
given $`R`$ depends only on $`u_i`$. This property persists from (2)
because averaging any continuous test function of $`R`$ over the fiber
of $`R\mapsto Rx_i`$ gives a continuous function of $`Rx_i`$.

For a bounded field $`\phi`$ on a plane write

```math
S(\phi)=\sup_z\{\phi(z)-|z|^2/2\},\qquad
I(\phi)=\inf_z\{\phi(z)+|z|^2/2\}.
```

The limiting law satisfies almost surely

```math
\sum_i S(\phi_i)\le12,\qquad \sum_i I(\phi_i)\ge-12.
\tag{9}
```

To see this, write $`f=\rho_K-1`$. It is $`O(d)`$ uniformly by (5).
The half difference body is $`B`$, so all horizontal radial errors vanish.
In the radial-contact construction the correction to the contact
average is $`O(d^{3/2})`$. In fact we can use $`\tau=Cd`$ there, with
the absolute errors at the contacts bounded by $`Cd`$. The construction
and its cell volume estimate require only these radius bounds, with
the density numerator now $`(1-d)^3`$. Thus (1) gives
$`\sum_i f(u_i)\ge-(12+o(1))d`$ uniformly. For fixed $`z\in u_i^\perp`$,

```math
\rho_K(u_i)\le
\frac{1+w(\exp_{u_i}(\sqrt d\,z))}{\cos(\sqrt d\,|z|)} .
```

Use this at the six contacts with arbitrary bounded test arguments,
subtract one at each and divide by $`d`$. Passing to the limit gives
the lower bound for the sum of the infima. More explicitly we may
project six rational ambient vectors to the six planes, take the
countable intersection of the resulting almost sure inequalities,
then use continuity. Apply the same argument to the six antipodal
contacts available by the half turn. Oddness changes the signs of
the field values when the test arguments are negated. This gives the
upper bound in (9).

## 3. Two estimates for a stationary field in the plane

Let $`\phi`$ be a random field with a translation-invariant law,
uniformly bounded with gradient Lipschitz constant at most one.
Let $`m,M`$ be the essential infimum and supremum of $`\phi(0)`$ and put
$`A=(M-m)/2`$ and $`e=\mathbb E|\nabla\phi(0)|^2`$. Then

```math
A\ge\frac32 e,\qquad
\mathbb E\big(S(\phi)-I(\phi)\big)=e.
\tag{10}
```

Stationarity and continuity give $`m\le\phi(z)\le M`$ simultaneously
for all $`z`$ almost surely. We can assume smoothness by mollifying in
the plane. The mollifications are stationary with the same bounds on
values and gradient Lipschitz constant. Their values and gradients
converge uniformly, since the gradients are uniformly bounded by
Taylor's formula and the value bounds. The two conclusions pass to
the limit using the original $`m,M`$ throughout.

Below drop the argument when evaluating at zero. For a smooth
mollification put $`p=\nabla\phi`$, $`H=\nabla^2\phi`$. We have

```math
\mathbb E\det H=0,\qquad
\mathbb E |p|^2\det H=0.
\tag{11}
```

Indeed for $`G(a,b)=1`$ or $`a^2+b^2`$ put
$`J(a,b)=\int_0^aG(s,b)\,ds`$. The Jacobian determinant of
$`(J(p_1,p_2),p_2)`$ is $`G(p_1,p_2)\det H`$. It is the divergence of
$`J(p_1,p_2)(\partial_2 p_2,-\partial_1 p_2)`$. Its expectation is zero
by stationarity, since for fixed mollification all derivatives used
here are bounded.

Set $`Z=\phi-(M+m)/2`$. Testing at $`z=\pm p(0)`$ with Taylor's
inequality gives $`|Z|\le A-|p|^2/2`$. The two positive semidefinite
matrices $`I_2\pm H`$ have nonnegative determinants, so
$`|\mathop{\mathrm{tr}}H|\le1+\det H`$. Integration by parts in expectation
is justified as in (11). Hence

```math
e=-\mathbb E[Z\mathop{\mathrm{tr}}H]
\le\mathbb E[(A-|p|^2/2)(1+\det H)]=A-e/2.
```

For the second identity in (10), replace the quadratic penalty by
$`|z|^2/(2t)`$ for $`0<t<1`$, calling the resulting values $`S_t,I_t`$.
The maximizing and minimizing points $`z_+,z_-`$ are unique by strict
concavity or convexity and satisfy $`z_\pm=\pm t p(z_\pm)`$. The
derivative of $`S_t-I_t`$ equals
$`(|p(z_+)|^2+|p(z_-)|^2)/2`$ by differentiating at the stationary
points. These derivatives are bounded by the gradient bound.

By stationarity and a change of variables,

```math
\mathbb E|p(z_\pm)|^2
=\mathbb E\big[|p(0)|^2\det(I_2\mp t H(0))\big].
```

Indeed center the penalty at $`x`$ and average over a large disk in
$`x`$. The change of variables is $`x=z\mp t p(z)`$, a diffeomorphism
by strong monotonicity and the contraction mapping theorem. It moves
each point a bounded distance. Replacing the inverse image of the disk
by the disk changes the normalized integral by a quantity tending to
zero, since the integrands are bounded and the discrepancy lies in an
annulus of bounded thickness. Taking expectations yields the identity.
The average of the two determinants is $`1+t^2\det H`$. Now (11) gives
a constant derivative $`e`$ for $`\mathbb E(S_t-I_t)`$. At $`t\downarrow0`$
the difference tends to zero by the gradient bound. At $`t\uparrow1`$
it tends to $`S-I`$ by compactness of the possible optimizing points.
This proves (10).

## 4. Generic lines and pairwise independence

Decompose the limiting law into ergodic components for (3). We use the
standard ergodic decomposition theorem, for instance Theorem 5.12 of
Kechris at <https://www.pma.caltech.edu/documents/7948/CBER.pdf#page=52>
for the countable rational subgroup. The field spaces have the local
$`C^1`$ topology and are standard Borel spaces. Invariance of probabilities
extends from the rational subgroup by continuity of the action.
Invariance of $`L^2`$ functions extends by strong continuity, first
checked on bounded continuous functions and then by density. Thus the
same decomposition and its uniqueness apply to the full action.

In almost every component $`R`$ is fixed. Each marginal is ergodic
for the plane translations because it is a factor of the ergodic
action (3) and $`h\mapsto h\times u_i`$ is onto $`u_i^\perp`$.

For any ergodic plane action as here, at most countably many unoriented
lines act nonergodically. Indeed the mean-zero invariant subspaces in
$`L^2`$ for distinct lines are orthogonal. The orthogonal projection onto
one commutes with translations along the other. If the input is fixed
by the other line, the projection is invariant under both lines, hence
constant since they span the plane. Its mean is zero, so it vanishes. Separability now
gives countability.

It follows that for almost every component, for every $`j\ne i`$,
translations of field $`i`$ along $`u_j\times u_i`$ act ergodically.
Here it is important that the line and the marginal component may
both be random. Project the entire action to the pair $`(R,\phi_i)`$.
The distribution of its ergodic components is the pushforward of
the joint component distribution by uniqueness of decomposition.
Before decomposition the conditional field law given $`R`$ depends
only on $`u_i`$, as shown in Section 2. The action on this factor also
depends only on $`u_i`$. Thus its decomposition given $`R`$ depends only
on $`u_i`$ apart from the fixed rotation label. Equivalently, apply
the Borel decomposition map on $`(u_i,\phi_i)`$ and keep $`R`$ fixed in
each component. Conditional on $`u_i`$ and the marginal component,
the other direction $`u_j`$ still has uniform azimuth about $`u_i`$.
The exceptional lines therefore have probability zero. The event
of line ergodicity is measurable, for example by testing convergence
of time averages to the integral in $`L^2`$ for a countable dense
collection of continuous observables, using the mean ergodic theorem.

In such a component, average along $`h=t u_j`$. This fixes field $`j`$
while acting ergodically on field $`i`$. Consequently the conditional
expectation of any bounded observable of field $`j`$ given field $`i`$ is
constant. This is the asserted pairwise independence.

## 5. The fraction of dependent components

In an ergodic component write $`A_i,e_i`$ for the half range and energy
of each marginal as in (10). Set $`E=\sum_i e_i`$.
Condition (9) on field $`i`$. By pairwise independence, all other
terms in each sum are replaced by their means. Since
$`S(\phi_i)\ge\phi_i(0)`$ and $`I(\phi_i)\le\phi_i(0)`$, taking the upper
and lower essential endpoints and subtracting gives

```math
2 A_i+\sum_{j\ne i} e_j\le24 .
```

Summing and using $`2 A_i\ge3 e_i`$ yields $`8E\le144`$, or $`E\le18`$.
If the full law in the component is a product, the essential suprema
of the six values at zero add, and so do their essential infima.
By (9) their sum is between $`-12`$ and $`12`$. Thus
$`3E\le 2\sum_i A_i\le24`$, or $`E\le8`$ in a product component.
By (8) the mean of $`E`$ over components is $`12`$. The probability $`p`$
of a nonproduct component therefore satisfies
$`12\le8(1-p)+18p`$, proving $`p\ge2/5`$.

## 6. The frequency relation

Work in one of the nonproduct components satisfying Section 4. Choose
a minimal subset $`I`$ whose joint law is not a product, so $`|I|\ge3`$.
Fix $`i\in I`$ and let $`Y`$ be the other fields of this subset. They
have a product marginal by minimality. For some bounded centered
observable $`b`$ of field $`i`$ the conditional expectation
$`F=\mathbb E[b\mid Y]`$ is nonzero, since otherwise field $`i`$ would
be independent of $`Y`$. It belongs to the tensor product of the
mean-zero subspaces of all fields in $`Y`$, since conditioning on any
proper subset of $`Y`$ gives zero. It is invariant under $`h=t u_i`$
because this action fixes field $`i`$.

We recall why such an invariant tensor is in the closed span of
products of eigenfunctions of the respective line actions. Fix one
factor and view the tensor as a Hilbert–Schmidt operator from the
conjugate Hilbert space of all the other factors to this factor.
Invariance makes it intertwine the two one-parameter unitary groups.
The product of the operator with its adjoint is compact, positive
and commutes with the group on the chosen factor. Its positive
eigenspaces are finite dimensional and invariant, hence spanned by
simultaneous eigenfunctions of the group by commutativity. Their
closed span contains the range of the operator. Apply this to every
factor to get the assertion. In particular there is a product $`P`$
of centered line eigenfunctions with nonzero inner product against $`F`$.

By line ergodicity from Section 4 each such eigenspace is one
dimensional. The modulus of an eigenfunction is invariant, and two
normalized eigenfunctions of the same character have invariant
quotient. Hence commuting plane translations act on the same line
by a continuous character, with some nonzero plane frequency $`\xi_j`$
for each $`j\in I\setminus\{i\}`$. Under (3), $`P`$ has frequency

```math
\eta=\sum_{j\in I\setminus\{i\}}u_j\times \xi_j
```

by the scalar triple product. The conditional expectation of $`P`$
given field $`i`$ is nonzero by the chosen inner product, is centered
by the product marginal, and has this same character because conditional
expectation commutes with the action. Ergodicity thus implies
$`\eta\ne0`$. Its character is trivial along $`u_i`$, so this conditional
expectation is a plane eigenfunction of field $`i`$ for a frequency
$`\xi'_i`$ with $`u_i\times\xi'_i=\eta`$. Conjugating it gives
$`\xi_i=-\xi'_i`$, proving (4).
