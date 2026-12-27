# Radial contacts for asymmetric bodies close to a ball

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3036.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
An independent OpenAI Codex session checked this argument on 27 December 2026.

Let $B$ be the Euclidean unit ball in dimension three. Write $|K|$ for
volume, $D=(K-K)/2$ for the half difference body, and
$\delta_0=\pi/\sqrt{18}$. Define

```math
G(K)=\frac{|D|}{|K|}-1,\qquad
d(K)=\inf_E\frac{|K\mathbin{\triangle}E|}{|K|},
```

where $E$ ranges over ellipsoids of volume $|K|$. The first quantity is
nonnegative by Brunn–Minkowski. Both quantities are affine invariant.

**Theorem.** There are absolute positive constants $\epsilon,c,\kappa$,
with $\kappa<1/2$, such that any convex body $K$ admitting an invertible
affine image between $(1-\epsilon)B$ and $(1+\epsilon)B$ has a
double-lattice packing of density at least

```math
\delta_0\left(1+c\,d(K)-\left(\frac12-\kappa\right)G(K)\right).
\tag{1}
```

This theorem permits arbitrary nonsmooth bodies, including polytopes.
The packing uses translations and point inversions, so reflections are
allowed. In particular, the density exceeds the ball density when
$d(K)>0$ and $G(K)$ is sufficiently small compared with $d(K)$.
The estimate leaves open the case where the deficit term dominates.

For comparison, using only translates of $K$ at the centers of a
lattice packing of $D$ gives the density of that packing divided by
$1+G(K)$. In (1) we pay less than half the first-order cost of that
volume change. The difference comes from the contacts between a copy
and an inverted copy. They measure $K$ directly.

We use the contact set $X$, its horizontal subset $X_h$, its six
oblique vectors $X_o$ and the cell construction in Sections 1 and 2 of
https://github.com/1337isnot1337/solved-conjectures/blob/b6dc31590a17b768130c38a576412df5da54568f/research/ulam-packing/UNIFORM.md.
In particular, the proof of (1) there gives an absolute $\gamma>0$ with

```math
\left\|\frac1{12}\sum_{x\in X} w(Rx)\right\|_{L^1(R)}
\ge \gamma\lVert w\rVert_1
\tag{2}
```

whenever $w$ has zero moments of degrees zero, one and two. Indeed
conditional expectation on one oblique vector contracts the integral
norm. Rotations and directions always have probability measure.

## 1. A convex hull bound

Suppose $P,Q$ contain zero in their interiors, put
$H=\mathrm{conv}(P\cup Q)$ and suppose $H$ lies in both $bP$ and $bQ$
for $b\ge1$. Then

```math
(|H|-|P|)+(|H|-|Q|)\le 3b^4 |P\mathbin{\triangle} Q|.
\tag{3}
```

First take polytopes. Triangulate each facet of $H$ using its vertices.
For a point $x$ of such a triangle, define

```math
F(x)=\|x\|_P-1,\qquad J(x)=\|x\|_Q-1,
```

using the Minkowski gauges. These are convex and between zero and
$b-1$ on the triangle. Color each vertex by a body to which it belongs,
breaking ties arbitrarily. If a triangle has one color, the corresponding
function vanishes throughout it. Otherwise, after interchanging the
bodies if necessary, there is an edge on which $F=0$ and an opposite
vertex on which $J=0$.

We claim that on each triangle the integral of $F+J$ is at most three
times that of $|F-J|$. Join each point of the edge to the opposite
vertex, parametrizing the segment from the edge by $0\le s\le1$.
The area weight along each segment is proportional to $1-s$.
On such a segment $F$ increases weakly and $J$ decreases weakly.
If they meet at zero, their minimum vanishes everywhere. Otherwise,
at a crossing $0<r<1$ with common value $a>0$, compare them with

```math
F_0(s)=a\,s/r,\qquad J_0(s)=a(1-s)/(1-r).
```

On either side of $r$, convexity makes the smaller function at most its
linear comparison and the larger at least its linear comparison.
Consequently the minimum can only decrease and the absolute difference
can only increase. Since the sum equals twice the minimum plus the
absolute difference, it suffices to prove the assertion for the two
linear functions. After rescaling by $r(1-r)/a$, their sum and absolute
difference integrated against $2(1-s)$ are respectively

```math
(1+r)/3,\qquad (1-3r+6r^2-2r^3)/3.
```

Three times the second minus the first has numerator
$2-10r+18r^2-6r^3$. For $r\le1/2$ this is at least
$2-10r+15r^2>0$. For $r\ge1/2$ it is at least
$2-10r+12r^2=(2r-1)(6r-2)\ge0$. This proves the claim.

In the cone over the triangle, the radial fractions occupied by $P$
and $Q$ are $1/(1+F)$ and $1/(1+J)$. The associated volume fractions
are their cubes averaged with uniform triangle area, by the cone
Jacobian. The magnitude of the derivative of $(1+s)^{-3}$ for
$0\le s\le b-1$ lies between $3b^{-4}$ and $3$. Applying these bounds
to the integral claim and summing cones gives (3). For general bodies
approximate both by polytopes in Hausdorff distance, using bounds
$b+o(1)$ and continuity of volumes and symmetric differences.

## 2. Measuring the difference between the two sorts of contact

Make an affine change so that $K$ has centroid zero, volume $|B|$ and a
scalar second moment matrix. These changes preserve the admissible
packing class. If $K$ initially lies between $(1\pm\epsilon)B$, the
centering, volume normalization and determinant-one normalization by the
inverse square root of the covariance converge uniformly to the identity
as $\epsilon\to0$. This follows by integrating the moments over the
bounding annulus. Thus we may assume $K$ and $D$ lie between
$(1-\tau)B$ and $(1+\tau)B$ with $\tau$ arbitrarily small. In what
follows all implicit constants are absolute.

Use the radial functions to define

```math
f=\rho_K-1,\qquad g=\rho_D-1,\qquad
q=g-f_{\rm ev},\qquad L=\lVert f\rVert_1,
```

where the subscripts $\mathrm{ev}$ and $\mathrm{od}$ denote even and
odd parts. Since the midpoint of the two boundary points on the same
ray of $K$ and $-K$ lies in $D$, we have $q\ge0$. Bars denote spherical
means. In particular,

```math
0\le \bar q\le C\lVert f_{\rm od}\rVert_1,\qquad
\lVert g\rVert_1\le C L.
\tag{4}
```

Indeed, $D$ is contained in $H=\mathrm{conv}(K\cup(-K))$. Hence
$`\bar q\le\int(\rho_H-\rho_K)\,d\sigma`$. The right-hand side is
bounded by a constant times $|H|-|K|$, by radial integration and the
bounds on the radii. Apply (3) with $P=K,Q=-K$ and $b\le2$, and
use $|K\mathbin{\triangle}(-K)|\le C\lVert f_{\rm od}\rVert_1$ by the
same integration. The second inequality in (4) follows from the first.

The moments of $f$ of orders zero, one and two are $O(\tau L)$. In fact
the constant moment of $(1+f)^3-1$ vanishes, the degree-one moments of
$(1+f)^4$ vanish, and the degree-two moments of $(1+f)^5$ vanish by
the three normalizations. Expanding the powers proves the assertion.
Since $`G=G(K)=\int (1+g)^3\,d\sigma-1`$, (4) also gives

```math
\bar f=O(\tau L),\qquad
\bar q=G/3+O(\tau L),\qquad
G\le C L,\qquad d(K)\le C L.
\tag{5}
```

For the last inequality take $E=B$.

## 3. The contact average cannot be constant

For a function $w$ on the sphere write $Tw(R)$ for its average on $RX$.
Set

```math
U(R)=\frac1{12}\left(\sum_{x\in X_o} f(Rx)+
                         \sum_{u\in X_h} g(Ru)\right)
    =Tf(R)+\frac1{12}\sum_{u\in X_h}q(Ru).
```

The equality uses the antipodal pairs in $X_h$. The mean of $U$ is
$\bar f+\bar q/2$. We show that for some absolute $\beta>0$,

```math
\lVert U-\bar U\rVert_1\ge\beta L.
\tag{6}
```

Let $P$ be the half turn about the vertical axis. Then $PX=-X$ and
$PX_h=X_h$. Thus $(U(R)-U(RP))/2=Tf_{\rm od}(R)$. From the triangle
inequality and (2), after removing the degree-one component, it follows
that

```math
\lVert U-\bar U\rVert_1\ge
\gamma\lVert f_{\rm od}\rVert_1-O(\tau L).
```

Here and below the integral norms of the discarded finite harmonic
projections are $O(\tau L)$ by the moment bounds. Also
$\lVert Tf-\bar f\rVert_1\ge\gamma L-O(\tau L)$ by (2). Subtracting
the centered horizontal contribution, whose norm is at most $\bar q$
by nonnegativity, gives

```math
\lVert U-\bar U\rVert_1\ge
\gamma L-C\lVert f_{\rm od}\rVert_1-O(\tau L).
```

A positive linear combination cancels the odd norm, proving (6) for
sufficiently small $\tau$.

## 4. Building the packings

All directions below are in the chosen frame, so we suppress $R$ in
the notation. Unlike supporting distances, radial distances can change
when a center displacement tilts. Put

```math
M(R)=\sum_{x\in X_o}|f(Rx)|+\sum_{u\in X_h}|g(Ru)|.
```

For an absolute constant $C_0$ fixed below, put $s=C_0\sqrt{\tau}M(R)$.
Use the linear system of Section 2 of
https://github.com/1337isnot1337/solved-conjectures/blob/b6dc31590a17b768130c38a576412df5da54568f/research/ulam-packing/UNIFORM.md
with horizontal half-widths $\rho_D(u)+s$ and oblique values
$\rho_K(x)+s$. These twelve data need not be values of one support
function. The determinant estimate there is purely algebraic and gives
mean cell volume at most

```math
4\sqrt2\,(1+U(R)+s)^3.
\tag{7}
```

Here is why the cell is admissible. For a nearest neighbor in direction
$z$, let $2p$ be its new center displacement from the copy of $K$ at
zero. The equations give

```math
p\cdot z=\rho_J(z)+s,\qquad |p-z|\le C(M(R)+s),
```

where $J=D$ for a horizontal neighbor and $J=K$ otherwise. The second
bound follows since the fixed linear systems are nonsingular at the
ball and the displacements depend linearly on the data. Two copies of
$K$ at displacement $2p$ have disjoint interiors if $p$ is outside the
interior of $D$. For $K$ and $-K$ the corresponding forbidden body for
$p$ is $K$, because $K-(-K)=2K$.

For either $J$, the Lipschitz constant of $\rho_J$ on the sphere is
$O(\sqrt{\tau})$. Indeed, $1/\rho_J$ is the support function of the
polar body, whose inner and outer radii are $1+O(\tau)$. At any
support point its component perpendicular to the supporting normal is
$O(\sqrt{\tau})$ by Pythagoras. Evaluating a support point at two
directions a geodesic distance $a$ apart, then reversing them, bounds
the absolute support difference by $C(\sqrt{\tau}a+a^2)$. Subdivide
the arc and take the limit to remove the quadratic term. Taking the
reciprocal preserves the bound.

Choose $C_0$ greater than twice the absolute constant
in the resulting estimate

```math
\rho_J(p/|p|)\le \rho_J(z)+C\sqrt{\tau}(M(R)+s)
```

and then take $\tau$ so small that $C_0\sqrt{\tau}\le1$. Thus
$|p|\ge p\cdot z\ge\rho_J(p/|p|)$. All other pairs remain separated
by the same finite-coefficient argument as for the support construction.
This proves (7) for every frame.

## 5. Choosing the orientation

By (4), the mean of $M$ is $O(L)$. For $L>0$, average
$U-\bar U+s$ over the set where $U<\bar U$, initially without dividing
by its measure. The integral is at most

```math
-\tfrac12\lVert U-\bar U\rVert_1+C\sqrt{\tau}L
\le -\beta L/4
```

for sufficiently small $\tau$. Dividing by a number at most one
preserves this upper bound. By (5) some frame therefore satisfies

```math
U+s\le \bar f+\bar q/2-\beta L/4\le G/6-\beta L/8.
```

The same final inequality holds for a ball. Since $|K|=|B|$, (7) and
the tangent line to $(1+x)^{-3}$ at zero give a density ratio to the
ball of at least

```math
1-G/2+3\beta L/8.
```

By (5) we can use half of the positive term to dominate $`c\,d(K)`$ and
the other half to dominate $\kappa G$, for absolute positive $c,\kappa$
with $\kappa<1/2$. This proves (1).

## 6. When only the odd part has controlled curvature

Assume the near-ball hypothesis of the theorem. Normalize
$K$ as in Section 2 and write $h=h_K$ and $o=(h(u)-h(-u))/2$, viewed
as a homogeneous function. There is an absolute $\eta_0>0$ such that if

```math
\eta_0 |u|+o(u) \quad\text{is convex on }\mathbb R^3,
\tag{8}
```

the packing has density at least $\delta_0$, strictly greater unless the
original body is an ellipsoid. No smoothness condition on the even part
is required. For instance (8) holds if the normalized body is the sum
of a centrally symmetric body and a body of constant width at most
$2\eta_0$. Translations just add linear functions to (8). The centrally
symmetric summand may be a polytope. Adding a positive-width summand to
a body with a facet does not remove that facet.

For smooth $o$, (8) is equivalent to the restriction of its homogeneous
Hessian on each unit tangent plane having operator norm at most
$\eta_0$, because $o$ is odd. We use (8) directly.

Write $V$ for mixed volume divided by $|B|$, extended by multilinearity
to differences of support functions. We identify bodies with their
support functions in its arguments. The standard facts used here are
symmetry, monotonicity and $`V(w,B,B)=\int w\,d\sigma`$. See Section 4 of
https://web.math.princeton.edu/~rvan/yairm210408.pdf#page=13.
If $w=h_P-h_Q$, its absolute value is also a difference of supports,
since $|w|=2h_{\mathrm{conv}(P\cup Q)}-h_P-h_Q$. For bodies $Y,Z$,
monotonicity gives $|V(w,Y,Z)|\le V(|w|,Y,Z)$.

We need the bound

```math
\lVert h-1\rVert_1\le C L.
\tag{9}
```

Its negative part is bounded in integral by $L$ since $h\ge\rho_K$.
For the positive part take $H=\mathrm{conv}(K\cup B)$. Then

```math
\int(h-1)_+\,d\sigma=V(H,B,B)-1
\le |H|/|B|-1\le C L,
```

by monotonicity, (3) and radial integration. This proves (9).

By (8) there is a convex body $Y$ with support $1+o/\eta_0$ on the
unit sphere. Put $Z=-Y$. Thus $Y+Z=2B$ and
$o=\eta_0(Y-Z)/2$ in the space of differences of supports. Expanding
this last expression in the mixed volume, using the triangle inequality
and replacing $w$ by $|w|$ before adding terms, gives

```math
|V(w,o,B)|\le\eta_0\lVert w\rVert_1,\qquad
|V(w,o,o)|\le\eta_0^2\lVert w\rVert_1.
```

Because $D$ is centrally symmetric, inversion kills all terms with an
odd number of $o$ factors in the volume expansion of $K=D+o$.
Consequently

```math
G=-3V(D,o,o)=-3V(o,o,B)-3V(D-B,o,o)
\le C(\eta_0+\eta_0^2)L,
```

using (9) for the odd and even parts separately. Take $\eta_0$ sufficiently
small in the last density bound of Section 5, before replacing $L$ by
$d(K)$. It gives a strict gain for $L>0$. This proves the assertion.
