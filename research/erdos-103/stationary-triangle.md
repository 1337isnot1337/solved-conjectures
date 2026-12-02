# A stationary diameter triangle is confined to small finite orders

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Together with the [star lifting](star-stress-rod-lifting.md), this shows that at every finite-multiplicity order $`n\ge17`$, the initially forced stationary diameter graph contains two vertex-disjoint edges, which cross properly.

Let $`K`$ be the initial first-order feasible cone of an exact optimizer $`X`$, and let $`F_0`$ consist of the diameter edges whose length derivative vanishes identically on $`K`$.

**Triangle case.** Suppose $`F_0`$ is exactly the three sides of a triangle. For a velocity $`v`$ in the relative interior of $`K`$, the three anchor velocities preserve the three lengths to first order. They are therefore the restriction of a common infinitesimal planar Euclidean motion, since the noncollinear triangle is infinitesimally rigid. Subtract it from all site velocities; every derivative stays the same and the three anchors now have zero velocity.

Move the sites linearly with the resulting velocities. The three forced diameter edges stay fixed exactly. Every other diametral pair has strictly negative derivative by relative interior. Unit edges all have nonnegative derivatives; even if a derivative is zero, its squared-distance quadratic coefficient is nonnegative, so the constraint is safe. This is a genuine feasible path for small positive time. If any active unit or diameter inequality was not forced, its distance changes strictly along this path, so there are infinitely many incongruent minimizers.

Thus at finite multiplicity with this $`F_0`$, every diameter is one of the triangle edges. All hull vertices must belong to some diametral pair by the [outward-motion argument](hull-endpoint-density.md), so the whole hull is that equilateral triangle. Write $`D=D(n)`$. The triangular-lattice averaging bound and Oler's inequality give
```math
 \frac{\pi}{2\sqrt3}D^2\le n
       \le \frac{2}{\sqrt3}\frac{\sqrt3}{4}D^2+\frac{3D}{2}+1
       =\frac12D^2+\frac32D+1 .
```
Since $`\pi/(2\sqrt3)-1/2>0.405`$, these imply $`D<4.3`$ and $`n<17`$ (the quadratic $`0.405D^2-1.5D-1`$ is positive and increasing for $`D\ge4.3`$). Thus only orders $`n\le16`$ could have finite multiplicity with a stationary triangle and no further stationary edges.

Finally, any nonempty simple pairwise-intersecting edge family is a star or exactly a triangle: after two edges $`ab,ac`$, an edge missing $`a`$ must be $`bc`$, and no new distinct edge can meet all three. Optimality ensures $`F_0\ne\varnothing`$. The [star result](star-stress-rod-lifting.md) rules out the first shape at finite multiplicity for $`n\ge3`$; the triangle argument rules out the second for $`n\ge17`$. The remaining case contains properly crossing stationary diameters. This does not show that the two crossing stationary chords are enough to lock any optimizer of those larger orders.
