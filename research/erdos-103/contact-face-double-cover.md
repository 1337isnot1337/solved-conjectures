# Every contact cell must be doubly covered by its own vertices

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is a stronger local test than the single-cover condition in the [long-side strip argument](long-hull-side-contact-strip.md).

**Proposition.** At a finite-multiplicity exact optimizer, every point of the hull is within distance one of at least two distinct sites. Furthermore every point of a convex contact face in the graph augmented by the hull sides is within distance one of at least two distinct vertices of that face. Thus a contact face failing this two-cover test suffices for an exact continuum, not just an approximate flex.

For the first claim, if a point is within one of at most one site, remove that site (or any site when there is none). The point is now at strictly greater distance than one from every remaining site, and by continuity an open set of positions just inside the hull is feasible. Reinserting at those positions keeps the diameter cap. This gives infinitely many congruence classes by the varying distance to a fixed remaining site. In particular finite multiplicity forces two-cover even at a point with exactly one site at distance exactly one.

For the second claim, work first at a generic point $`p`$ in the interior of the contact face $`Q`$. A segment to a site $`q`$ outside $`Q`$ must exit through the relative interior of a unit edge $`ab`$: exclude the finitely many lines from outside sites through face vertices, and a segment in the hull cannot exit through a hull side. Write the exit as $`z=(1-\lambda)a+\lambda b`$, $`0<\lambda<1`$. Unit separation gives
```math
 |q-z|^2\ge 1-\lambda(1-\lambda)
            >\max(\lambda^2,(1-\lambda)^2).
```
Both endpoints therefore lie closer to $`p`$ than $`q`$, by the triangle inequality through $`z`$. Every outside site is beaten by two distinct vertices of $`Q`$, so the hull two-cover property implies the face two-cover property. The generic points are dense in $`Q`$ and the two-cover condition is closed (there are finitely many pairs of vertices), so the property extends to the entire closed face. There are no packing sites strictly inside $`Q`$; use the [convex contact lifting](contact-lifting-and-diameter-roof.md).

For example, a nonunit hull side of length $`\ell>2`$ must have two roof vertices within one of each base point with abscissa strictly between $`1`$ and $`\ell-1`$: neither base endpoint can serve, and all other face vertices are on the roof or beyond the projection of the base. The two vertex disks give an exact replacement test for specific short-sided contact cells. The condition does not itself exclude all such cells: equilateral triangular contact faces already pass it. No full resolution is claimed.
