# Defects need two escape paths, but pure stretch cycles are forbidden by rigidity

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Strengthens the [one-path crystal-cage obstruction](no-enclosed-near-lattice-defects.md).

Use a simply connected patch of the unit triangular triangulation, mapped pointwise within a sufficiently small absolute $`\epsilon`$ of its nominal coordinates into a unit-separated packing. As in the preceding note, a reference edge is crystalline for a chosen class $`c`$ if its image has exact unit length and direction $`c`$ modulo 60 degrees. Retain a dual edge across every noncrystalline edge, including boundary crossings to the exterior vertex. Parallel crossings to the exterior are counted separately.

**Proposition.**
1. After deleting isolated dual vertices the retained graph is connected and has no bridges. In particular every interior dual triangle incident to a defect has two edge-disjoint defect routes to the exterior, reaching it through different boundary edges.
2. In any cut separating some of these dual triangles from the exterior, if the only two noncrystalline boundary edges both have actual unit length, their **directed nominal edge vectors are opposite** (using the boundary orientation).
3. At a finite-multiplicity optimizer, in a patch away from the global hull with every exact contact from an interior vertex represented by the reference triangulation, the dual graph of *stretched* edges alone has no cycle entirely inside the patch. Here stretched means actual length strictly greater than one. Thus an internal cycle in the full defect graph must use a unit edge of a different direction class.

With no finite-multiplicity premise, the first two assertions constrain defects as a graph rather than as isolated errors. The third adds a distinction between genuinely missing unit contacts and exact contacts with a changed direction.

## No bridges and opposite vectors at a two-edge cut

The previous area lemma says every retained crossing is in the exterior component. If one crossing is a bridge, deleting it leaves a nonempty dual component $`\mathcal Q`$ away from the exterior. Every edge of the boundary chain of its triangles is crystalline except the unique bridge edge. This argument also works when the bridge would be a boundary crossing itself.

As before there is one rotation $`R_\theta`$ mapping each directed nominal crystalline edge to its actual vector: the shared class and the $`O(\epsilon)`$ pointwise errors fix a unique angle change near zero. The boundary chain is a sum of oriented triangle boundaries, hence a cycle, with zero sum of vectors in either configuration. Subtract the rotated nominal sum from the actual sum. Since all other terms cancel, the single bad edge must have its actual vector equal to $`R_\theta`$ times its nominal vector. It was therefore crystalline after all. This proves the bridge exclusion and, by the edge form of Menger's theorem (or unit-capacity flow), the two boundary routes.

In a cut with just two bad edges, write $`e_1,e_2`$ for their directed reference vectors and $`d_1,d_2`$ for their actual ones, with the orientation induced by the inside triangles. If there are crystalline edges, subtract the same rotated nominal boundary:
```math
d_1+d_2=R_\theta(e_1+e_2).
```
Such a cut always has at least one crystalline boundary edge: a nonempty finite set of triangular faces in the plane has a boundary with at least three edges. If both bad edges have unit length and the right side is nonzero, an unordered pair of unit vectors with this sum is unique. Indeed each vector has projection equal to half the norm of the sum along it, and the two perpendicular projections are opposites. Thus both bad vectors are among $`R_\theta e_1,R_\theta e_2`$ and have class $`c`$, a contradiction. The remaining possibility is $`e_1+e_2=0`$. In particular a two-edge bottleneck which is not aligned in this precise sense has to include a missing unit contact.

## The stretched-edge dual graph is a forest away from the boundary

In a near-lattice patch, every unit contact within the site set corresponds to a lattice nearest-neighbor edge, because the next possible reference separation is $`\sqrt3`$. The additional hypothesis on contacts leaving the patch holds, for example, in the interior boxes of [the quantitative hexagonal patch argument](exact-rhombus-patches-or-triangles.md), where a buffer of known nearby sites surrounds each box. We only need it for vertices strictly inside a dual cycle.

Use the usual embedded dual: between interiors of adjacent triangles a dual edge crosses just their common primal edge. A simple cycle of interior dual edges encloses at least one primal vertex. For example draw the dual through barycenters and edge midpoints; the bounded elementary dual regions it encloses are the primal vertex regions. Equivalently this is the cycle-cut correspondence for an embedded triangulation. The enclosed vertices are strictly interior to the patch and to the full hull, and the cut between these vertices and all other sites can use only the primal reference edges crossed by the cycle. If each crossed edge is stretched, there is no active unit contact out of the enclosed set. A small common translation of the enclosed vertices then preserves their internal separations and all slack external separations, and leaves the hull fixed. It gives infinitely many exact companions of the optimizer: the original diameter still occurs on the fixed hull, and its finite symmetry group identifies at most finitely many translates for each placement. This contradicts finite multiplicity. Thus no interior stretched-edge-only dual cycle is allowed.

The two routes may share vertices, and the no-cycle assertion only applies to stretched edges, not to the union with off-class contacts. In particular it does not give a positive angular cost per pentagon or an upper bound on how many such defects a rigid network can carry. The full conjecture is still unresolved.
