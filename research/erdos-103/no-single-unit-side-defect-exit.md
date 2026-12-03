# A defect network cannot escape solely through one unit-contact side

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Extends the [portal area identity](three-defect-escape-routes.md) to arbitrarily many portals on one nominal lattice side.

Let a full triangular patch be pointwise within a sufficiently small absolute $`\epsilon`$ of its nominal unit lattice labels, with all pair distances at least one. Use its transported nominal mesh. Let $`\mathcal B`$ be a nonempty vertex-connected subcollection of the non-unit-equilateral faces. Call a vertex of $`\mathcal B`$ a portal if it is on the mesh boundary or shared with a non-unit-equilateral face outside $`\mathcal B`$. Suppose all portals of $`\mathcal B`$ lie on a single straight nominal lattice side of the patch.

**Theorem.** At least one nominal unit step of that side *between extreme portals* is stretched. In particular a maximal defect component cannot reach the boundary exclusively through one nominal side whose steps are all exact unit contacts. This holds even when the actual side chain bends, and when the outer walk visits portals repeatedly or out of order.

More quantitatively, traverse the outer face of the graph of $`\mathcal B`$, record consecutive portal occurrences, and let $`N_j`$ be the number of nominal side steps between that portal pair. Let $`S_j`$ be the sum of their stretches along that side subchain, with repeats counted separately for different pairs. Let $`T`$ sum the length excesses over the triangular faces of the filled region of this outer walk, using triangle-edge multiplicity. Then
```math
             c T\ \le\ C\sum_{j:N_j>0} N_j^{3/2}\sqrt{S_j}. \tag{1}
```
A closed outer walk with no marked vertex is already excluded by the earlier crystalline-cage argument.

## Cancellation on the unit side

The portal area identity says the increase of the filled-region area is exactly the increase of the signed area of the straight-chord portal walk. Its nominal portal walk has area zero because all portal labels are on one lattice line. Its actual portal walk must therefore have area at least $`cT>0`$, since each defective fine triangle strictly increases area.

For an outer-walk arc between successive portals with an unmarked intermediate vertex, the earlier equilateral-fan argument shows that the whole arc is a rotated and translated copy of its nominal arc. Thus its endpoint distance is exactly $`N_j`$, the lattice-line separation of those nominal portal labels. For a one-edge arc with distinct portals, the two labels are consecutive on the nominal side, and that edge is itself the side step. If the relevant side subchain is all unit, it has length $`N_j`$. In the nontrivial arc case equality in the triangle inequality along that subchain makes it a straight segment. In the one-edge case it is the straight chord already.

Suppose every step between the extreme portals is unit. Then every chord of the actual portal walk can be replaced by the oriented actual side subchain between its endpoints without changing signed area. The resulting sum of side subchains is zero as an oriented edge chain: the original portal walk is closed, and each edge of the side path separates that path into two parts, so it is crossed equally often in the two directions. Thus the actual portal area is zero, a contradiction. This argument only requires each relevant side subchain to be straight, not a preliminary assumption that the whole actual side is straight.

## A bound when the side can stretch

For each portal pair let the side subchain have length $`N+S`$, chord length $`d`$, and $`N`$ nominal unit steps. A one-edge arc contributes no chord-to-side area difference and an equally marked endpoint contributes zero. For the remaining arcs, $`d=N`$, and $`S\le 2\epsilon N`$ by the sitewise perturbation. Every subchain point has sum of distances to the two endpoints at most $`N+S`$, so its perpendicular height from the chord line is at most $`\tfrac12\sqrt{(N+S)^2-N^2}\le C\sqrt{NS}`$. This follows by minimizing the sum of distances to the endpoints at fixed height, attained over the midpoint of the chord. For sufficiently small $`\epsilon`$ all vertex projections along the actual chord increase, since each nominal step is along that side and the true chord and edge directions differ from the nominal by $`O(\epsilon)`$. Integrating the height against the projection coordinate bounds the absolute signed area between chord and subchain by $`C N^{3/2}\sqrt{S}`$.

Replace all portal chords by the corresponding oriented side subchains. They cancel as an edge chain even when stretched, by the same path-graph argument. The absolute signed area of the actual portal walk is at most the sum of the chord-to-subchain area bounds. This proves (1).

For example, if every side of a near-lattice patch has all nominal boundary steps exactly unit, any non-unit-equilateral component must have boundary vertices that are not contained in any one nominal side. This is a restriction on the available escape geometry, not an existence proof for exact unit sides in the optimizer. Very small stretches and components meeting several sides remain possible; #103 is open.
