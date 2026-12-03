# A sparse area certificate for corner-pinned lattice polygons

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The [anchor-distance comparison](pinned-contact-boundary-expansion.md) can involve every anchor pair. Here, for full convex axial lattice patches, a triangulation on the corner sites suffices, with exact computable weights. In the cyclic case no diagonal comparisons are needed.

## Setup and exact identity

Let $`P_0`$ be a convex polygon with true corners in the unit triangular lattice and sides in the three lattice axes. Require that every side has at least two unit steps. Suppose all lattice sites of $`P_0`$ are labeled by distinct sites of a finite-multiplicity exact optimizer, within a sufficiently small absolute $`\epsilon`$ of their labels in a common frame. Every labeled noncorner site is strictly interior to the optimizer hull and has no unit contact outside the labeled patch.

Write $`Q`$ for the polygon of the actual corners, $`M`$ for the actual polygonal region of the transported fine unit mesh, and $`T`$ for the sum of actual length minus one over its nominal fine edges. As in the [lozenge argument](pinned-lozenge-short-diagonal.md), every nominal side chain consists of unit edges, every noncorner site lies strictly inside $`Q`$, and
```math
 A(M)-A(P_0)\ge cT,\qquad A(Q)>A(M).
```
In particular each actual side chord is strictly shorter than its nominal length. The argument uses only the two extreme available neighbor slots at a side site and the pinned maximum principle; neither uses a triangle or lozenge assumption. The corner shape is strictly convex in its original order for sufficiently small $`\epsilon`$: long or short consecutive sides deviate in direction by $`O(\epsilon)`$, and the nominal turns are 60 or 120 degrees. Equivalently each nominal corner off a supporting side has a fixed positive lattice altitude from its side line, and the perturbation preserves the strictly convex turns.

Now choose any triangulation $`\mathcal T`$ of $`P_0`$ using only its corner vertices. This is a separate coarse triangulation from the fine unit mesh. Put $`w_e=\sum\cot\theta`$ for the angle or angles opposite the edge $`e`$ in the nominal coarse triangles, and let $`r_e,r_e^0`$ denote actual and nominal lengths between its two corner labels. Then
```math
 \frac14\sum_{e\in\mathcal T}w_e\bigl(r_e^2-(r_e^0)^2\bigr)
 = A(M)-A(P_0) + A(Q)-A(M)
  + \frac12\sum_{\tau\in\mathcal T} A(\tau)
             \bigl(s_1(Df_\tau)-s_2(Df_\tau)\bigr)^2. \tag{1}
```
Here $`f`$ is the continuous piecewise-affine map taking nominal corners to actual ones, and $`s_1,s_2`$ are its singular values on the indicated coarse triangle. In particular the weighted squared excess is strictly positive and is at least $`4cT`$.

**Proof.** On a triangle, integrate the squared gradient of the three affine vertex basis functions. The cross term for the two basis functions at endpoints of an edge is $`-\tfrac12\cot\theta`$: their gradients are the inward normals of lengths reciprocal to their respective altitudes, and the angle between the normals is $`\pi-\theta`$. The row sums are zero because the basis functions sum to one. Thus the half-Dirichlet energy of the vector map is $`\frac14\sum_e w_e r_e^2`$; see [Bobenko–Springborn](https://arxiv.org/abs/math/0503219) for the cotangent formula. Both oriented triangulations are convex with the same corner order, so the integral of the Jacobian is $`A(Q)`$. The elementary identity $`\tfrac12(s_1^2+s_2^2)-s_1s_2=\tfrac12(s_1-s_2)^2`$ gives the last term in (1). At the nominal identity map the energy is $`A(P_0)`$. Subtract and split the area change into the fine mesh and the omitted corner-hull area.

## Which chords have to expand?

Use a nominal Delaunay triangulation, so the interior weights are nonnegative (the two opposite angles sum to at most $`\pi`$). Assume also that the boundary weights are nonnegative. A sufficient test is that the open disk with a given side as its diameter contains no other corner, so any angle opposite it is at most $`\pi/2`$. Then at least one diagonal with $`w_e>0`$ expands strictly. More precisely, the sum of the positive weighted squared excesses over the expanding diagonals must exceed
```math
 4cT+\sum_{e\ {\rm side}} w_e\bigl((r_e^0)^2-r_e^2\bigr).
```
If mandatory diagonals of positive weight are all joined by straight nominal unit-contact chains, none can expand, so the patch is impossible. The lozenge has just one such diagonal, the short one in its nominal Delaunay triangulation. Negative boundary weights must not be dropped: shortening the associated side gives a *positive* contribution in (1).

**Cyclic exclusion.** If all nominal corners lie on a circle whose center is inside or on $`P_0`$, the patch is impossible. All interior weights vanish because opposite angles of the associated cyclic quadrilaterals are supplementary. Each boundary weight is nonnegative: the gap arc between successive corners has central angle at most $`\pi`$ (otherwise all corners would lie in an open semicircle), and any opposite inscribed angle is half this gap. Thus all contributions on the left of (1) are nonpositive, contrary to the strict area budget. This rules out full regular lattice hexagons with contacts to the rest of the packing allowed only at those six corners, as well as the earlier equilateral triangles. The argument gives no exclusion when there are extra anchors along the sides.

**Sign/factor check.** A fan triangulation of the nominal regular lattice hexagon of side 2 has six boundary weights $`\sqrt3`$ and three interior weights zero. Under a test perturbation of its six corners by coordinate increments of order $`0.01`$, the coarse half-Dirichlet energy exceeds the polygon area by $`0.00043301270189`$, and the interior weights cancel to rounding error. This check is not evidence of optimizer existence or a proof of the global multiplicity statement.

The remaining gap is to find a useful certificate without assuming a full axial polygon with only corner anchors. This result supplies a sparse weighted target for that step but does not resolve #103.
