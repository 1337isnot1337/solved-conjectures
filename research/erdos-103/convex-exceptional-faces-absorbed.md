# Convex unit-sided defect faces need no squared-perimeter charge

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Improves the [weighted rim inequality](weighted-rim-and-imbalanced-faces.md) by absorbing *every* convex unit-sided contact face, not just triangles and centrally symmetric faces. A large convex unit-sided face is not by itself an obstruction to the weighted count.

Use the same augmented contact graph (a connected unit graph with nonunit hull sides adjoined). Sort its vectors into orientation classes modulo $`\pi/3`$, with their actual lengths. Let $`U`$ be the merged block of all classes whose own oriented sum is nonzero on some bounded face. Its total hull length is $`P_{\rm bad}`$. The other classes are individually balanced. Let $`E_2^{\rm nc}`$ be the sum of squared boundary-walk perimeters over bounded faces that are **not** simple convex polygons with all edges unit. In particular a convex but noncentral all-unit face, even with arbitrary orientation imbalance, is not charged to $`E_2^{\rm nc}`$.

**Theorem.** For sufficiently large finite-multiplicity exact optimizers of diameter $`D`$,
```math
                         D P_{\rm bad}+E_2^{\rm nc}\gg D^2.
```
The hypothesis of a connected unit-contact graph is as in the preceding weighted rim proof. This does not rule out a linear imbalanced hull budget or a large nonconvex walk.

## A uniform inradius for unit-sided convex faces

Any convex unit-sided face has width at least $`1/2`$ in every direction. If its width in some direction were $`<1/2`$, every unit edge would have absolute projection $`<1/2`$ in that direction. Its edge directions would thus lie in two opposite open arcs of angle $`60^\circ`$ around the perpendicular line. Both arcs must be used by closure. There would then be a gap $`>120^\circ`$ between consecutive oriented edges in their cyclic convex order. The two-step chord at such a turn $`\beta`$ has length $`2\cos(\beta/2)<1`$, impossible in the point packing.

The inradius is at least one third of the minimum width. One can see this by taking a largest inscribed disk of radius $`r`$, and choosing up to three of its support lines with normals having zero in their convex hull (otherwise the center can move to increase the radius, or use the active-constraint characterization of the center). If two selected normals are opposite the width there is $`2r`$. Otherwise three normals enclose a triangle tangent to the disk. The triangle's area is $`r`$ times half its perimeter, so the altitude to its longest side is at most $`3r`$. The face fits inside the triangle, and its minimum width is no larger. Therefore every such face contains a disk of radius at least $`1/6`$.

Also a convex unit-sided face at finite multiplicity has no collinear successive sides, by the same [flat vertex motion](weighted-rim-and-imbalanced-faces.md) as before. A site lying in the middle of a straight face side cannot be a hull vertex, has no active diameter, and all its unit neighbors are in the exterior closed half-plane. Moving it into the face preserves separation for a sufficiently small step and gives infinitely many companions.

## Charge all edges in the merged block by mixed area

Independent rotations of the balanced blocks and $`U`$ are available as before, because each block closes on every bounded face and their rotations preserve closure. Every block closes on the hull too. For any convex unit-sided face $`F`$, each block's sublist also closes *in the cyclic convex order*, so $`F`$ is a Minkowski sum of block polygons $`F_c,F_U`$ up to translation, admitting degenerate segment or empty parts. This uses only convexity of the face, not central symmetry: each ordered closed sublist gives a convex polygon and merging its side vectors reconstructs the face.

Center the support function of $`F`$ at a center of an inscribed disk of radius $`1/6`$. Let $`b_F`$ count its boundary edges belonging to $`U`$. Each has length one, so
```math
 b_F/6\ \le\sum_{e\in U\cap\partial F} h_F(\nu_e)
          =2|F_U|+\sum_{c\ {\rm balanced}} M(F_U,F_c).
```
Here $`M(A,B)=|A+B|-|A|-|B|`$ is the planar mixed part of area, and $`\nu_e`$ is the outward unit normal of the oriented side $`e`$. The equality follows by adding support functions and using the polygon mixed-area formula. The $`U`$ edge normals sum to zero, so translations of the summands do not matter. The formula includes a segment summand by using its two opposed side vectors and their perpendicular normals.

As in the [preceding rotation identities](weighted-rim-and-imbalanced-faces.md), the signed areas of all rotated face walks add to the hull area. Separate constants and each mixed-angle term. On a convex unit-sided face the constant terms are the nonnegative areas of its separate blocks, and the original mixed terms are also nonnegative. For other faces, their shoelace coefficients contribute at most $`O(E_2^{\rm nc})`$ in total absolute value. The $`U`$ hull term has area $`O(P_{\rm bad}^2)`$ and total mixed area with balanced hull pieces $`O(DP_{\rm bad})`$, by the hull support bounds of the preceding proof. Thus
```math
                        \sum_F b_F=O(DP_{\rm bad}+E_2^{\rm nc}).
```
The constant area budget also bounds the sum of the areas $`|F_c|`$ of all individually balanced pieces over these faces by $`o(D^2)+O(DP_{\rm bad}+E_2^{\rm nc})`$: the balanced hull block areas sum to $`o(D^2)`$ as before. A nonempty balanced piece $`F_c`$ has at most six unit edges, with no directed repetitions by strict convexity. Its closed list either consists of antipodal pairs or is an alternating equilateral triple, by the earlier class classification. If the piece is not a segment it has area at least $`q/2`$, $`q=\sqrt3/2`$, so the total number of its edges is bounded by an absolute multiple of its area. Consequently, over all convex unit-sided faces, the total count of $`U`$ edges and edges belonging to nonsegment balanced pieces is
```math
                        o(D^2)+O(DP_{\rm bad}+E_2^{\rm nc}).
```

## Retain only segment blocks in the canonical mixed count

In a face $`F`$ keep only individually balanced pieces which are segments. Each uses exactly two opposite unit edges, and two distinct such pieces belong to different classes. Let $`g_F`$ be their number and $`t_F`$ the number of discarded edges (bounded in aggregate above). The Euler contribution of $`F`$ is $`g_F+t_F/2-1`$. When $`t_F=0`$, $`F`$ is a central unit polygon and the [weighted pair bound](direction-balanced-face-count-obstruction.md) gives $`g_F-1\le\sum w_{ij}`$ over its segment pairs. If $`t_F>0`$, the weights are at least $`1/2`$, so $`\sum w_{ij}\ge\tfrac12\binom{g_F}{2}\ge g_F-3/2`$. Thus in all cases
```math
                         g_F+t_F/2-1\le \sum w_{ij}+t_F.
```
For distinct balanced classes, evaluate their mixed budget at the [canonical relative angle of thirty degrees](triangles-and-central-face-budget.md). The contributions of the retained segment pairs are exactly their weights. We may discard the other pairs of balanced convex pieces at this angle because their mixed areas are nonnegative (evaluate the two convex pieces at that relative orientation). For faces outside the convex all-unit set, the total coefficient error at these separately evaluated angles is $`O(E_2^{\rm nc})`$. Their Euler contribution is likewise $`O(E_2^{\rm nc})`$, since every edge length is at least one.

It follows exactly as in the preceding weighted rim argument that
```math
        n\ \le\ \frac14\sum_{\{e,e'\}{\rm\ hull\ sides}}
                            |e|\,|e'|\,w(e,e')
                       +o(D^2)+O(DP_{\rm bad}+E_2^{\rm nc}).
```
For the hull contribution, the canonical mixed-area formula still uses the real side lengths and the balanced hull class decompositions into scaled segments and triangles. Arclength equidistribution of hull tangent directions gives the leading bound $`\pi^2D^2/12+o(D^2)`$ for the weighted hull sum. The population bound $`n\ge\pi D^2/(4q)`$ from disk-lattice translation has strictly larger leading coefficient because $`\pi q<3`$. This proves the theorem.

The main unresolved part is the geometry of nonconvex contact walks with macroscopic squared perimeter, and the possibility that all or much of the optimizing rim is tied to the imbalanced block. The full conjecture remains open.
