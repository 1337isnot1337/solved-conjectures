# Interior separators in a finite-multiplicity exact packing

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

Assume $`n\ge3`$ and $`h(n)<\infty`$, and fix an exact optimizer $`X`$. Let $`B`$ be its hull vertices and $`G`$ its unit-contact graph. The [single-site criterion](hull-endpoint-density.md) implies that $`B`$ is the set of all boundary sites and that every site in $`X\setminus B`$ is in the planar interior of the convex hull of its unit neighbors.

## A maximum principle with at least three exits

For a nonempty $`T\subset X\setminus B`$, let $`S\subset X\setminus T`$ be the sites joined to $`T`$ by unit edges. Then
```math
 T\ \subset\ \mathop{\mathrm{int}}_{\mathbb R^2}\mathop{\mathrm{conv}} S.
```
For every nonzero vector $`u`$, if $`x\in T`$ maximizes $`u\cdot x`$ over $`T`$, then at least one of its unit neighbors $`y`$ satisfies $`u\cdot y>u\cdot x`$, since $`x`$ is in the interior of their convex hull. Such $`y`$ lies in $`S`$. Thus the support value of $`S`$ is strictly greater in every nonzero direction than that of $`T`$; weak separation proves the inclusion. In particular $`S`$ contains at least three noncollinear sites.

Therefore deleting any two sites anywhere in $`G`$ cannot create a nonempty component without a remaining hull vertex. For any $`x\in X\setminus B`$, adding an auxiliary vertex adjacent to all hull vertices, then applying the vertex version of Menger's theorem from $`x`$ to the auxiliary vertex, yields three paths from $`x`$ to three distinct hull vertices, pairwise disjoint except at $`x`$. Shorten each path at its first hull vertex.

## A planar three-connected augmentation

Add the hull cycle to the unit-contact graph (keep only one copy if a hull edge is already a unit edge). Also add an exterior hub adjacent to every hull vertex. The graph is planar: unit edges do not cross, the hull cycle lies on their outer boundary, and the hub and spokes can be placed in the complementary disk on the sphere. It is 3-vertex-connected. If the hub remains after deleting at most two vertices, every remaining contact component reaches some remaining hull vertex, which in turn reaches the hub. If the hub is deleted, at most one other vertex is lost, so the hull cycle still connects all remaining hull vertices and again every remaining contact component reaches one. There are at least four vertices before deletion.

## Consequence for the cut-vertex route

If $`p`$ is a cut vertex in $`G`$, it must be interior by the [angular criterion](articulation-rotation.md). For any component $`C`$ of $`G-p`$, each of its interior sites is strictly inside the convex hull of $`(C\cap B)\cup\{p\}`$, by applying the maximum principle to $`T=C\setminus B`$ if that set is nonempty. In particular a branch with just one hull vertex has no other site: it consists of a single hull vertex joined to $`p`$ by one unit edge. A branch with two hull vertices can have interior sites only inside the open triangle spanned by those two vertices and $`p`$.

These results rule out small separators that enclose only interior sites, but not interior cuts separating two boundary-bearing pieces. The next question is whether the resulting convex-hull restrictions on those pieces exclude the strong angular connectivity needed to block every branch rotation. No claim is made that the augmented graph condition by itself supplies multiplicity.
