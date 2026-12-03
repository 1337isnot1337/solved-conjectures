# A convex lifting of the contact cells and a diameter roof comparison

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This applies directly to finite-multiplicity optimizers and does not assume a lattice, layers, or a bound on contact directions.

Let $`X`$ be a noncollinear finite-multiplicity exact optimizer, $`K=\mathop{\mathrm{conv}}X`$, and $`D>1`$. Use the full unit-contact graph augmented by the hull sides. Then its bounded faces are the cells of a convex piecewise affine lifting $`H`$ of $`K`$, bending strictly across every interior unit edge. Suppose also that no diameter is a hull side. There is a second convex function $`G`$, a sum of hinges along diameter lines, with the following properties:

1. $`H=G`$ on the hull boundary.
2. On each open diameter-line cell whose closure meets the relative interior of a hull side in a segment, $`H\ge G`$.
3. If a contact face is incident to a nonunit hull side, then $`H\le G`$ throughout that face. Its interior cannot meet any other open diameter-line cell of type 2 than the one adjacent to its hull side.

In particular if the diameter lines are concurrent at a point strictly inside $`K`$, every open diameter-line cell is of type 2. In this case a diameter cannot cut the interior of a contact face incident to a nonunit hull side.

## Produce a signed lifting on the planarized tensegrity

By the [first-order lift](general-first-order-lift.md), finite multiplicity implies the feasible velocity cone consists of Euclidean motions. On the quotient by those motions, the nonnegative cone of signed active rows is the full dual space (Farkas). In particular for every signed row its negative is a nonnegative combination of the rows. Add all the resulting dependencies to obtain an equilibrium with every unit strut coefficient positive and every diameter cable coefficient negative. Write the latter as $`-\mu_e`$ for $`\mu_e>0`$. Diameters have endpoints at hull vertices, and finite multiplicity likewise forbids extra sites in the interior of a hull side by a tangent flex at that site; see [hull endpoint density](hull-endpoint-density.md).

Superimpose contacts, hull sides, and diameters, subdividing at every crossing and overlap endpoint. Assign raw zero stress to any missing hull side; on a subsegment of an original edge of length $`l`$ and stress $`\omega`$, assign $`\omega l/s`$, where $`s`$ is the subsegment length. Sum these contributions on overlaps. This keeps the endpoint forces of the original edge unchanged and gives canceling forces at each subdivision point. The planarized graph has exact equilibrium everywhere, including at all boundary vertices.

Use the [Maxwell–Cremona construction](https://drops.dagstuhl.de/storage/00lipics/lipics-vol164-socg2020/LIPIcs.SoCG.2020.40/LIPIcs.SoCG.2020.40.pdf#page=2) in its signed form. For clarity, across an oriented subedge $`p\to q`$, the affine piece on the left minus that on the right is $`\omega\,J(q-p)\cdot(x-p)`$, where $`J`$ rotates by $`90^\circ`$. It is zero on the edge. Around the faces incident to any graph vertex $`p`$, the increments sum to zero by the force equilibrium at $`p`$, and the constant terms also sum to zero since all those increments vanish at $`p`$. Such dual cycles generate the closed walks on the sphere; alternatively one may first triangulate with zero stress on all added edges. Thus the affine pieces are well defined. Set the exterior piece to zero and call the resulting signed function $`F`$. In particular $`F=0`$ on $`\partial K`$.

For each diameter choose either unit normal $`n_e`$ and any point $`a_e`$ on its line. Define
```math
        G(x)=\sum_e \mu_e D\,\max(0,n_e\cdot(x-a_e)),\qquad H=F+G \quad (x\in K).
```
Each chord is the whole intersection of its line with $`K`$ because both endpoints are extreme. Thus adding $`G`$ cancels precisely the negative diameter jumps in the interior of $`K`$, including when a diameter lies partly on contact edges. Only the strictly positive contact jumps remain. Convexity of $`H`$ follows by intersecting with generic straight lines in $`K`$, on which every slope jump is nonnegative, then taking limits. Across an interior unit edge the two slopes are genuinely different; there is no jump across any other interior edge. Since each maximal affine domain of a convex piecewise affine function is convex, these domains give precisely the lifted contact faces. This also rules out non-simple bounded contact-face walks after adding the hull sides.

## Compare the supporting planes at a hull side

Take an arbitrary hull side $`s`$, and choose a point in its relative interior away from subdivision points. By the non-diameter-side assumption, no cable lies along $`s`$. Let $`L_s`$ be the affine piece of $`G`$ immediately inside $`s`$. As $`F=0`$ outside, its affine piece immediately inside $`s`$ is $`c_s`$ times the inward signed distance from the supporting line, with $`c_s\ge0`$ the compressive jump strength of that side (zero if nonunit). Therefore $`L_s+c_s\mathop{\mathrm{dist}}(\cdot,\mathop{\mathrm{line}}s)`$, interpreted as an affine function on $`K`$, agrees with $`H`$ on an open interior neighborhood and is a global supporting plane to $`H`$. Since the inward distance is nonnegative throughout $`K`$, $`H\ge L_s`$ throughout $`K`$. This proves $`H\ge G`$ on every open diameter-line cell adjacent to a hull side.

If $`s`$ is nonunit, the entire adjacent contact face instead has $`H=L_s`$; since $`L_s`$ is a supporting plane to $`G`$, $`H\le G`$ there. On any different open diameter-line cell $`G>L_s`$: moving there crosses at least one of the chosen hinge signs, increasing the value strictly over the affine continuation $`L_s`$. Such a cell therefore cannot also be adjacent to a hull side if it meets the interior of this contact face. When all cable lines pass through a common interior point, all their open sectors are adjacent to hull sides, and the final claim follows.

For nonconcurrent diameters there can be bounded interior line-arrangement cells, where the comparison does not establish $`H\ge G`$. A contact polygon adjoining a nonunit hull side is not ruled out from reaching these cells. The lifting gives exact global structure but does not yet prove multiplicity growth.
