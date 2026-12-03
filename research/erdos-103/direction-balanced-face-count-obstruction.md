# Direction-balanced faces cannot fill a large finite-multiplicity optimum

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This handles some large defect faces not covered by the [ordinary triangle/rhombus budget](linear-boundary-defect-budget.md). The key count uses every pair of hull directions, weighting pairs that cannot form a unit-separated rhombus differently.

Consider an exact optimizer $`X`$ of diameter $`D`$ whose full unit-contact graph is connected, with an all-unit hull and no sites in the relative interiors of hull sides. Orient each bounded face walk counterclockwise, counting repeated edge occurrences. Assume **direction balance**: for every bounded face and every unoriented direction, the walk has equally many unit steps in either orientation of that direction. This includes all convex centrally symmetric unit-sided faces, of arbitrary size, not just rhombi. Let $`B_2=\sum_f \ell_f^2`$, summing only over bounded faces that are not simple convex polygons; $`\ell_f`$ is their walk length. Convex faces may have collinear successive sides.

**Theorem.** If this optimizer belongs to a finite-multiplicity order, then $`B_2\gg D^2`$ for sufficiently large $`D`$. In particular, if all bounded contact faces are convex centrally symmetric unit-sided polygons, then every sufficiently large exact optimizer of this type has infinitely many incongruent companions. Allowing many convex hexagons or larger centrally symmetric faces does not save finite multiplicity. This does not handle triangular faces or direction-imbalanced defects.

## Direction balance makes the hull centrally symmetric

Sum the direction balances of all bounded faces. Interior edges occur in opposed directions and cancel, so the hull has equal numbers of the two oriented unit steps in each direction. Its side list is strictly convex, so every oriented direction occurs at most once. Thus there are $`s`$ distinct unoriented hull directions and $`2s`$ hull sides, with the second half of the cyclic list exactly the negatives of the first. Its hull is centrally symmetric.

At a finite-multiplicity order, [every hull vertex must be a diameter endpoint](hull-endpoint-density.md). Center the hull at its symmetry center and let $`R`$ be the largest vertex norm. The diameter is $`2R`$ because an opposite pair realizes it. Equality in the triangle inequality shows all diameter endpoints have norm $`R`$. Thus all vertices lie on one circle, and their equal sides make this a regular $`2s`$-gon (consecutive angular gaps are less than $`\pi`$ since the center is strictly inside, and the unit chord fixes that gap). In particular
```math
       D=1/\sin(\pi/(2s))\sim 2s/\pi .
```

If any unit edge direction is absent from the hull, rotate all edges in just that direction by a common small angle. Direction balance preserves every bounded face sum, hence gives positions by path integration, as in the [cycle-space rotation argument](contact-face-rotation-modes.md). Other edge increments and the entire hull remain fixed. Unit distances stay one, initially slack pairs remain separated for a small angle, and the rotated edge changes its vector. This gives infinitely many exact optimizers modulo the finite hull isometry group. Therefore at finite multiplicity the $`s`$ hull directions are all the directions in the graph.

## A separate budget for every pair of directions

Choose unit representatives $`u_1,\ldots,u_s`$ of these directions in increasing angle in an open half-turn, and denote their angles by $`\theta_i`$. For each bounded face $`f`$, let $`a_{fi}`$ be the number of occurrences of $`u_i`$ on its walk, which equals the number of occurrences of $`-u_i`$. Write $`k_f=\sum_i a_{fi}`$, so $`\ell_f=2k_f`$. Every convex simple face is, up to translation, the planar Minkowski sum of the segments $`[0,a_{fi}u_i]`$. In fact its ordered chain has exactly these directions and their negatives, consolidated along each collinear side. The same description applies to the hull with one copy in each direction. The area of this segment sum is the sum of pairwise absolute cross products of its generators: adding a segment increases area by its length times the perpendicular width of the previous body; widths of segment sums add. Thus the $`i,j`$ contribution for a convex face is $`a_{fi}a_{fj}\sin(\theta_j-\theta_i)`$, for $`i<j`$.

For a general bounded face the signed shoelace area of the closed walk is $`\tfrac12\sum_{r<t}\det(e_r,e_t)`$ for its successive edge vectors. Write its $`i,j`$ coefficient in this formula as $`C_{fij}`$ times $`\sin(\theta_j-\theta_i)`$; the sum over pairs of $`|C_{fij}|`$ is $`O(\ell_f^2)`$. For convex faces this coefficient is $`a_{fi}a_{fj}`$ by the segment-sum area formula (or by merging their side lists in shoelace). To justify using the coefficients separately even though $`\theta_i`$ initially are fixed, rotate all directions independently by sufficiently small angles. Direction balance still permits integration; all face walk increments rotate as stated, and signed shoelace areas still add to the hull area by edge cancellation. The cyclic order of distinct edge directions does not change. Applying the two mixed angle derivatives for $`i,j`$ kills every cross product except those using $`i,j`$; the remaining sine factor is nonzero. Therefore
```math
             \sum_f C_{fij}=1
             \qquad\text{for every }1\le i\lt j\le s .
```
The right side comes from exactly one copy of each segment in the hull. In particular, total budget for the convex faces can exceed this value only via the coefficients of nonconvex or nonsimple faces.

## Weight valid and invalid rhombus pairs differently

Call a pair valid if its smaller angular separation modulo $`\pi`$ is at least $`\pi/3`$. Give valid pairs weight $`1`$, other pairs weight $`1/2`$, and call the weight $`w_{ij}`$. A convex face can have no turn strictly larger than $`2\pi/3`$: for two successive unit edges with turn $`\beta`$ the chord spanning them has length $`2\cos(\beta/2)\ge1`$. Thus its cyclic direction gaps modulo $`\pi`$ also are at most $`2\pi/3`$ by central symmetry.

Every such face has at least one valid pair among the directions it uses. If it uses two directions only, both cyclic gaps must be $`\le2\pi/3`$, so both are $`\ge\pi/3`$ and the pair is valid. If it uses at least three, suppose all pairs were invalid. Center a projective angle coordinate at one of them, and represent all others in $`(-\pi/3,\pi/3)`$. The extreme difference is strictly below $`2\pi/3`$. It must also be below $`\pi/3`$, since any difference in $`[\pi/3,2\pi/3]`$ is a valid pair. This places all directions on an arc of length $`<\pi/3`$, leaving a cyclic gap $`>2\pi/3`$, a contradiction.

For any convex face,
```math
                   k_f-1\le \sum_{i\lt j} w_{ij}a_{fi}a_{fj}.
```
Indeed, it uses at least two directions to have nonzero area. When it uses exactly two, its pair is valid and $`a_{f1}a_{f2}\ge a_{f1}+a_{f2}-1`$. With at least three occupied directions and sum $`k_f`$, the sum of the unweighted pair products is at least $`2k_f-3`$; it is minimized by putting as much as possible into one direction, retaining at least two other positive integer counts. For a direct check, transfer units from any positive smaller count above one to the largest until each smaller count is one (this increases the sum of squares, and thus decreases the pair products). If more than three occupied directions remain, merging one of the unit counts into the largest decreases the pair products further, until only three counts remain. Weighting all pairs by $`1/2`$ yields at least $`k_f-3/2`$, and the existence of a valid pair supplies at least another $`1/2`$.

Finally Euler's formula and the face perimeter incidences give
```math
                  n=1+s+\sum_f(k_f-1).
```
The convex faces contribute at most $`\sum_{i<j}w_{ij}+O(B_2)`$, by the directional coefficient budgets; exceptional faces themselves contribute at most $`O(B_2)`$. The regular hull has $`\binom{s}{2}`$ distinct direction pairs and $`s^2/6+O(s)`$ valid pairs, since for a given direction the equally spaced projective steps at circular separations at least $`\pi/3`$ number $`s/3+O(1)`$. Hence
```math
             n\le s^2/3+O(s+B_2).
```
But the [translated disk-lattice comparison](hull-endpoint-density.md) gives $`n\ge \pi D^2/(4q)`$ with $`q=\sqrt3/2`$, so $`n\ge (1/(\pi q)+o(1))s^2`$. As $`1/(\pi q)>1/3`$, this forces $`B_2\gg s^2\asymp D^2`$.

The missing case includes direction imbalance across triangular or other faces and nonunit hull sides. The argument needs neither a lattice interior nor a small number of convex central faces. It does not establish a general multiplicity lower bound for #103.
