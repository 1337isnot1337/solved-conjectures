# A boundary-defect count from unit rhombus tracks

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is a combinatorial obstruction to a simple contact structure at large finite-multiplicity orders. It does not show that a general exact optimizer has simple contacts.

**Proposition.** Take a noncollinear planar unit-separated set whose unit-contact graph is connected, and assume all sites on its hull are hull vertices. Augment the embedding of the full unit graph with all hull sides, including nonunit sides. Call a bounded face ordinary if it is a simple triangle or quadrilateral with every side a unit edge. Define:
* $`r`$: the number of distinct unoriented unit contact directions;
* $`T`$: the number of orientation classes of ordinary triangles, where two triangles are of the same class if their sets of three unoriented edge directions agree;
* $`b_*`$: the number of unit-edge occurrences on boundary walks of all nonordinary bounded faces (repetition counts);
* $`g`$: the number of nonunit hull sides;
* $`m`$: the number of hull vertices.

Then
```math
      r\le 3T+b_*+2,\qquad
      m\le g+6T+2b_*+4 .
```
In particular the sum of the triangle-orientation and exceptional-face complexity cannot stay small in a unit-sided hull with many vertices.

## Unmarked directions give monotone tracks

The augmentation is a plane graph. Unit edges cannot cross in a 1-separated packing, and all added sides lie on the convex hull boundary. Since the hull has no intervening site on any side, these sides do not pass through other vertices. Non-simple face walks, if any, are included in the definition of $`b_*`$.

Mark every unit direction appearing in an ordinary triangle or on a nonordinary bounded face. Each ordinary triangle is equilateral and contributes three axes to its orientation class; hence there are at most $`3T+b_*`$ marked directions. Any unmarked unit edge has only ordinary quadrilaterals next to it on the bounded side or sides. Such a quadrilateral is a nondegenerate rhombus: the two vertices adjacent to a given diagonal's endpoints must be the two different intersections of their unit circles. Its smaller angle is **strictly** larger than $`60^\circ`$. An angle smaller than $`60^\circ`$ gives a diagonal shorter than one, and equality gives a unit diagonal that splits the face in the full unit graph.

For a fixed unmarked direction $`u`$, in every incident rhombus connect the midpoints of its opposite sides parallel to $`u`$. This uses the standard [rhombus train-track construction of Kenyon and Schlenker, §2.1](https://www.ams.org/tran/2005-357-09/S0002-9947-04-03545-7/S0002-9947-04-03545-7.pdf), here applied only along unmarked directions. Moving along one such track, its projection onto an appropriately oriented normal to $`u`$ strictly increases in each traversed rhombus. At the shared midpoint of consecutive rhombi, they are on opposite sides of the edge, so one can continue with the same oriented normal. Thus the track does not loop, and the finite graph permits it to end in either direction only at a hull side parallel to $`u`$. It cannot end at a nonordinary face or triangle, since its direction would have been marked there. Including an edge starting on the hull gives the same two-ended track through its incident quadrilaterals.

A strictly cornered convex hull has at most two sides of a given unoriented direction, and if it has two they have opposite directed orientations. Hence every unmarked direction has a single track crossing the hull between those two parallel sides. For two different unmarked directions, the four endpoint midpoints alternate along the hull: the directed side angles, in counterclockwise order up to a cyclic shift, are $`u,v,-u,-v`$. Two proper arcs joining alternating points in a disk meet. Here they can meet only inside an ordinary rhombus of the unit graph, since their midpoints on edges of different directions are distinct. Its two side directions are the chosen directions. The acute angular difference between them is therefore strictly larger than $`60^\circ`$. On the circle of unoriented directions (circumference $`180^\circ`$), there can be at most two directions at pairwise circular distance strictly greater than $`60^\circ`$. This proves $`r\le3T+b_*+2`$.

Every unit hull side is among the $`r`$ directions, each occurring at most twice on the hull, so $`m-g\le 2r`$. This proves the second bound.

## Implications and limits for the conjecture

At a finite-multiplicity order, the [hull and contact connectivity results](hull-endpoint-density.md) give the two hypotheses and $`m\gg n^{1/4}`$. Therefore
```math
       g+6T+2b_*+4\gg n^{1/4}.
```
For example, a unit-sided hull whose ordinary triangles all have one orientation must have $`\Omega(n^{1/4})`$ unit-edge incidences at nonordinary faces. More generally if $`g,b_*`$ are $`o(n^{1/4})`$, the number of triangle orientations must grow at least on the hull scale. Independently, the [bounded-rank direction obstruction](bounded-rank-contact-direction-obstruction.md) gives $`3T+b_*+2\gg\log\log\log n`$, with no assumption on $`g`$.

The inequalities leave open the common geometric scenario in which many hull sides are nonunit or many bounded faces are more complicated than unit triangles and rhombi. There is no uniform positive area penalty for an individual nonordinary face established here, so these combinatorial lower bounds cannot yet be contradicted by density estimates. They are necessary conditions, not a construction of additional minimizers.
