# The face angular budget does not count all higher-arity defects

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This identifies exactly what the angular-deficit bound can charge per face, and gives a local counterexample to extending the fixed cost of ternary defects to all imbalanced faces.

## A global metric budget

In the hull-augmented unit contact graph of a finite-multiplicity optimizer $`X`$, let $`\mathcal F_1`$ be the bounded faces whose sides are all unit. The orientation class of a side is its angle modulo $`\pi/3`$, so classes live on a circle with the short-arc metric $`d`$. For $`F\in\mathcal F_1`$, let $`M(F)`$ be the minimum spanning tree length in that metric on the **distinct** orientations of its sides, and set $`M(F)=0`$ if there is just one orientation. Then
```math
  \sum_{F\in\mathcal F_1} M(F)=O(D).
```
Consequently at most $`O(D/\eta)`$ faces have two side classes at distance at least $`\eta>0`$, independently of their arity. One may also choose one spanning tree per face so that the total number of their links of length $`\ge\eta`$, counted with multiplicity across faces, is $`O(D/\eta)`$. This describes what is available to connect directions across several different shapes, rather than just ternary faces.

To prove this, use the [truncated Voronoi deficit](quantitative-hexagonal-interior-patches.md) $`\Delta_x`$, whose sum over $`X`$ is $`O(D)`$. Below the fixed small cutoff, all exact unit directions incident at $`x`$ are among the six near-hexagonal directions, hence any two differ modulo 60 degrees by $`O(\Delta_x)`$; above the cutoff the same estimate holds with a larger constant since $`d\le30^\circ`$. Consecutive side directions in an all-unit face differ by at most $`C\Delta_x`$ at their common vertex. Reversing the edge that arrives at the vertex has no effect modulo 60 degrees. There are at most six unit neighbors at a separated site, so at most six corners of all-unit bounded faces to charge there. Summing the costs of all the cyclic direction walks therefore gives $`O(D)`$. Each walk connects its face's orientation vertices and contains a spanning tree after dropping loops and any superfluous edges. This proves the tree budget. The distance between two orientations of the face is at most its spanning-tree length, by the metric triangle inequality.

In particular the [unit ternary faces](balanced-additions-and-ternary-saturation.md) cost a fixed amount each because the surviving generator has fixed nonzero angle. For extension to higher arity one would need an additional reason why an imbalanced face must pay a fixed angular charge. The following family rules that out as a purely local consequence of saturation and unit separation.

## A strictly saturated pentagon with five arbitrarily close imbalanced directions

For positive $`\delta`$ tending to zero put
```math
 c=\cos\delta,\qquad s=\sin\delta,\qquad
 \alpha=\arccos(1/2-c),\qquad h=\sin\alpha .
```
In order, take the five points
```math
 A=(0,0),\quad B=(c,-s),\quad C=(2c,0),\quad
 D=(c+1/2,h),\quad E=(c-1/2,h).
```
(The vertex labeled $`D`$ here is not the global diameter.) The cyclic edge directions are
```math
 -\delta,\ \delta,\ \alpha,\ \pi,\ 2\pi-\alpha,
```
and every side has length one. The directions are strictly ordered with all turning gaps between zero and $`\pi`$ for small positive $`\delta`$; thus the pentagon is strictly convex. Its diagonal $`AC`$ has length $`2c>1`$, the diagonals $`AD`$ and $`CE`$ have squared length $`1+2c>1`$, and $`BD,BE`$ have squared length $`1/4+(h+s)^2>1`$ since $`h\ge\sqrt3/2`$ for small $`\delta`$. These are all the diagonals, so there is no unwanted unit chord and no violated pair distance.

The three triangles $`BCD,BDE,BEA`$ triangulate the pentagon. At $`\delta=0`$, they are all equilateral with side one, even though $`B`$ lies on the straight side $`AC`$. They remain nondegenerate and have circumradii strictly less than one for all sufficiently small $`\delta>0`$, by continuity. Any point $`Z`$ in one of the triangles has distance less than one to at least one of its vertices: the barycentric-weighted mean of the three squared distances is $`R^2-|Z-O|^2\le R^2<1`$, where $`O,R`$ are the circumcenter and circumradius. Thus the open pentagon admits no unit-separated additional site even without considering any outside points.

Finally $`2\pi/3-\alpha>0`$ and $`2\pi/3-\alpha=O(\delta^2)`$. Modulo $`\pi/3`$, the five directions are represented by
```math
 -\delta,\quad \delta,\quad \alpha-2\pi/3,\quad 0,\quad 2\pi/3-\alpha .
```
They are all distinct for small positive $`\delta`$, and each is a singleton class and therefore imbalanced. Their metric span is $`2\delta\to0`$; even locally saturated strictly convex faces with five-way imbalance have no uniform positive tree cost. The construction is exact and purely local, with no claim that these pentagons occur at global minimizers or can tile a large region.

## Remaining gap

The metric budget limits the total amount of orientation variation, not the number of narrow higher-arity faces transmitting it. To extend the fixed-generator obstruction, one needs control on networks of these narrow faces (for example, a rigidity or a global packing obstruction) rather than a count obtained solely by charging each face a constant. Neither the local pentagon nor the metric bound resolves the full conjecture.
