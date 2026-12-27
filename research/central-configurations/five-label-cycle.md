# The five-label case of the edge criterion

The proposition at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md also holds with **five** retained labels and all five coordinates of the primitive edge direction nonzero. In particular a homogeneous binomial with positive coefficient ratio other than 1, involving exactly five labels, has a finite generic fibre for the normalized signed planar equations. The body number $`N`$ can exceed five.

In the valuation construction take four independent rows orthogonal to the primitive direction on the five retained labels. The root lifting, pruning of outside labels and final product are unchanged. It remains to exclude a simple all-ordinary cycle in the graph with separate coordinate classes. We give that argument here.

## Two graphs

On such a cycle make the ordinary body pairs into the edges of a second graph $`L`$ on the five labels. The edges of $`L`$ inherit alternating signs in their cyclic order in the **depth graph**. The signed incidence vector $`\Delta`$ on the body labels is either zero or has all five coordinates nonzero, since the only relation on the five mass values is a multiple of the primitive direction. All five values are distinct. A cycle using fewer labels is excluded by the same argument as for four labels, since no proper subset has a nonzero relation.

We use two restrictions.

1. Three body labels forming a triangle in $`L`$ have a prescribed order in the depth cycle. The two edges meeting the body with largest mass value cannot share a depth, even numerically, by the third-side bound. In each coordinate the smallest of the three depths is attained at least twice. Thus the third edge, joining the two lower bodies, must share one column with each higher edge. Indeed it shares the lesser depth of each column and cannot share both with just one of the two edges, since these two edges have different mass-value sums from the third. The corresponding classes agree because the edges meet at a body. Consequently the low pair on the triangle is adjacent to both higher edges in the depth cycle. Those higher edges have the same sign, opposite to the low pair.
2. An edge belonging to two triangles in $`L`$ cannot be the low pair in either. Otherwise both neighbours in the depth cycle would already be assigned by that triangle, leaving no neighbour for the other triangle. This rules out a complete graph on four bodies, by taking its two lowest labels.

The length is even, at most ten and at least four. A parallel pair was already excluded by the two-smallest-label argument in the four-label proof.

## Four edges

Zero signed counts would require every degree of $`L`$ to be even, impossible with five active bodies and four edges. Thus all signed counts are nonzero. The two edges of each sign must intersect in a body. Otherwise four distinct bodies occur once apiece with that sign. The two edges of the other sign must use at least three bodies, of which at least two belong to those four. At most one can be used twice with the other sign, giving a zero signed count somewhere.

View the four depth edges as a two-by-two array, with rows the left vertices and columns the right vertices. Each row uses at least three bodies, so the row supports intersect. The two row depths must therefore be different, since classes at the same depth that intersect would be identical. The same holds for the columns. Call each larger depth fine and each smaller depth coarse. All five bodies lie in the coarse class in each column of coordinates, by nesting and the two intersections.

The coarse-coarse edge must join the two smallest mass values. In fact any pair of bodies in its two classes has at least its two depths, and the ordinary upper bound prohibits a smaller mass-value sum. This argument applies to any edge within the intersection of its two classes.

The fine-fine edge has the same sign as the coarse-coarse edge and therefore shares a body $`i`$ with it. Each mixed edge has both endpoints of the fine-fine edge in the intersection of its two classes. It must use the two smallest mass values in that intersection. Since $`i`$ is among the two smallest globally, each mixed edge uses $`i`$. Its signed count is then zero, impossible.

## Six edges

If all signed counts are zero, every degree is even. The five degrees must be $`4,2,2,2,2`$, so the graph consists of two triangles with one common vertex. In each triangle the highest body must have degree at least four, since its incident triangle edges have equal sign. Hence that common vertex is highest in both triangles. Four edges bearing it cannot be pairwise nonconsecutive around a six-cycle.

Suppose instead that no signed count is zero. Then both lower bodies of any triangle have degree at least three, because their two incident triangle edges have opposite signs.

If there is a universal vertex, the remaining two edges are disjoint or have a common endpoint. In the disjoint case only the universal vertex has degree at least three, impossible. In the other case the only bodies of degree at least three are the universal vertex and the common endpoint. Their pair would be low in both triangles, again impossible.

With all degrees at most three, the only degree lists are $`3,3,3,2,1`$ and $`3,3,2,2,2`$. In the first case deleting the leaf leaves four vertices with five edges. The two triangles share one edge. One of the two vertices off that edge still has degree two in $`L`$. It must be highest in its triangle, making the common edge low, a contradiction.

For $`3,3,2,2,2`$ a triangle must use both degree-three bodies as its low pair. The remaining edges must form a path between them through the two other degree-two bodies, because the triangle's third vertex has used both its edges. All three path edges have the same sign, since every degree-two body has two like signs. Together with the triangle this cannot give three signs of each kind. If there is no triangle, the two degree-three bodies are nonadjacent, since adjacent ones would have a common neighbour among the other three bodies. Thus the graph is complete bipartite with parts of sizes two and three. Each of the three degree-two vertices contributes its two edges with equal signs, so there cannot be exactly three positive edges.

## Eight or ten edges

Ten edges contain a complete graph on four vertices. With eight edges, if the missing pairs intersect there is also such a complete graph. If they are disjoint there is a universal body and a four-cycle on the others. Each spoke lies on two triangles and so cannot be low in either. The universal body must therefore be highest in all triangles. All spokes have the same sign, opposite to the rim edges. The mass relation would make four times its value the sum of four strictly smaller values. This is impossible.

This excludes all ordinary cycles, so the argument with the odd multiple of the primitive relation and the alternating product proves the assertion.
