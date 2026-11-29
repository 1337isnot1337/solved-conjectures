# Connector rings and bridge trees

**Partial result for [Gallai's path decomposition conjecture](README.md).**

Take disjoint connected pieces $`H_1,\ldots,H_r`$ with exactly one connector edge from each piece to the next cyclically. The two connectors may meet at the same vertex in a piece; for $`r=2`$ require the two edges to be distinct. For each piece replace its two connectors by two fresh leaf edges. Let $`a_i`$ be the ordinary path number of the augmented piece, $`s_i`$ its minimum with the two stubs on different paths, and $`g_i`$ its minimum with those two paths vertex-disjoint, or infinity if impossible. Then
```math
p(G)=\sum_i a_i-r+
\min\left\{\min_i(g_i-a_i),
\ \min_{i\lt j}(s_i-a_i+s_j-a_j)\right\}.
```
The correction lies in $`[0,2]`$, since splitting a path between its two stubs costs just one.

Cutting every connector in a global partition produces valid local partitions with total cost $`p(G)+r`$. In the reverse direction, start with local partitions and replace the virtual edges by the true connectors, joining the paths that meet them. If every piece connects both stubs on one path, this makes a cycle, not a path. If exactly one piece separates its two stubs, the joined path runs from one stub piece around the ring to the other, so these two pieces must be vertex-disjoint. If at least two pieces separate, the joins visit each piece at most once per global path, and are always legitimate. This characterizes the possible local data and proves the exact value. A cycle of three singleton pieces has correction two. Adding a private leaf in one or two of those pieces gives correction one or zero, respectively.

If the quotient of the pieces and connectors is a tree, arbitrary augmented optima always glue. A joined path projects to a nonbacktracking walk on the tree and thus cannot revisit a piece. The exact path count is the sum of augmented optima minus the number of connectors.

## Ears and subdivision

Add an ear between two distinct vertices of a connected host $`H`$, with length at least two and all interior vertices new. The ear interior is a piece in a two-piece ring. Its augmented graph is a path, with unrestricted cost one and separated cost two. Two nonempty paths covering a connected augmented path necessarily meet, so clean separation costs at least three (and can be impossible when the stubs share their port). The pure ear-side clean penalty is thus at least two; it cannot beat the two-separation term. The ring formula reduces to
```math
p(H+\text{ear})=\min(s_H,g_H-1).
```
Here $`s_H,g_H`$ are the costs for the two host stubs. This proves that any further subdivision of an already subdivided edge preserves the path number. A first subdivision never increases it, since the covering path can be subdivided. It decreases it by at most one: when the two edges at the subdivision vertex are on the same path contract the pair, and otherwise trim those ends and put the original edge on a singleton path. A bridge subdivision preserves the count by the bridge-tree identity.

## Degree-two neighborhoods in a minimum counterexample

In a minimum-order, minimum-edge counterexample, every degree-two vertex is on a triangle. Otherwise suppress it to a new edge between its nonadjacent neighbors; a partition of the smaller graph lifts by subdividing its covering path. Two leaves cannot share a neighbor, since their two edges form a path whose removal deletes both leaves and leaves a connected graph. A leaf cannot have a degree-two neighbor in a triangle. Two degree-two vertices with distinct supports that overlap at a common neighbor can be removed with a path through both low vertices and the common neighbor. The remaining graph stays connected because both support chords remain.

Here are the cases not covered by simply removing one path. If the two degree-two vertices $`x,y`$ have the same support $`\{u,v\}`$, remove them and take the path containing $`uv`$ in an inductive partition, written $`L-u-v-R`$. Replace it by $`L-u-x-v-y`$ and $`y-u-v-R`$. If a leaf at $`u`$ meets the support chord $`uv`$ of $`x`$, replace that path by $`L-u-x-v-R`$ and $`\text{leaf}-u-v`$. If the two degree-two vertices are adjacent, they are on the same triangle. Delete them, take any path meeting the third vertex, and partition its union with the triangle into two paths by extending its two segments at that vertex along complementary triangle arcs. If that third vertex is already an endpoint, extend at that end along two consecutive triangle edges and use the third as a singleton. If no such path exists the graph is the triangle and is not a counterexample. All replacements cost at most one extra path for two deleted vertices.

Consequently the supports of degree-one and degree-two vertices are disjoint and comprise only other vertices. The triangle neighborhoods and leaf edges are vertex-disjoint. With $`k`$ degree-two vertices and $`\ell`$ leaves one therefore has $`3k+2\ell\le |V(G)|`$. Related suppression and removal arguments appear in [Anto–Basavaraju](https://arxiv.org/abs/2211.07159) and [Botler–Jiménez–Sambinelli](https://doi.org/10.1016/j.disc.2019.01.020).

[Reproducible checks](verify_connector_rings.py).
