# A torus triangulation with few repeated edges

**Lemma (draft).** Let a connected cellular triangulation of the torus have no loops, three distinct corners on each face, and a vertex incident with every repeated edge, with no multiplicity greater than two. Then it admits a three-edge-coloring with every face rainbow.

We use the classification of Inoue, Kawarabayashi, Miyashita, Mohar and Sonobe, [arXiv:2505.07002](https://arxiv.org/abs/2505.07002), Theorem 1.3 and §2, and Jaeger's theorem on cubic graphs with at most one crossing (Ars Combinatoria 9, 1980, 283–287).

## Small cuts

Take a counterexample with the fewest faces. Its cubic dual G is connected. A set of cut edges in G gives a null-homologous even subgraph modulo two in the triangulation, being the boundary of the corresponding union of faces. Thus there is no bridge. A cut of size two or three must be a digon or triangle in the triangulation, since loops are absent. Being a simple closed curve with zero mod-two class on the torus, it bounds a disk.

For a digon, discard the open disk and identify its sides, matching corresponding endpoints. The result is a torus triangulation with fewer faces and no extra parallel pair. A coloring extends across the disk. Indeed, properly four-color the vertices of the disk by the Four Color Theorem applied to the underlying simple planar graph. Taking differences in the Klein four-group gives rainbow triangles and the same nonzero color on both sides of the digon. Permute colors to agree with the prescribed color. The analogous triangle reduction replaces a disk containing more than one face by one triangular face. The three boundary colors from the disk are distinct and can again be matched in any prescribed order.

Hence G has no 2-edge cut, and every 3-edge cut isolates a single vertex. Parallel edges of G would give a 2-edge cut unless G has just two vertices, impossible here since then the triangulation would have just one vertex. Loops in G would force a bridge. So G is simple and cyclically 4-edge-connected.

## The toroidal obstruction

By the classification, G is the Petersen graph or has a four-edge cut separating the island obtained from the Petersen graph by deleting two adjacent vertices (Figure 2 and Definition 2.2 of the cited paper). Indeed a reduction sequence to the Petersen graph cannot start with a cyclic cut of size two or three. In the Petersen case the triangulation has five vertices and fifteen edges by Euler's formula, exceeding the allowed fourteen (ten distinct pairs and at most four extra copies).

Let X be the island and Y the other connected side. The four edges are a bond since G is 3-edge-connected. Consider the orientable regular neighborhoods of X and Y separately. On each, mark the four attachment intervals of the cut bands. Write h for the genus of a neighborhood and p for its number of boundary circles with marks. We claim that on **each** side

```math
2h+p\ge 2 .
```

The island is a subdivision of the complete graph on four vertices with a subdivision vertex on each edge of a four-cycle. Its four terminals cannot lie on one face in a planar embedding, because every face of the unsubdivided graph is triangular. This proves the claim for X.

For Y, restore the two edges specified by the reduction of X. The resulting graph is uncolorable by the low-cut reduction theorem (Lemma 2.3, or the chosen reduction sequence). It is bridgeless. Each restored edge lies on a cycle since Y is connected. A bridge among the other edges would split Y with each restored pair on one side. If the split separates the two pairs, the cut on either side has size three in G. Each such side would have to be a single vertex, so G would have ten vertices, already excluded by the edge count. If all four terminals are on one side, G itself has a bridge. The same three-cut argument rules out coincident terminals on Y for a graph larger than ten vertices. If h were zero and p one, the two edges could be drawn in the same face with at most one crossing. By Jaeger's theorem this is impossible. This proves the claim for Y.

## Counting the faces at the cut

Cap unmarked circles of the two neighborhoods by disks. Attach the four bands, and let b be the number of remaining boundary circles. Each uses at least two long sides of bands, because every band changes side between X and Y. There are eight such long sides in total. Capping the b circles now gives the torus since the embedding is cellular. Thus

```math
0=(2-2h_X-p_X)+(2-2h_Y-p_Y)-4+b,
\qquad b\le4 .
```

Equality is forced in both lower bounds. Since each p is positive, both sides have genus zero and two marked circles, and all four remaining boundary circles use exactly two long sides apiece.

On X a marked circle with only one interval would make the two sides of that band belong to the same face, giving a loop in the triangulation. Thus the distribution is two and two. At each marked circle of X with intervals i,j, the two arcs between these intervals belong to two different faces, each running along both bands i,j. The corresponding two edges of the triangulation therefore have the same endpoints. The second marked circle gives another parallel pair. Its two faces are disjoint from the first two as a set of faces, since each remaining boundary circle uses just one arc on X. Thus the two parallel pairs in the triangulation have disjoint endpoint sets. This contradicts the hypothesis and proves the lemma.

## One noncontractible loop

**Companion lemma.** In a connected cellular triangulation of the torus with one loop, a noncontractible one, there is a rainbow edge coloring. In this statement there is no restriction on parallel pairs. Faces are triangular walks. We only use this lemma when the dual is connected and cubic.

The dual has no bridge. A bridge would give a null-homologous one-edge cycle in the triangulation by taking the boundary modulo two of the faces on one side of the bridge. Only the loop could be such a cycle, and its class is nonzero on the torus.

Delete from the dual the edge crossing this loop. The rest is planar, since it is disjoint from the loop and cutting the torus along the loop gives an annulus. If the original dual were uncolorable, the classification used above would make it Petersen-like. In particular it would contain the Petersen graph as a minor. To see this directly, each reduction in the sequence to Petersen produces a minor. For a two-cut or three-cut contract the connected discarded side to a vertex, suppressing a degree-two vertex as needed. For the four-cut, any prescribed pairing of the four subdivision vertices in the island can be joined by two vertex-disjoint paths. Neighboring subdivision vertices can be joined through their common corner. For opposite pairs on the subdivided four-cycle 1234, join the marks on 12 and 34 via the diagonal 13, and those on 23 and 41 via 24. Delete unused edges and contract along these paths.

A **cubic** minor gives a subdivision subgraph. In a minor model of Petersen, retain in each connected branch set a tree spanning its three attachments, then use their median as the branch vertex. The three paths to the attachments are internally disjoint, allowing paths of length zero. Thus a Petersen subdivision in the dual would itself become planar after at most one edge deletion. That is impossible. Petersen minus any edge has 10 vertices, 14 edges and girth at least five. It is bridgeless by 3-edge-connectivity, so the plane girth bound would give at most 13 edges. This proves the companion lemma.
