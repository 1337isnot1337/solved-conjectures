# A smallest counterexample with representativity two

**Theorem.** The minimum number of triangles in a loopless even triangulation of the orientable double torus with no Grünbaum coloring is **18**. This minimum is attained at representativity exactly two.

This answers the S₂, r = 2 question in [Kotrbčík, Matsumoto, Mohar, Nakamoto, Noguchi, Ozeki and Vodopivec, Table 1](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=3) in the negative. See also the [journal record](https://doi.org/10.1002/jgt.22169). In that question all vertex degrees must be even, but **parallel edges are allowed**. The construction has such edges. The usual simple double-torus problem is still open.

## Seven oriented cycles

Take polygons with these boundary cycles, in the listed directions, starting the face indices at zero.

```text
12  0  4  2  7  3  5  1 14 15
 7  6  1  5  4  0  8  3
 6  7  2  9 11 10 15 14 17 16
 6 16 10 11 13 17 14  1
11  9  8  0 12 13
 9  2  4  5  3  8
12 15 10 16 17 13
```

Glue reverse edges, matching labels. Each directed edge occurs once, as does its reverse. The graph is connected and cubic, and each cycle has distinct vertices. At each vertex the rule sending the incoming neighbor to the outgoing neighbor is a permutation of three neighbors without fixed points. Hence it is a single cycle, verifying that the gluing has a disk neighborhood there. We have a closed orientable surface with Euler characteristic

```math
18-27+7=-2.
```

Its dual is our triangulation. Each vertex of the cubic graph lies on three different facial cycles, so the dual triangles have three distinct corners. The degrees in the dual are 10, 8, 10, 8, 6, 6, 6. There are no loops. The edges 0–4 and 1–5 both border faces 0 and 1. Their duals give a simple digon. Deleting the two edges keeps the cubic graph connected, so this digon does not separate the surface. Otherwise cubic vertices on its two sides would be disconnected. It is essential. Representativity equals the shortest essential cycle length in a triangulation, so it is two here.

## Why no coloring exists

The cubic graph is a Blanuša snark. Here is a direct check. Use the Petersen notation consisting of an outer cyclic list of five vertices and a corresponding inner list, with the inner edges joining positions two apart and the spokes joining corresponding positions.

Take the induced subgraph on {0, 2, 3, 4, 5, 7, 8, 9}. The edges leaving it are 0–12, 7–6, 5–1, 9–11, in that order. There are two Petersen graphs hidden in the display.

- On this side add adjacent vertices 18 and 19. Join 18 to 0 and 7, and 19 to 5 and 9. The lists are (0, 4, 2, 7, 18) and (8, 5, 9, 3, 19).
- On the complementary side add edges 12–6 and 1–11. The lists are (1, 6, 16, 10, 11) and (14, 12, 17, 15, 13).

In a Tait coloring the four cut colors sum to zero in the Klein group. If the first two differ, so do the last two, with the same sum. The first Petersen graph would be colored by assigning that sum to 18–19. If they agree, so do the last two, and the second Petersen graph would be colored. Both are impossible. Indeed every perfect matching in Petersen leaves two pentagons, whereas the complement of a color class has alternating even cycles. For the perfect matching check, the number of spokes must be odd. Three would require the remaining two indices to be adjacent on both pentagons. Five leaves the two pentagons, and with one spoke the rest of the matching is forced and gives two pentagons again.

As an independent check the displayed cubic graph has 19 perfect matchings. The complement lengths are 5 and 13 in twelve cases, 9 and 9 in four, and 5, 5 and 8 in three.

## Lower bound

Consider a loopless even triangulation of the double torus with no coloring and fewer than 18 triangles. A cut of the cubic dual of size at most three is the mod-two boundary of a set of triangles. Thus no bridge is possible, and any cut of size two or three gives a simple separating digon or triangle. Indeed the edge set has even degree everywhere and the cycle has zero mod-two class. A loopless triangular walk has three distinct corners.

Whenever such a cut separates cycles in the dual, split along it and close both sides. At a triangle add a triangular face. At a digon identify the two edges, matching endpoints. Topologically one can first cap the digon with a disk and then collapse it across to an interval. Both resulting closed triangulations are loopless. If both admit colorings then the original does too, by permuting the three colors on one side. Each triangular cap is rainbow and both copies of an identified edge have the same color. Keep an uncolorable side and repeat. Each step decreases the face count, since the discarded side contains a cycle in its cubic fragment. **Parity of degrees is not assumed during the reduction.**

The final dual is bridgeless, with no two-edge cut and with every three-edge cut isolating one vertex. A connected cubic graph with a cut of size two has cycles on both sides, and an acyclic side of a three-edge cut can only be a single vertex. A parallel pair would imply a two-edge cut, apart from the colorable graph on two vertices. A loop would imply a bridge. A triangle would give a cyclic three-edge cut except in the colorable complete graph on four vertices. Thus we have a simple cyclically four-edge-connected snark of girth at least four.

By the **weak** column in [Brinkmann, Goedgebeur, Hägglund and Markström, Table 2](https://arxiv.org/pdf/1206.6690#page=8), the only such graph below order 18 is Petersen. This is the published small-order enumeration used in the lower bound. Its facial walks in our orientable embedding are simple cycles, since the primal has no loops and a repeated vertex on a cubic facial walk would force a repeated edge.

For completeness, the following tiny calculation classifies the possible facial lengths of Petersen here. Fix a cyclic order at one vertex, since global reversal preserves the lengths. At each of the other nine choose one of two cyclic orders. Follow the directed edges, always taking the next edge in the cyclic order after the one just traversed. Reject any orbit repeating a vertex. Of the 512 choices, 20 survive. All have lengths 5, 5, 5, 6, 9. Thus the core triangulation is toroidal, with **four odd vertices**.

## Why one additional handle does not suffice

Reverse the reductions. Initially let every triangular face of the core be a separate region. At every step these regions have the same triangular boundaries combinatorially, with the same core corner vertices. Their interiors may acquire new edges, vertices or topology.

- Replacing a face by a triangulated surface with that triangular boundary enlarges the region that contained the face.
- Expanding an edge into a triangulated digon attaches the inserted surface to the region on one chosen side along the edge. If it was a boundary edge, use the copy on the far side as the new boundary. If it was internal, the insertion is internal as well.

Consequently each region is a connected orientable surface with one simple triangular boundary. The interiors are disjoint and contain no core vertices. Their genera add to the increase in genus, by Euler characteristic. Exactly one region has genus one and all others are disks.

In any disk region all interior degrees are even in the finished triangulation. Properly three-color the disk's vertices by propagating from one triangle. Circling an interior vertex is consistent by even degree, and these walks generate all consistency checks since the disk is simply connected. More explicitly, the adjacency graph of its triangles with the dual cells about interior vertices filled in is a spine of the disk. The three boundary vertices have distinct colors. At a boundary corner its neighbors in the disk alternate between the other two colors, starting and ending with different colors. Its degree in the disk is therefore even. Replacing one core face by this disk adds an even number of incident edges at each corner, namely the degree in the disk minus two.

At least one of the four odd core vertices misses the sole region of positive genus. Its degree stays odd, a contradiction. This proves minimality.

## Verification and scope

Run `python3 check_even.py` from this directory. The [standard-library verifier](check_even.py) checks the surface, the essential digon, the two Petersen identifications, all matching complements and the 512 rotation choices. It does not need a graph database. The lower bound separately invokes the published enumeration above. The upper bound can be checked just by reading the cycles.

The underlying graph is classical. The claim here concerns its even orientable embedding and the extremal argument. [Orbanić, Pisanski, Randić and Servatius, §3](https://www.researchgate.net/publication/27187061_Blanusa_double) give the torus embedding of the 19-matching graph and a double-torus embedding of the *other* 18-vertex snark. Their displayed face lists include odd lengths.
