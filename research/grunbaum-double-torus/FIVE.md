# Ten possible conflicts at a separating pentagon

**Necessary conditions.** Cut a triangulated double torus along a simple five-cycle separating the two handles. Label the edges 0 to 4 in cyclic order, using the same labels on both sides. If the triangulation has no Grünbaum coloring, the two supports must be one of the ten rows below up to simultaneous dihedral symmetry and exchange of sides. The calculation does not assume that the cycle is induced. It also gives restrictions on ordinary vertex four-colorings.

For a shortest cycle separating the handles, [boundary folding](FOLDING.md) excludes all but rows 2 and 3.

## The support graph

Every side has a coloring, since one can fill the hole by a new vertex joined to its five corners and apply the torus theorem. The boundary sum in the Klein group is zero, so all three color multiplicities are odd. They are 3, 1, 1. A word up to color permutation is therefore specified by the unordered pair of positions carrying singleton colors. Put these pairs into a simple graph on the five edge positions, with one edge per possible word. As for quadrilaterals, gluing fails precisely when the two graphs have disjoint edge sets.

Every nonisolated vertex in the support graph has degree at least two. Fix a realized pair ij. In the cubic dual take the two-color paths using the singleton at j and the tripled color. Swap the colors along the path starting at j. It ends at a tripled-color position k. The new pair is ik. Interchange the roles of i and j to finish.

## Eleven tests from disks

Use the following fillings.

1. Join a new center to all five corners.
2. From any one corner draw the two diagonals triangulating the pentagon.
3. Cut off any ear with one diagonal and put a new center in the remaining quadrilateral.

Each capped map is a torus triangulation of the kind covered by the [parallel-edge lemma](ONE-PAIR.md). At worst, both added diagonals duplicate exterior edges. In that case they share their starting corner. Hence each support must intersect the set of words extending to each of the eleven disks.

For the extension test, take successive partial sums of the edge colors starting at zero. They give the vertex colors on the rim in a disk. Indeed triangle sums vanish, and all cycles in a disk are sums of facial boundaries modulo two. Conversely vertex differences in a proper coloring give the required edge colors. A diagonal requires different endpoints. A new center requires that fewer than four colors occur around it.

## A topological test

Suppose a rim word has four positions colored from a given pair x,y and every coloring with that word forces the x,y paths to connect **opposite** positions in that cyclic list of four. Such a coloring cannot come from a proper vertex four-coloring of the patch.

To see this, cap the hole by a disk and close the two dual paths with chords in the disk, crossing once. The two resulting simple closed curves have mod-two intersection one. In particular, one of them has odd intersection with the full x,y subgraph closed by these chords, since its self-intersection vanishes and all other components miss it. But for an edge coloring obtained from vertex differences, project the Klein group to the two-element group by sending x and y to one. The x,y edges are exactly the primal edges across that binary vertex cut. Their dual curves, closed in the disk, are null-homologous. For example, the binary labels on the corners extend to the regions of the disk cut by the two chords by switching at each chord, consistently even at the crossing. Taking the boundary of the union of regions labeled one gives the closed curves modulo two. This contradicts the odd intersection.

In particular **both sides of an uncolorable gluing at a separating quadrilateral have chromatic number at least five**. In the [two supports](README.md), take the two rim colors, using any second color for a monochromatic rim. Pairing adjacent positions would let a path switch move from A,D to B,C or conversely. The opposite pairing is forced.

For a pentagon, hold one singleton i fixed. If j has only one possible replacement k at i and k is opposite j among the other four positions, the same argument applies. The table lists the words left by this necessary test for vertex four-coloring. A dash excludes vertex four-colorability of that side. A surviving word need not be realized by a vertex coloring.

## Exact finite reduction

| Left support | Right support | Vertex words on left | Vertex words on right |
| --- | --- | --- | --- |
| 01 02 13 23 | 03 04 12 14 24 34 | — | 03 04 34 |
| 01 02 13 24 34 | 03 04 12 14 23 | 02 24 | 04 |
| 01 03 12 23 | 02 04 13 14 24 34 | 12 | 14 24 |
| 01 03 13 | 02 04 12 14 | — | — |
| 01 03 13 | 02 04 12 14 23 24 34 | — | 23 24 34 |
| 01 03 13 | 02 04 12 14 23 34 | — | 23 34 |
| 01 03 13 | 02 04 12 14 24 | — | 24 |
| 01 03 13 | 02 04 23 24 34 | — | 23 24 34 |
| 01 03 13 | 02 04 23 34 | — | 34 |
| 01 03 13 | 02 04 24 | — | — |

Run [five.py](five.py) with Python 3. The script enumerates all subsets of the ten possible pairs. The degree and disk tests leave 302 supports and 120 ordered disjoint pairs. Taking the lexicographically first representative under the ten simultaneous relabelings, sorting the two sides by size and then lexicographically, gives the ten rows. The program reports the vertex test in brackets. The table is an outer bound, with no assertion that any row is realizable.
