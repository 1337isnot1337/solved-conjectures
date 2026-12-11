# Two contracted edges in the plane

**Theorem.** Let G be a bridgeless cubic graph. Suppose that contracting two independent edges produces a simple planar graph. Then G is three-edge-colorable.

In particular the planar middle piece in [Ulrigg, §5](https://arxiv.org/pdf/2612.12823v1#page=9) cannot occur for **any** snark Y. This rules out the entire two-edge alternative of the conjecture following Lemma 2, regardless of which two auxiliary snarks are used. It leaves the one-edge toroidal alternative and the general double-torus question open. The proof requires no enumeration of snarks and no classification of toroidal graphs.

## Set-up

Choose a plane drawing of the contracted graph. At either exceptional vertex the four ends are partitioned into the two pairs formerly incident to the endpoints of the contracted edge. If the pairs do not alternate, restore the two cubic vertices and their edge inside a small disk. Do this at every such vertex. The remaining plane graph H is a contraction of a subset of the chosen edges of G. It is bridgeless since a cut of size one would lift to one in G. It has zero, one or two exceptional vertices of degree four. At each of them the prescribed pairs occupy opposite positions.

Use the three nonzero elements of the Klein group as colors. A **balanced** coloring of H has nonzero colors with sum zero at every vertex. Such a coloring exists. Properly four-color the plane faces using the Four Color Theorem on the loopless dual (ignore multiplicities), and take the sum of incident face labels on each edge. The sums telescope around every vertex. At every cubic vertex the colors are distinct.

Call an exceptional vertex **good** if opposite ends have different colors. In cyclic order its word, up to color permutation and rotation, must then be 1122. The other two possibilities are 1212 and 1111, both bad. If a vertex is good we can restore the contracted edge, coloring it by the common nonzero sum on either prescribed pair. Thus it suffices to make all exceptional vertices good.

## Path switches

Cut out small disjoint disks at the exceptional vertices. For any two selected colors, the edges in these colors form disjoint embedded paths and cycles. All their interior vertices have degree two in this subgraph. A single edge between exceptional vertices is allowed as a path. Interchanging the two colors along a path preserves all cubic conditions. At an exceptional vertex it preserves balance if an even number of its ends are switched.

In the disk or annulus outside the removed disks, consider a boundary X where all four ends have selected colors.

- If any path returns from X to X, some returning path joins adjacent positions. In fact a path joining opposite positions separates the two remaining ends. The other boundary, if present, is entirely on one side. The end on the other side has nowhere to go. Equivalently, cap the inner boundary and apply the separation property of a chord of a disk.
- If no path returns, there must be a second boundary Y, with four through paths joining X to Y. Their matching preserves adjacency around the rims. Cut along one through path to see the remaining three in linear order in a disk.

Switching any two adjacent positions of a bad word between its two selected colors makes it good. For a monochromatic word we can select either second color. Switching the two equal adjacent positions of a good word using its two colors makes it monochromatic.

First, a monochromatic bad vertex X can always be made good without making any good vertex bad. Choose a second color so that the two selected colors omit a color at the other boundary, unless it too is monochromatic in the color at X. If the other boundary is monochromatic in a different color, omit that color. When both are monochromatic in the same color and all paths go through, switching two adjacent through paths makes **both** good. In every other case with a color omitted there is a returning path, so switch one with adjacent ends at X. With just one boundary or with a return in the equal monochromatic case the same single-path switch works.

Now suppose a bad vertex X has alternating colors. Select those two colors. If there is a return, switch an adjacent returning path. Otherwise all four paths go through. If Y is bad, switch two paths with adjacent ends, making both vertices good. If Y is good, switch the two through paths having the same color at Y. They are adjacent at both rims. This makes X good and Y monochromatic, which the previous paragraph repairs without disturbing X.

In all cases the number of bad vertices can be decreased. Restoring the edges proves the theorem.

## An equivalent disk-coloring consequence

A plane graph with all faces triangular except two quadrilaterals, all facial boundaries simple, has a proper vertex four-coloring in which each quadrilateral uses exactly three colors. Run the path argument directly on its dual with the two degree-four vertices, starting with the differences of a proper vertex coloring. The argument also works with parallel edges of the dual. After the switches the edge colors still integrate to vertex labels, since the group sum on every facial walk is zero and plane facial walks generate the cycle space. The good word 1122 has exactly three distinct partial sums around the quadrilateral.

## Check and limits

[annulus.py](annulus.py) checks the short switching argument by a separate finite calculation. It starts with all 441 pairs of balanced words. For every choice of two colors it allows every perfect matching of the selected ends consistent with the two necessary path restrictions above, even if it may be unrealizable. For each matching it tries all subsets of the paths, retaining only switches keeping both words balanced. A state survives a round if for every choice of colors some allowed matching keeps all switches in the preceding unresolved set. The unresolved counts are 297, 84, 0. The written proof stands independently of the script.

The [doublecross theorem](https://doi.org/10.1016/j.jctb.2015.12.006) concerns two crossings incident with a common region. Here the two local drawings may be far apart, but each crossing is repairable by contracting an edge. No claim is made about arbitrary graphs of crossing number two. The proof uses that the complement of two small disks on a sphere is an annulus. On the torus two returning paths can connect opposite pairs, exactly the issue with the remaining construction.
