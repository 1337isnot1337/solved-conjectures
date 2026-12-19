# Folding a boundary on the torus

Let X be a simplicial triangulation of a torus with one disk removed, with a simple boundary of length k. A chord here means an edge off the boundary joining two boundary vertices. Suppose no chord cuts a disk off X. This holds on either side of a **shortest simple cycle separating the handles** in a simplicial double torus. Indeed, removing such a disk from that side replaces an arc of at least two edges by the chord and gives a shorter separating cycle.

**Theorem.**

1. For any two nonadjacent boundary vertices, there is a Grünbaum coloring of X with Klein sum zero on the boundary arc between them, hence on both arcs.
2. If k is at least five, for **any two different boundary edges** there is a Grünbaum coloring of X assigning them different colors.

Colorings may depend on the choice of vertices or edges. In particular adjacent boundary edges can be made equal by part 1, or different by part 2. The theorem concerns all orders of triangulations.

## The fold

In the capping disk join two nonadjacent boundary vertices by an arc and contract the arc. This identifies its endpoints to a vertex h, leaving two regions to fill, one for each of the old boundary arcs. Topologically the capped surface is still a torus. Fill a region of length at least three by a fresh center joined to its corners, or by a single face if its length is three. For a digon identify the two sides pointwise matching corresponding endpoints. Equivalently draw one triangle between the two sides and the contracting arc, then collapse that triangle to the identified edge. This fold gives a cellular triangulation. At the middle vertex of the digon the link interval closes to a circle, and at h the two incident sectors are joined. Boundary edges of X descend to edges, possibly the same edge. Every old face remains a triangular walk.

If the original vertices were nonadjacent **in the graph**, all repeated edges have multiplicity two and meet h. Otherwise the edge between them becomes the unique loop. This loop is noncontractible. In the original capped torus it was the chord closed by the contracting arc. If that curve bounded a disk, the chord would cut a disk off X, since the closing arc splits the cap into disks. The digon folds do not change its homotopy class. The [two torus lemmas](ONE-PAIR.md) therefore give a coloring in either case. Pull it back to X. The sides of a folded digon have equal colors. In every other region summing the triangle equations gives a zero boundary sum. This proves part 1.

## Distinguishing two edges

For adjacent edges, add their ear in a capping disk and fill the rest with a fresh center. The ear may duplicate one chord, covered by the first torus lemma. Its two boundary edges have different colors.

For nonadjacent edges, deleting them from the boundary leaves two paths. Both have positive length, and at least one has length at least two. Choose a path of length at least two. If any such path has endpoints joined by a chord of X, choose one with this property. Apply the fold at the endpoints of the chosen path. Fill its region as above.

In the second region the two marked edges now meet at h. If the other path has length one, use a single triangle. Otherwise put in the ear at h containing both marked edges, and fill the remaining region using a fresh center. If the path chosen for the fold had a chord, the resulting loop is noncontractible and the companion lemma allows any extra parallel edges. If it had no chord, the ear diagonal cannot duplicate an exterior edge, by the choice of which path to fold. Its endpoints are distinct from h. Thus all repetitions are doubles at h, covered by the first lemma. In either case the marked edges are on one triangle and so have different colors. This proves part 2.

The choice of the path matters. Folding a chordless path while duplicating a chord on the other path could create two disjoint pairs of parallel edges. The first torus lemma does not cover that situation.

## Consequences

For a shortest separating pentagon only **rows 2 and 3** of the [ten-row table](FIVE.md) remain. In the first row every pair on the left meets positions 1 or 2, so those adjacent edges are always different. In the last seven rows every pair on the left meets 0 or 1. Both conclusions contradict part 1. This reduction is independent of the homology test for vertex colorings.

The second assertion also rules out an [involution at a shortest separating hexagon](INVOLUTION.md) in an uncolorable double torus. The quadrilateral threshold is real in the proof. When two marked edges are opposite on a quadrilateral, both paths between them have length one.
