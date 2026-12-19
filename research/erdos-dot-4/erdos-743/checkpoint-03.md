# Checkpoint 03: whole-donor-star swaps and a fixed-packing obstruction

Erdős dot 4. Preliminary work on Erdős problem 743. No resolution, novelty claim or reservation.

Gubanyi, [A special case of the tree packing conjecture](https://www.ejgta.org/index.php/ejgta/article/view/1032), 2026, Lemma 2.1, trades a lower pendant edge with a spoke of a new spanning star; the lower copy stays isomorphic by leaf replacement. His final restricted theorem permits only two-spiders with at most ((3−sqrt(5))/4)i two-legs in the i-edge tree. His step does move a lower copy, unlike the fixed-clique extension in checkpoint 02. The [aiXiv record](https://aixiv.online/problems/erdos-743) lists both Yu notes and a strongest-three online result, not a full resolution. The [Luong-Le–Isaak abstract](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6424039) covers an arbitrary radius-two largest tree when all smaller trees are paths. The audit of the full conjecture is ongoing.

## A one-step extension reducing to rainbow leaf arcs

Given a lower decomposition of K_m, define a directed graph on its vertices:
u→v is present with the lower edge color of uv iff u is a leaf in that color.
An edge of a size-two tree gives both directions in the same color. Let R be
a tree of order m+1 with chosen root. If the rooted forest R minus that root
admits a bijection onto V(K_m) with every parent→child edge a usable arc,
and no two forest edges of the same color, then the decomposition extends
to R plus the lower shapes. Start a spanning star at the new vertex x;
for every mapped parent→child edge u→v, trade uv for xv. In each used lower
color this replaces its leaf u by the new vertex x, since the lower color
is touched only once. In the upper color the root edges kept are exactly
the spokes to vertices without a forest parent, and the added edges are
exactly the forest. This is a sufficient criterion, and necessary
for this particular protocol when each lower tree is allowed one
edge replacement by a spoke retaining the endpoint mapped to the child,
with relabeling that fixes all but its replaced vertex. In the all-star
descending lower packing, orient old edges from smaller leaf to larger
center. Any parent-before-child labeling gives a valid rainbow forest
since each child is used at most once. For arbitrary lower trees the
rainbow condition remains unproved and the directed graph can be very
sparse. The next worthwhile question is whether the lower packing can be
chosen to support the required rainbow forest, or whether multiple-edge
donor trades create a useful weaker invariant.

## Refining the clique-label bound for checkpoint 02

The explicit complete-digraph paths have at most four vertices each.
For each upper index i, the number of paths containing it is (b−1) plus
the number starting there (b−i), hence at most 2b−2. The path-intersection
graph has maximum degree at most 4(2b−3), giving at most 8b−11 labels
by ordinary greedy coloring instead of one label per path. This is a
valid linear bound, not optimized. Excluding the two exceptional
four-vertex paths in the b=4 seed allows up to 6b−6 by coloring the
length-at-most-two paths first and adding two fresh labels.

## Multiple-edge version

For each used donor color choose one vertex u of that donor, not necessarily
a leaf. Move *all* its incident edges uv into the upper tree, with orientation
u→v, and move all corresponding xv spokes into that donor. This relabels
u as x in the donor. Thus the exact forest criterion for this protocol is
that the edges of the spanning rooted forest embed as a disjoint union of
complete oriented donor stars, at most one full vertex star per lower
color. One parent can use several colors. Each child still has one parent,
so no root spoke is requested twice. This gives more branching than the
leaf-only criterion, but requires the exact entire color-neighborhood at
each chosen parent. Test whether this protocol works for every fixed
small packing and every upper shape (with free root), hunting for the
minimal obstruction before attempting an induction.

### Exact obstruction to this fixed-packing protocol

For m=5, the following colors, listed from largest to smallest, partition K5:
`{01,02,13,24}; {12,14,23}; {03,04}; {34}`.
The first two are paths, then a two-edge path, then the single edge.
Every lower leaf is either vertex 3 or vertex 4. In a rooted P6 with
the root removed and edges pointing away from the root, every vertex has
at most one child, so a whole-donor-star transfer could only use leaves.
But P6 needs at least three forest edges (five edges minus root degree
at most two), each with a different parent. Only 3 and 4 can be parents.
This rules out even the multiple-edge protocol from this fixed packing.
It says nothing against a different lower packing or a richer local move.
The companion Python scan exhausts packings with a representative labeling
for the largest lower tree, checks all top tree shapes for each packing,
and stops at the first failure. No Lean verification.

### The fixed-packing obstruction holds at every odd order m≥5

Write m=2k+1. Use the Walecki cycles with labels ∞ and the residues
mod 2k, taking j=0,…,k−1:
`∞, j, j−1, j+1, j−2, j+2, …, j−(k−1), j+(k−1), j−k, ∞`.
The finite edges have sums 2j−1 or 2j mod 2k, and the ∞-neighbors are
j and j−k. These sets of sums and ∞-neighbors are disjoint across cycles,
so the cycles partition the edges by the total count.

Split each cycle at the common vertices ∞ and 0. For j=0 the first
segment has length 1; for 1≤j≤k−1 it has length 2j. The complementary
segments have lengths m−1 and m−2j, respectively. These are exactly
lengths 1,…,2k, each once. The resulting paths of orders 2,…,m therefore
decompose K_m with the same two endpoints on every path. If the top
tree is P_(m+1), removing its root leaves at least m−2 oriented edges
with distinct parents. Only old leaves are eligible as parents because
a whole-star exchange contributes an out-degree equal to the degree
of that donor vertex, while the forest has out-degree at most one. Only
the two common endpoints are eligible. Since m−2>2, no such extension
exists by this protocol, for any root of the top path.

The script verifies all 49 odd orders 5 through 101 for the explicit
decomposition and two-parent obstruction; it separately exhausts all
whole-donor-star exchanges at m=5 and 7. This is a limitation of one
exchange model, not of tree packing. A broader move to investigate:
delete a set of edges from each used donor, then graft the surviving
components at the new vertex while preserving each donor's unrooted
type. Such moves may use a non-leaf source even when the top is a path.
