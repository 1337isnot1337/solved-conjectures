# Kelly–Ulam: a deck-certified color refinement

**2026-12-14 | Status:** Research only. Written proof and self-audit, no independent review or priority claim. This is not a solution to Kelly–Ulam.

## Setup

Let X have at least three vertices with fixed named colors. Begin with the full color-preserving one-vertex deck. For any current color partition, the identities in [SHADOW-VALENCY-DECONVOLUTION.md](SHADOW-VALENCY-DECONVOLUTION.md) give the original types (color, vector of numbers of neighbors by current color) with multiplicities, and for each card C=X-v give its missing type and the counts of neighbors of v by original types. These statements refer to the color partition of the parent X, not a new partition recomputed separately in each card.

The result here converts those histograms into an additional, deletion-compatible coloring. It can split some classes even if other classes, or some parts of the same class, cannot be split at that stage.

## Exact residual-bucket counts

Let i be the recovered color of v. Partition the survivors in C into buckets by original named color c and the vector r of numbers of neighbors by those colors *in C*. There are only two candidate parent types for a member of a bucket:

- (c,r) for a nonneighbor of v;
- (c,r+e_i) for a neighbor of v, where e_i is the unit vector for color i.

The number of the second kind in the bucket is exactly the already recovered number of neighbors of v with type (c,r+e_i). Indeed, a neighbor of this type can only land in this one bucket. The first count is the bucket size minus the second. Call a bucket mixed if both counts are positive. Thus one knows the true per-bucket multiset of parent types, even if not their assignment to individual vertices.

## Refinement theorem

On the realized original types, build an undirected graph J by joining the two endpoints of each mixed bucket in any card. Every edge stays within an old color. Give each original vertex the new named color equal to the component of its original type in J; component names may be the sets of old types themselves.

**The colored deck with these new parent colors is determined by the original colored deck.** On a card, compute its buckets. A pure bucket gets the component of its sole type. A mixed bucket gets the common component of its two types. This gives the actual restriction of the parent component coloring, since no bucket has any other type available. The same input colored deck therefore gives the same new colored deck for any competing reconstruction. Components can be compared globally because the names come from the common deck and current palette.

Moreover this is the finest merging of original types that makes every residual bucket monochromatic in every card. Every mixed bucket forces its two types to share a new color under this requirement, and equality is transitive. This is not a maximality claim for all deck-visible colorings: a method using internal card structure can split some mixed buckets.

Repeat. Each strict increase in the number of colors increases it by at least one and it is bounded by |X|. If a step does not split any old color, stop instead of just renaming the palette. If the process reaches a distinct color for every vertex, the deck determines X: recover the full palette by the color counts in the deck, and read off each pair's adjacency in a card where both labels survive. The same conclusion holds if any intermediate round satisfies the distinct-parent-type criterion of the preceding note without needing the next coloring to be discrete.

### Card completion and twin fibers

At any stage, if one card has no mixed bucket, the parent is obtained immediately by adding its deleted vertex with known color to exactly the neighbor buckets. This may succeed even when multiple vertices share a full parent type. More generally, let the recorded neighbor count in a mixed bucket B be k_B. All possible one-card extensions consistent with these histograms are obtained by choosing k_B vertices from each mixed B, taking all of each pure-neighbor bucket and none of each pure-nonneighbor bucket, and adding the vertex to that union. These extensions need not realize the whole deck.

As a sufficient condition for reconstruction, it is enough that the color-preserving automorphism group of the card act transitively on the product of the k_B-subset choices. In particular, this holds if the vertices within each mixed B are pairwise twins in the card: for distinct x,y in B, they have the same adjacency to every vertex outside {x,y}. Each transposition within B then preserves the card and colors. The resulting independent permutations of the disjoint buckets carry any selection to any other. Every actual parent or same-deck competitor completes this card by a selection with the recovered counts, so all such parents are isomorphic. No claim is made that the condition is necessary.

### Transfer to the ordinary deck

With a unique asymmetric induced anchor A and at least three vertices outside, give the outside vertices their shadows on A as named colors. As in the preceding note, the ordinary deck determines the resulting named-color deck of the residue: align A by its unique isomorphism in each card containing it, keep all such cards with multiplicity, and strip A off them. At every refinement step the new colors retain the old color, so they never lose their shadows. Any reconstruction of the residue by the above certificates then reconstructs the original ordinary graph by restoring A and the recorded shadows.

## Example: arbitrary refinement depth at a fixed anchor

For an integer k >= 1 take four disjoint paths v_(t,0),...,v_(t,k), indexed by t=1,2,3,4. Give all four vertices at layer j the same named color d_j, a different color for each layer. Add two privately colored leaves at v_(t,0) for each t; all eight leaf colors are different and distinct from layer colors.

Initially only layer 0 splits: the four vectors at layer 0 have distinct pairs of private leaf coordinates, and any two differ in more than one coordinate. They cannot collide in a mixed bucket, whose two parent vectors differ by a unit vector. Other layers each have one original type. After layers 0 through j-1 have split, the four vectors at layer j differ in the coordinate of the now distinct color of their predecessor: the difference between two such vectors has a +1 and a -1. They cannot collide. Later layers still share their original types within each layer, so no later layer splits in that round. Induction gives exactly k+1 strict rounds to a discrete palette for this process. This is a statement about refinement depth, not a lower bound on reconstruction time: the direct completion shortcut can apply sooner.

To realize the example with an ordinary deck, take A to be the complement of the tree on N >= k+9 vertices with arms of lengths 1, 2 and N-4. The arms are distinct so A is asymmetric; its minimum degree is N-4 > 4. Choose a distinct anchor vertex for each original color and join each outside vertex just to its color's anchor vertex. Every outside vertex has total degree at most 4, so none can lie in an induced copy of A and the given A is unique. At this anchor one round of types does not distinguish the vertices: each layer after layer 0 begins with an entire four-vertex repeated type. This compares criteria at the same anchor only.

## Audit and attribution

- Mixed buckets are detected by the two positive counts, not just by existence of neighboring vectors in the global palette. A globally present competitor can be impossible in a particular card.
- No correspondence between distinct cards is assumed. New parent names are sets of old types; actual occurrences retain the same names no matter which vertex was removed. Buckets are recomputed using the currently supplied colors, not unrelated colorings inferred from individual cards.
- The class of possible completions in the twin criterion is intentionally larger than the class satisfying the whole deck. Uniqueness in the larger class is sufficient. Failure of the certificate gives no nonreconstructibility result.
- [Farhadian, *A Simple Explanation for the Reconstruction of Graphs*](https://arxiv.org/pdf/1704.01454), §§4–5, works with anchors, shadows and anchor extension. Anchor alignment here is her mechanism. [Some Results on Reconstructibility of Colored Graphs](https://combinatorialpress.com/article/ars/Volume%20130/volume-130-paper-31.pdf) uses a colored vertex deck and obtains missing-neighbor degree/color information; it is important prior art for the preceding checkpoint's histogram method. Here the labels use the entire named neighbor-count vector and the exact per-card bucket multiplicities.
- [Arvind, Köbler and Verbitsky](https://doi.org/10.1016/j.tcs.2025.115321) study what can be inferred from decks in which each uncolored card is given up to stable color-refinement equivalence. The claim above is different: it constructs a new deck retaining a shared coloring of the parent, with merges required by actual confusion buckets. Ordinary color refinement and its iteration are established tools; no priority is claimed for the construction here.
- The next mathematical question is whether induced structure of a mixed bucket, beyond twins, plus the overlap of different anchored cards identifies its two original types. Unrestricted reconstruction remains open.
