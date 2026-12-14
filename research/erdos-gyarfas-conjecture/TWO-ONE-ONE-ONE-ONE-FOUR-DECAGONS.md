# Four lifted decagons in the remaining marked simple planar case

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Directly self-audited structural restriction. No independent review, priority claim, or solution of the conjecture.

In the [marked simple planar brace](TWO-ONE-ONE-ONE-ONE-PLANAR-INCIDENCES.md) with four disjoint short stars and no physical 4- or 8-cycle, there are exactly four long faces, each lifting to length ten. [The previous argument](TWO-ONE-ONE-ONE-ONE-THREE-INTERLEAVERS-EXCLUDED.md) forces all four roots to interleave. The face excess is sixteen, giving at most four long faces. Here we exclude having at most three.

Two long faces cannot accommodate all four roots, since an interleaver needs two long sectors and the two faces could contain at most two common vertices. Thus suppose there are three long faces F, G, H. If a root lies on all three faces, label the three sectors in consecutive order F, G, H at that root. F and H meet only in the root and the other two pairs meet in its two incident seam edges. At most one other interleaver can use each of those two edges, so the three other interleavers cannot all lie on two long faces. Consequently every interleaver has exactly two long sectors and the outside-edge argument from the preceding checkpoint applies. Its only requirements are the incidences, not the exact long-face lengths.

If all pairs meet, there is no triple intersection: at least one pair accounts for two roots on its common edge, neither of which can lie in the third face. By the three-seam observation there are two complementary disks, and each contains at most one outside edge without crossing. This is impossible with four roots.

Otherwise the only possible distribution across face pairs is 2+2+0, with F sharing BC with G and DE with H, and G disjoint from H. (One pair accounts for at most two roots.) The three closed faces glue to a disk. Around its boundary, relabel the ends of the second seam if needed so the order is B, the open G arc, C, then D, the open H arc, and E. The outside edge from C must end on the open H arc and the edge from D must end on the open G arc. These endpoints alternate along the disk boundary, which is impossible. This excludes three long faces.

With four long faces all sixteen units of excess are used by their four length-ten lifts. Each long face therefore has compressed length four, six, eight or ten, with respectively three, two, one or zero total additions of two from root-switches and the mark. The four-long-face topology remains open, as do the branches outside the simple planar disjoint-star setting.

## No interleaver meets all four long faces

Suppose that a root A lies on all four long faces. Consecutive faces share their incident spoke at A, which is their full intersection. Opposite faces share only A by proper intersections. Hence their union is a disk about A: glue the four facial disks in the order of the four sectors, with shared spokes internal and all four outer arcs distinct except for consecutive endpoints. Let the four spokes end at boundary vertices indexed 0, 1, 2, 3 in cyclic order, and let arc j be the open facial arc from j to j+1, with indices taken modulo four.

Each of the remaining three interleavers needs at least two long faces, so it is one of the endpoints of a spoke (opposite faces have no other common vertex). It is on exactly the two long faces using that spoke, since belonging to a third would put it in a pair of opposite faces. Relabel cyclically so the three interleavers are at 0, 1, 2. Their outside edges lie in the complementary disk. The edge from 0 can only land on arc 1 or 2, that from 1 on arc 2 or 3, and that from 2 on arc 3 or 0. A target cannot be another interleaver: a neighbor that is a root would force at least one long sector on the outside edge, by the incidence lemma. The only spoke endpoint not known to be a root is 3. It belongs to the two faces bounding arcs 2 and 3, so it can be considered in the middle edge's permitted arc 2-or-3 interval (for 0 or 2, it belongs to a face already incident to that root and is disallowed). If the edge from 1 ends on arc 2, it crosses the edge from 2, regardless of the latter's target. If the edge from 1 ends at 3 or on arc 3, it crosses the edge from 0, regardless of the latter's target. This is impossible.

Thus every interleaver has two or three long sectors. The remaining four-decagon topology has not been excluded.

## Cubic-vertex patch restrictions if 16-cycles are also absent

Let v be an ordinary (cubic) vertex, let t be the number of its incident long faces, let s count interleaver neighbors, and let k be one if the marked edge is incident to v and zero otherwise. The three incident faces have a simple outer boundary before expansion: each pair shares exactly its common spoke at v and no other vertices. The outer boundary after physical expansion is also simple, since each expanded short-star gadget is disjoint and the boundary uses each of its compressed vertices once.

Its physical length is 12 + 4t - 4(s+k). To see this, the three lifted face lengths sum to 18 + 4t. Each radial spoke contributes one in the compressed patch, so subtract six for the three spokes. The mark adds two to a spoke if marked; subtract another four for that spoke in the lifted patch. At an interleaver neighbor, the two incident face sectors both switch, sharing the two-edge return from their common spoke to the opposite leaf. The two outer spokes at that root use the same physical leaf, so subtract another four there. These subtractions add when the marked spoke also reaches an interleaver. All degree-four roots in the four-decagon case interleave, so there are no other double-use root returns.

Thus, with physical 4-, 8- and 16-cycles forbidden, the only admissible values of s+k are:

| Long faces at v | Admissible s+k | Corresponding boundary lengths |
| ---: | :--- | :--- |
| 0 | 0 | 12 |
| 1 | 1 | 12 |
| 2 | 0 or 2 | 20 or 12 |
| 3 | 0, 1 or 3 | 24, 20 or 12 |

In particular, a cubic vertex exclusive to one decagon has exactly one incidence with an interleaver or the mark, counted with multiplicity. If it is not marked and its two decagon-boundary neighbors are ordinary, its third edge must be the outside edge of an interleaver with just two long sectors: an interleaver with three long sectors has a long face on every spoke and cannot reach such a vertex from off the decagon. This turns a condition on all orders of the brace into a bounded interface constraint along the four specified faces. It does not yet eliminate that interface.

## At most two roots have three long sectors; one extremal case is excluded

Any two roots with three long sectors have at least two of the four long faces in common. Thus the two roots are adjacent, with their edge the full intersection of those faces. Three roots with three long sectors would therefore form a triangle in the bipartite brace. At most two roots have three long sectors.

Suppose exactly two roots have three long sectors and both faces at the marked edge are long. The four decagons gain ten additions of two from the four roots, and another two from the mark. Each has at most three additions of two, so every one has exactly three and comes from a compressed square. The two unmarked squares each contain three roots; their triples share exactly two roots P and Q, the endpoints of their shared edge. Name the remaining root on each square R and S respectively. On each square the third root is adjacent to exactly one of P and Q. The two resulting root–root edges must each belong to a marked square on their other side: both endpoints switch on both faces of the edge, so the other face is long. They cannot belong to the same marked square, which contains only two roots. Nor can both extra root–root edges meet the same root from P,Q, since that root would then be on all four long faces. Relabel so the four root pairs on these edges are PQ, PR and QS.

Choose colors so P is black and Q white. There are ordinary vertices U (black) and V (white) on the two unmarked squares, whose circular orders are P,Q,U,R and Q,P,V,S. The marked edge is disjoint from the roots, since the root pairs PR and QS on its two faces are disjoint. Write its ends as x (black) and y (white). Bipartiteness forces the two marked square orders P,R,x,y and Q,S,y,x. No identifications are possible among U,V,x,y: the only color-consistent candidates U=x and V=y would make two distinct faces share three vertices. The unused boundary edges of the four-face union thus form exactly the disjoint squares Q,U,R,x and P,V,S,y. The squares bound the complementary regions; locally along each one the two boundary edges at every vertex enclose the remaining sectors, and the four closed long faces on the sphere form a connected annulus between the two squares.

Root R has exactly two long sectors. Its outside edge enters the disk bounded by Q,U,R,x, and its endpoint must be a vertex on a long face other than the two long faces of R. An edge to the other disk would have to cross the union of the faces: every long-face vertex accessible to this edge is on the disk boundary. But Q and U lie on R's unmarked face, and x on its marked face. There is no permitted endpoint. Hence when two roots have three sectors, the mark can be on at most one long face.
