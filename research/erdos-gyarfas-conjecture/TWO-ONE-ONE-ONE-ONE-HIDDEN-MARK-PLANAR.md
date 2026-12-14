# The marked tag cannot disappear in a planar brace

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written structural partial. Directly self-audited; no independent review or priority claim.

Consider the six-defect matching-covered conformal block in layout 2+1+1+1+1, with the marked three-path and four short stars disjoint as in [the simple planar branch](TWO-ONE-ONE-ONE-ONE-PLANAR-INCIDENCES.md). Assume no physical 4-, 8- or 16-cycle. Suppose simplification leaves a simple planar brace of order at least six and the marked three-path was one tag of a doubled seam, the other tag being literal. Then this branch is impossible. This concerns only the case in which the marked tag itself is deleted from the planar retract; the visible mark, nonplanar and non-brace cases are not asserted here.

## Seam and face counts

The four roots are degree four before deleting copies, all other vertices degree three. Minimum degree three after simplification means that double pairs use disjoint pairs of roots, with no triple or loss of an ordinary incidence. Let d be the number of double pairs, one or two, and let i count the remaining degree-four roots whose two leaf groups interleave.

Two literal tags must use opposite leaves at both ends, or they make a repeated physical edge or a physical 4-cycle. For the marked tag and its literal parallel, the two original paths contribute four edges in total. The choices of leaf must differ at exactly one end: zero differing ends yields four and two differing ends yields eight. Retain the literal tag. The effective signs agree (the mark contributes the odd-path correction), so deletion preserves the sign test. All remaining lifts now have only literal spokes and genuine length-two leaf switches. Call the marked seam roots A and B, with A the end where both tags use the same leaf. Its retained spoke is singleton at A; at B it belongs to the double group. At A both incident faces at the seam switch, and at B exactly one of them switches. Thus at least one of these two faces is long, and any one with both switches is long.

Euler gives excess 4(i+d-1) above all hexagonal lifts: the degree excess is 4-2d and the total switch count over face corners is 8+2i. All lengths are 2 modulo 4 by the signed planar calculation. Each degree-four interleaver needs two long faces, since two opposite short square sectors give a physical 8-cycle. The argument lifts here without change because the mark is absent among the retained spokes.

## One doubled pair

If i=0 there is no excess for the required long seam face. If i=1 there is at most one long face, not enough for the interleaver. If i=2 there are exactly two long faces (both contain the two interleavers). Both are decagons. But the seam face which switches at both A and B is long and therefore contains both interleavers. Its minimum compressed length four and four switches give at least twelve, so it cannot be either decagon.

## Two doubled pairs

There is just one long face F, a lifted decagon. It is the marked-seam face switching at both A and B. Let C,D be the other doubled pair, both tags literal. At least one face along their seam is F: otherwise the two lifted short squares splice with the two literal tags to make a physical 8-cycle as in [the unmarked seam proof](FOUR-PLANAR-ROOTS-PARALLEL-SEAMS.md). Along their seam at least one switch occurs on F (otherwise its neighboring short face switches at both roots). F has three switches and is a compressed square with these two opposite seams and two joining legs. Exactly one of C,D switches there.

Each seam has a neighboring lifted short face, a compressed square with outside arc of length three (none of its internal vertices is a root, by proper intersection with F). In the original graph we can connect the leaf sites picked by the two joining legs with a length-seven detour at each seam:

- At the marked seam, write the literal tag as a0–b0, the length-three marked tag as a0 to b1. The legs use a1 and b1 since F switches at both ends. Its short-face outside arc runs from a1 to b0 because it switches only at A. Follow that arc, then the literal b0–a0 edge, then the marked length-three path a0 to b1: total seven.
- At the literal seam, its two incident faces switch at opposite roots. Its short-face three-path reaches the opposite leaf at both ends from the sites of the two legs of F. Use that three-path and the two actual length-two leaf switches to connect the leg sites: total seven.

The two square arcs avoid the rest of F and are internally disjoint from each other. Indeed if the two short squares meet, cubicity and proper face intersection force them to share an edge, namely their outside middle edge. Their union is a disk composed of the two squares sharing that edge. Each pair of seam endpoints joined by a leg of F must then use the same end of the middle edge as its outside neighbor: the other pairing of the two seams alternates on the disk boundary and would make the two legs of F cross in the complementary disk. But the two vertices of a leg of F are adjacent, and cannot share a neighbor in a bipartite graph. So these short squares cannot meet.

The seam detours are consequently simple and disjoint, using disjoint short-star gadgets, distinct ordinary arcs and the uniquely marked internal path. Together with the two joining leg edges they form a physical 16-cycle. This excludes both possible deletion counts when the mark is discarded.

## Nonplanar brace when the mark is discarded

The seam classification and the retention argument in the opening section do not require planarity. If the simplified brace is Heawood, use [the local Heawood signing exclusion](TWO-ONE-ONE-ONE-ONE-SMALL-BRACES.md). Otherwise a nonplanar Pfaffian brace has a trisum decomposition by [Robertson–Seymour–Thomas](https://web.math.princeton.edu/~pds/papers/even/paper.pdf). The standard [disjoint-star trisum incidence bound](DISJOINT-STAR-BRACE-RETRACT.md) still applies: total excess 4-2d allows at most 2-d noncubic factors; the d adjacent doubled pairs can spoil at most d further factor interiors. A clean cubic summand has a seam-disjoint square by [Funk–Jackson–Labbate–Sheehan, Lemma 4.6(b)](https://webspace.maths.qmul.ac.uk/b.jackson/detext.pdf). That square avoids every split root and uses only retained literal edges, so is a physical square. Thus a discarded mark is impossible for any brace in this layout. The four-vertex brace was excluded directly in the linked small-brace note.
