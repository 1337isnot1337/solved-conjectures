# Two overlapping ternary merges at full width

**Scope.** Structural partial theorem for the balanced complete-interface separator-slot model. It does not resolve Chvátal’s toughness conjecture. No independent review or priority claim; this two-merge extension stays on research.

Assume q=2t+1, integer t≥7, and a five-part terminal binary partition A,B,C,D,E. In each part select a dedicated spanning tree (each selected physical slot sees exactly the two endpoints). Suppose:
- in each of the five trees, the edges with **both endpoints nonleaves** have a matching of size at least three;
- at most t−2 crossing physical slots project to anything other than the exact triples {A,B,C} and {C,D,E}.

Then there is a connected even realization at full width. The hypotheses are structural and hold at arbitrarily many labels; they are not asserted to follow from arbitrary Hall reserve. If the only projected rank-three crossing types are these two, the second hypothesis follows from D≤6t−2, because B≥5t crossing slots by reserve and each off-type slot has at least one extra unit of rank excess.

## Budget and near-critical cuts

Keep the q−5 selected dedicated slots. Each triple type has at least three available physical slots: e.g. its two exclusive parts A,B together own at least 2t crossing slots in any reference quota assignment, and at most t−2 are off-type. Select three slots of each triple type and split whole eligibility by isolating each part once. Any chosen seat endpoints connect each triple, and the two triples overlap at C, so together with the internal trees the realization will be connected.

There are q+1=2t+2 selected slots, each losing at most one seat on every cut. Nontight cuts can pay this. At a tight cut with at least two noncrossing internal tree edges the same bound pays it, because a dedicated slot loses one exactly when it crosses. Only **near-critical** tight cuts with at most one noncrossing internal edge need protection. It suffices to find them one zero-loss ternary slot in each triple. Each such cut meets every part properly: entirely including or excluding a part would make at least two selected internal slots noncrossing.

## Near-critical dichotomy

For two near-critical families I,J at least (q−5)−2 = 2t−6>t internal edges cross both. Disjoint families with proper union would share all those visible slots, contradicting the tight coverage identity. If I∪J is full but I∩J nonempty, every jointly crossing edge has opposite chosen ends in the two families (otherwise both miss its other end). These more than t slots see both but miss the intersection, another contradiction to the identity. Thus any two near-critical families either intersect with proper union, or are exact complements.

If a complementary pair I,J exists, there is no third distinct near-critical family K: it would intersect both with proper union, and an internal edge crossing all three has incompatible parity requirements. Such an edge exists since at most three of the q−5 internal edges fail to cross at least one of them. At a jointly crossing edge the covered endpoint must agree between any two overlapping proper-union tight families, by submodularity. It cannot agree with both complementary cuts. Hence the near-critical family is exactly the two complementary cuts in this case.

Otherwise all near-critical families pairwise intersect with proper union. If none exist there is nothing to protect. Choose one I_*. In each part pick an internal edge between two nonleaves disjoint from the single edge (if any) not crossing I_*; the matching of size three guarantees such a choice, since the two endpoints of a missed edge can touch at most two of the matching edges. That edge crosses I_*. Its endpoint u inside I_* has at least two incident selected internal edges and none incident to u is the missed edge. For every other near-critical family J, at least one of those edges crosses J and hence has the same covered endpoint as in I_*. So u lies in every J. This supplies a common label in every part. Intersect all the families: repeated tight submodularity gives a tight intersection, since the common labels make it nonempty and every pair of original families has proper union. This intersection meets all five parts. It need not itself be near-critical.

## Protecting all near-critical cuts

For any tight representative I meeting all five parts, divide it into the labels in A∪B and all its remaining labels. Both nonempty pieces have surplus at least t, so at least t physical slots see both by the coverage identity and tightness of I. A slot of the right triple cannot do this; at most t−2 of those slots are off-type. Thus at least two left-triple slots see I both in a left exclusive part and in C, and can be split to lose zero there. Similarly the right triple has at least two options seeing I in a right exclusive part and C.

For a common tight intersection, choose one qualifying slot in each triple and isolate a visible part; it is safe on all supersets. For two complementary representatives, choose distinct qualifying slots for them in each triple, and give these distinct isolate roles from their respective visible-part sets of size at least two. Complete each triple with its remaining isolate role. This protects both representatives in both blocks. All cuts now meet doubled Hall after restriction; the connected even assignment follows by the earlier split-seat argument.

**Attribution.** Uses the [flexible split-seat method](SEPARATOR-SPLIT-SEAT-TREES.md) and the earlier repository tight-cut comparisons in [rank-three connectors](https://github.com/1337isnot1337/solved-conjectures/blob/0241d20af6277e6f5f089649d3f0d0a4b7267503/results/chvatal-toughness/SEPARATOR-RANK-THREE-CONNECTORS.md). The two simultaneous redundant visibility charges and the nonleaf anchors are the additional ingredients. Arbitrary many ternary mergers and parts without these internal anchors remain outside this result.
