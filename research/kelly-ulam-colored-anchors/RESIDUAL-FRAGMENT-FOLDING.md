# Kelly–Ulam: a full opposite-subdeck collision from residual symmetry

**2026-12-15.** Restricted obstruction to the opposite-component method, not a counterexample to the reconstruction conjecture. Written proof and self-audit only; no independent review, formal verification, or priority claim.

## 1. Exact folding by the stabilizer of the intact components

Use the [opposite-card setup](OPPOSITE-CARD-COMPONENT-ALIGNMENT.md): E is the fixed exterior, Gamma its color-preserving automorphism group, and component indices are distinguishable even after one component is damaged. Two decorated tuples x and y give the same proper intact-component orbits. For each i choose a group element g_i sending x to y on all slots except i, and let K_i be the common stabilizer of the x entries in those intact slots. Let D_i(x_i) be the multiset of E-labelled one-vertex-deleted fragments of slot i as in [the critical-order calculation](CRITICAL-COMPONENT-FRAGMENT-REPAIR.md).

The two **untrimmed** subdecks deleting a vertex of U are equal if and only if for every i the following two multisets give the same total multiplicity in each K_i-orbit of labelled fragments:

    D_i(x_i)   and   g_i^(-1) D_i(y_i).

Indeed the cards deleting within i form their own recognizable stratum. Once a y card has been brought back by g_i, any isomorphism of the remaining coloured graph preserving the intact components restricts on E to an element of K_i. Conversely any such element that sends one fragment to the other extends: extend it on each intact component by the definition of its decoration stabilizer, and on the damaged component by its labelled fragment isomorphism. There are no other edges to match. Counting each fragment with its deletion multiplicity gives precisely the orbit histogram rather than the orbit set. Changing g_i just permutes each K_i-orbit internally, so does not change the test.

At critical order K_i was trivial. Above critical order, two nonidentical E-labelled fragment multisets can have identical K_i-orbit histograms, even when the full component is only an edge. The construction below proves this can occur in every slot at once.

## 2. A symmetric exterior with a coupled sign constraint

Fix m>=2. Start with a rigid colored A and a recognizable vertex a of A for which G[A-a] is also rigid. Outside A the exterior has:

- Three markers w_i^0,w_i^1,w_i^2 for each i, one old color per triple.
- One center q_s for every tuple s=(s_1,...,s_m) of permutations of {0,1,2} with even product of signs. All centers have their own old color.
- One connector c_(s,i,j) for each center, each i from 1 through m, and each j in {0,1,2}. Its old color depends on (i,j) but not s. Join it to the center q_s and to w_i^(s_i(j)).

These are all exterior edges outside A. The exterior automorphism group on the markers is the subgroup of the product of m copies of S_3 in which the product of signs is even. To prove this, a marker permutation tuple tau forces the center q_s to go to q_(tau s), because the connector colors identify every slot j inside every i. This preserves the center set exactly when the product of signs of tau is even. Conversely every such tau gives the indicated center and connector permutation. The action on the markers is faithful: a center has a unique marker-coordinate pattern and then its connectors are specified by their colors.

In U take an edge p_i^0 p_i^1 for every i, its own old color per edge. Join p_i^b to w_i^b. The graphs G_even and G_odd differ only in which endpoints of the U edges are adjacent to a: in the first choose p_i^0 in every slot; in the second reverse this choice in exactly one slot. No other U edges exist. The component recognition requirement holds because all the distinct colored parent types have size two and all damaged components have size one.

Both graphs have the **same a-deletion card**. They are not isomorphic as colored graphs: an intact U edge and its a-adjacency force a unique permutation of its two distinguished attached markers, with the third marker then specified as well. In the unchanged slots this forces the identity, and in the reversed slot it forces a transposition. Such an odd product is not allowed. Every proper projection of the tuple nevertheless agrees, since the missing slot can absorb the sign correction.

## 3. All the U-deletion cards really agree

Fix a slot i in which one endpoint is deleted. In each graph there are two such cards, one in which the surviving endpoint is adjacent to a and one in which it is not. Match cards by that bit. Every intact slot j other than i forces a unique marker permutation tau_j. In slot i, the survivor prescribes just where its single attached marker must go. There are two permutations in S_3 mapping one specified marker to another, one even and one odd. Choose the one making the total product of signs even. This exterior permutation, together with the forced matching of the other U vertices and the survivor, is an isomorphism of the paired cards. It works independently for each choice of i and surviving bit, yielding equality of the full U-deletion subdecks with multiplicity.

Equivalently, after aligning the intact slots the residual K_i is A_3 acting transitively on the three remaining possible marker positions in the i-th triple. The singleton fragments keep their a-bits but their marker position is folded into one orbit. A deck with the exterior vertices individually named would distinguish the two slot orientations; the orbit histogram need not.

## 4. A different type of card separates the full decks

Delete any center q_s from the first graph. A candidate corresponding card in the second must delete a center q_t, by the old color counts. All connectors of a deleted center remain. For every (i,j) the connector of that type that lost its center is unique, and its remaining marker neighbor identifies s_i(j) in the first card and t_i(j) in the second. Thus an isomorphism with marker permutation tau would require tau s=t. Both s and t have even sign product, so tau would have even sign product. But all U edges are intact, and their a-adjacencies force an odd product, as above. This is impossible. So the complete decks differ.

The same restricted obstruction can be realized by ordinary graphs rather than supplied colors. Use for A the complement of a three-armed tree with arm lengths 1,2,k and a at the longest tip, with k large. Assign distinct vertices of A other than a to the finitely many old colors outside A. Join each outside vertex to its color's assigned A vertex, preserving all the edges above. The a-bit remains separate from the color tag. With m fixed, all outside degrees and thus their triangle counts are bounded independently of k. Every surviving A vertex in every card has at least |A|-5 neighbors within A, and nonedges among these neighbors come from a forest. Its number of A-only triangles therefore grows without bound with k. Choose k so a common threshold distinguishes A from the outside in both parents and in every card. On cards retaining A, rigidity identifies the role tags and a, so the same colored proof applies. The exhibited U-card isomorphisms fix A, including all tag vertices. The common a-deletion card is still literally common. An isomorphism from a center-deletion card to a card deleting A is impossible by the threshold class size; other deletions outside A are excluded by the role-tag counts. Thus the ordinary decks also differ. No A-deletion alignment beyond this recognition is used in the full-deck distinction.

## Audit and prior art

- Each connector has precisely one center and one marker neighbor before a center deletion within the outside graph. No other connector of the same (i,j) color loses its center in that card. Color-tag edges to A, when added, do not enter this outside incidence check.
- Equality of the U subdecks does not assume any consistent exterior alignment across those cards. Distinct card alignments are exactly what permits opposite parities of the full completions.
- The example has |Gamma|=6^m/2, well above the minimum threshold 2^(m-1); the residual stabilizer is nontrivial. It does not contradict the two-vertex repair at critical order.
- Coupled parity constructions have classical precedent in [Cai–Fürer–Immerman](https://doi.org/10.1007/BF01305232). [Weinstein](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) gives direct colored reconstruction prior art. The precise reduction here concerns untrimmed opposite cards and their residual-stabilizer folding; no priority over all variants of those ideas is asserted.
- The unrestricted conjecture was not resolved here. [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) and [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) give recent primary research context; the source caveats of the previous checkpoints still apply.

**Next question.** Can the column of exterior-deletion cards always expose this kind of folded orientation under verifiable hypotheses weaker than the explicit center-marker gadget?
