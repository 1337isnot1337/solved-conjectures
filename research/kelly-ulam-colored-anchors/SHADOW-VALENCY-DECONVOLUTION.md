# Kelly–Ulam: reconstructing through repeated anchor shadows

**Status (2026-12-14):** Partial result for the ordinary vertex-deleted deck. Written proof and self-audit; no independent review or priority claim. The unrestricted Kelly–Ulam conjecture is not resolved.

## Named-color theorem

Let X be a finite simple graph on m >= 3 vertices with a fixed palette of named colors. Its colored deck is the multiset of all single-vertex deletions, keeping the names of surviving colors. Write c(u) for the color of u and b(u)_j for its number of neighbors of color j in X. Define the type tau(u) = (c(u), b(u)).

The colored deck determines, separately for each card occurrence X-v, the missing type tau(v) and the number of neighbors of v in every original type. In particular, if the types are all distinct, the colored deck determines X up to color-preserving isomorphism. Neither the size of the palette nor the number of distinct ordinary degrees is restricted.

### Recovering original types

Sum the counts of color j in the m cards and divide by m-1; this recovers its count in X. Comparing with a particular card identifies its unique missing color i, even if color i is absent from that card. Thus one may use the union of names across all cards as the palette.

For an unordered pair of colors {i,j}, allowing i=j, let E_ij count edges of that color pair. Each edge survives in exactly m-2 cards. Summing E_ij over cards and dividing by m-2 gives E_ij(X). For the card X-v of missing color i, the loss of E_ij is exactly b(v)_j, including j=i where each edge is counted once. Taking the recovered missing types over all card occurrences gives their full multiset. Identical cards need no tie-breaking because everything so far is computed from the card and deck.

### Recovering the deleted row by original types

Use a variable z_j for each named color. For a vector a let z^a denote the monomial with these exponents. From the original types form P_j = sum of z^b(u) over all u of color j. In X-v count instead P_j^(v) using each surviving neighbor-count vector computed in that card. Set N_j^(v) to the sum of z^b(u) over the neighbors u of v of color j, using their original vectors. Deleting v shifts a surviving neighbor's vector by minus the unit vector of the missing color i; no other survivor shifts. Hence

    P_j^(v) = P_j - 1[j=i] z^b(v) + (z_i^(-1) - 1) N_j^(v).

The known terms determine N_j^(v) uniquely in the Laurent polynomial ring over the integers, since z_i^(-1)-1 is nonzero and the ring is an integral domain. Existence and the nonnegative coefficients follow from the actual graph; the identity in particular does not presume access to individual survivor identities. The coefficient on a vector a is the number of neighbors of v of type (j,a). When each type occurs once, use those types as vertex labels and read off every adjacency. Any graph with the same deck has the same original types, all distinct, and the same rows. This is reconstruction against arbitrary same-colored-deck competitors, not merely a uniqueness check within a separately promised subclass.

## Corollary for the ordinary deck

Suppose G has a unique induced copy A of an asymmetric graph, with at least three vertices outside A. For each outside vertex use its shadow N_G(v) intersect V(A) as its original color. If vertices of the same shadow have distinct vectors of neighbor counts to all shadow classes outside A, G is reconstructible from its ordinary deck.

Indeed, the occurrence count of A comes from the deck: sum the induced-copy counts over the cards and divide by n-|A|. Thus A remains unique in every same-deck competitor. In a card containing A, its copy can be identified with a fixed model of A by the unique isomorphism, since A is asymmetric. Exactly the deletions outside A retain it; the remaining outside vertices in those cards have their unchanged, named shadows. Removing the anchor from each of those cards therefore gives the full named-color deck of X=G-V(A), with multiplicities. Apply the theorem, then restore A and add its edges to outside vertices according to their shadows.

In particular, distinct original *total degrees* within each shadow suffice: for a fixed shadow, the parent total degree is the size of that shadow plus the sum of the outside-profile coordinates. This eliminates the three-degree bound and the switching/rank conditions from the earlier route in [DEGREE-TAGGED-ANCHOR-SHADOWS.md](DEGREE-TAGGED-ANCHOR-SHADOWS.md). The only bound on the size of the residue in this proof is m >= 3. For m=2 a unique asymmetric anchor already gives reconstruction by Farhadian's result cited below.

For a concrete strict comparison at a fixed anchor, let A be the complement of the tree with one branch vertex and paths of lengths 1, 2, 3 from it. A is asymmetric, since the tree is asymmetric, and its minimum degree is 3. Fix three distinct vertices a,b,c of A. Add outside vertices r,s,p,q, with shadows {a},{a},{b},{c} respectively, and with outside edges rp and sq only. Every outside vertex has total degree 2, so any induced copy of A cannot contain one; the prescribed A occurs exactly once. The red pair r,s has identical shadows and total degrees, but r has one neighbor of shadow {b} and s has one of shadow {c}. Both the distinct-shadow and the scalar-degree tests fail for this A, yet the vector test succeeds. This comparison is of criteria at a specified anchor, not a claim that no other known criterion reconstructs this example.

## Audit, scope and prior art

- Counts are over card occurrences, never over distinct isomorphism classes. Each edge's two different endpoints explain the m-2 divisor. Same-color edges obey the very same identity without a factor of two.
- The omitted vertex term appears only in its own color and is removed before the Laurent shift. Even if a residual vector can arise from a neighbor or a nonneighbor, the complete polynomial identity still determines the neighbor histogram. It does not assign recovered types to individual surviving vertices in a card.
- With repeated full types, the theorem still gives card-specific row counts, but several different adjacencies can realize those counts. For example, the one-color cycle C6 and two disjoint triangles have the same recovered types and row counts; their decks differ. There is no claimed extension to unrestricted color refinement or counterexample to Kelly–Ulam.
- Farhadian, [A Simple Explanation for the Reconstruction of Graphs](https://arxiv.org/pdf/1704.01454), Lemma 5 and Theorems 1 and 3, supplies anchor recognition, the two-outside-vertex case, and the distinct-shadow criterion. The corollary starts from her alignment argument and uses the full colored edge counts and missing-row multidegree identity above to allow repeated shadows.
- The scalar missing-neighbor degree histogram is classical (for example, [Reconstruction and edge reconstruction of triangle-free graphs](https://www.sciencedirect.com/science/article/pii/S0012365X23004399)). The present identity refines that calculation to named colors and original vector types where colors persist under deletion. [Arvind, Köbler and Verbitsky](https://arxiv.org/abs/2406.09351) study information preserved by color-refinement equivalence of uncolored cards; the named-color theorem instead uses exact colored cards and only one round of profile labels.
- [Tsoukalas et al.](https://arxiv.org/html/2605.22763v2), Appendix B.4, use distinct types for a separate structured bipartite incidence-deletion deck. [Qi (2026)](https://doi.org/10.1016/j.disc.2026.115058) treats connected-triple data and states ordinary reconstruction as open. [Zinchenko (2026)](https://arxiv.org/abs/2611.13728) reports a case with two types of cards, not a general theorem.
- These comparisons do not establish first publication of the multivariate identity or the corollary. The next question is whether the row histograms can be combined with overlapping anchored cards to assign original types to survivors without assuming the type partition is discrete.
