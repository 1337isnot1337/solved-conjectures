# Kelly–Ulam: reduce one identifiable twin class to an orbit subdeck

**2026-12-14 | Status:** Restricted reconstruction result and a direct subdeck reduction. Self-audited only; no independent review or priority claim. The unrestricted conjecture remains open.

## Hypotheses and result

Start with a full named-color vertex-deleted deck of a finite simple graph G. Split its named palette into two parts, with nonempty induced sides R and H. In H choose a set B of size m>=2 that is a full color-and-H-degree class and consists of pairwise twins in H. Fix b0 in B. Require that the color-preserving automorphisms of H-b0 preserve B-b0 as a set. This is a condition on H alone, not on the attachment to R. The rest T=H-B need not have any twins.

Set P=G[R union T], with its named colors, and mark the vertices of T which are adjacent to B in H. All vertices of B have the same neighbors in T, so this mark is well-defined. Let K be the image on R of the group of marked color-preserving automorphisms of P. It acts on subsets of V(R). From the original colored deck one can compute the **full one-element-deleted multiset deck modulo K** of the multiset of R-neighborhoods of vertices of B.

In particular, the original graph is reconstructible if m is greater than a separating degree of K in the corresponding count-coordinate representation; m>|K| always suffices, and when K is elementary abelian of rank r, m>r+1 suffices. If the R-neighborhoods in B are all distinct and m>=3, the alternative condition **|K|<2^(m-1)** suffices. Here K is the group *after* stabilizing the already visible attachment between T and R, not the automorphism group of R in isolation.

## Extraction of the orbit subdeck

Parent counts of named colors follow from the full deck by summing and dividing by n-1. A card deleting outside H contains all of H, giving a fixed model of H. For every card indicating deletion in H, compare the number of H-edges with that in H. Its decrement is exactly the deleted vertex's H-degree. Along with the card's recovered missing color this selects exactly the m cards deleting from B, with multiplicities. Both the whole color-and-degree class assumption and the restriction to H-edges matter here.

In each selected card, align the surviving H-side to the fixed model H-b0. This is possible because all vertices of B are interchangeable by color-preserving automorphisms of H: their transpositions preserve adjacency. All ways of aligning the survivor graph differ by a color-preserving automorphism of H-b0. The preservation hypothesis makes the division into B survivors and T canonical in the card. The mark on T is just adjacency to a surviving member of B; m>=2 ensures there is one. Now discard the surviving B and keep the **whole marked P**. It is the same in all selected cards up to marked color isomorphism. Fix a model of P and align the copy in each card; choices of its alignment differ by automorphisms of marked P and induce precisely K on R. Consequently the multiset of R-neighborhoods of the B survivors is determined modulo K, and it is the original multiset minus the deleted vertex's neighborhood. Every one-element deletion occurs once as a vertex deletion, even for repeated neighborhoods.

Finally, B induces either a clique or an independent set: the transpositions of twins generate all permutations of B. That internal rule is known from H. All edges from B to T are given by the mark on T. Thus a K-orbit of a complete multiset of R-neighborhoods fixes the parent graph up to color-preserving isomorphism. A permutation in K extends by definition to an automorphism of marked P, and vertices of B with corresponding neighborhoods can be matched freely. No part of this argument requires a choice of simultaneous canonical alignment across cards.

## From the orbit subdeck to moments

Index the count vector a by all subsets of the fixed R. Write (x)_j for its falling factorial, with (x)_0=1. For nonnegative exponents alpha_S of sum d<m, use the invariant falling-factorial polynomial

    F_alpha(a) = sum over gamma in K of product over S of (a_{gamma(S)})_(alpha_S).

It counts, with the group summation, ordered assignments of d distinct members of B to designated neighborhood slots. Each assignment survives m-d deletions from B. Hence F_alpha(a) is the sum of its values on the orbit subdeck divided by m-d. These invariant values on a card do not depend on its representative. The falling-factorial basis therefore gives every K-averaged monomial of degree at most m-1. Orbit sums span the invariant polynomials of those degrees by averaging; a separating family in that range determines the orbit. Proofs of the degree |K| and elementary-abelian rank r+1 bounds are in the preceding two notes. This budget has no factor q and does not spend positions on interpolation stars.

## Improvement when the neighborhoods are distinct

If all coordinates of a are in {0,1}, then every competing vector with the same orbit subdeck is also binary: for m>=3 a repeated label would survive intact in some m-1-member subdeck entry, whereas no entry of a binary vector has a repeat. Consider the two uniform orbit measures of any two different candidate orbits of binary vectors. The support of their nonzero signed difference has at most 2|K| points. In any nonempty set of M distinct binary vectors one can isolate a point by at most floor(log2 M) literal tests: while more than one point remains, choose a coordinate that varies and restrict to its smaller nonempty fiber. Each step at least halves the current cardinality, and the product of the corresponding x_j or 1-x_j is the indicator of the final intersection. Its integral against the signed difference is nonzero. If |K|<2^(m-1), then 2|K|<2^m and this distinguishing polynomial has degree at most m-1. Its K average distinguishes as well because both measures are invariant. This contradicts equality of the recovered moments. This is a binary-support bound, not a logarithmic bound for arbitrary repeated neighborhoods.

## Example and transfer

For any r>=3 take R to be r independent pairs of vertices with a separate color for each pair. Let H be a disjoint cycle C5 and an edge K2, all of one new color. The endpoints B of the edge form the full degree-one class of H and are twins. After deleting either, the remaining member of B is the only isolated vertex. In each R pair join one member to a fixed cycle vertex and the other member to no cycle vertex. The cross edges to B are arbitrary. Every marked automorphism of P fixes R pointwise: colors fix the pairs and the edges into the cycle distinguish their members. Thus K is trivial, and the two B-deletion cards reconstruct the interface after aligning P. R alone has 2^r color-preserving automorphisms, and the degree-two class of H does not consist of twins. The earlier twin-block criterion does not cover this split.

For an ordinary graph with a unique asymmetric induced anchor and at least three outside vertices, apply the criterion to its named-shadow residue. The ordinary deck gives the full colored residue deck by aligning the anchor in every card that retains it. Restoring the anchor by the recovered shadows then reconstructs the original graph.

## Attribution and audit

- [Alon, Caro, Krasikov and Roditty, Combinatorial reconstruction problems](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf) study decks modulo a group action. [Radcliffe and Scott, Reconstructing under group actions](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) treats multisets under group actions as well. The orbit-deck problem and its counting identities are not introduced here. The specific step here is extracting that deck by stabilizing a fully retained marked graph, even with no twin hypotheses on its T side. The binary separation proof is included for clarity, not as a priority claim.
- [Farhadian's anchor method](https://arxiv.org/pdf/1704.01454) supplies the ordinary-to-colored reduction. Relative alignment is the obstruction, so the automorphism-preservation test in H-b0 cannot be replaced simply by the twin hypothesis in H.
- The absolute R models are arbitrary and only used to express the K-orbits. A marked isomorphism of P preserves the side partition because it preserves the named colors. The extracted neighborhood multiset is in its correct reduced group action, not potentially the larger action of Aut_col(R).
- A failure of either numeric bound, or of the preservation test, does not prove nonreconstructibility or give an equal-deck pair. Exact priority of the graph criterion is unverified.
