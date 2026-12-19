# Kelly–Ulam: a regular card and a separated vertex force reconstruction

**2026-12-15.** A positive recognition and overlap result that applies to the earlier [paired-lift switch obstructions](TREE-INVISIBLE-TWISTED-SWITCHES.md). It makes clear why their full decks cannot collide, even before counting a separating wheel. Direct written proof and audit; no general resolution, independent review, formal verification or priority claim.

## Theorem and overlap bounds

Let G be a simple graph of order n≥3 with a vertex v whose deletion gives a d-regular card C. Write m=n−1 and D=deg_G(v). If D∉{d,d+1}, then G is reconstructible among **all** graphs, not just switch completions.

More quantitatively, consider two nonisomorphic extensions G,H of the same d-regular graph C by one vertex of common degree D. The following bounds hold for the size of the multiset intersection of their ordinary decks:

| Root degree | Maximum common cards |
| --- | ---: |
| D≥d+3 or D≤d−2 | 1 |
| D=d+2 | 1+D |
| D=d−1 | 1+(m−D) |

In the first row there is exactly one common card, namely C. The universal or isolated root cases yield no pair of nonisomorphic extensions of the same card and root degree. The two overlap bounds for the adjacent bands are upper bounds only, not claims of sharpness.

## Second-card completion

The ordinary deck determines the parent edge count and each deleted degree by the edge deficit (sum card edge counts and divide by n−2). If another graph has the same deck, it shares the d-regular card C; its omitted vertex for that card has the same degree D. Thus it too is an extension of C by an exceptional vertex. Every vertex other than that exceptional one has parent degree d or d+1, according to its adjacency to the exception.

Suppose a card K=G−x with x≠v is given and v can be recognized in K. Delete v from K as well. The remaining graph is C−x; to reconstruct x in the d-regular part, join it precisely to the vertices of degree d−1 in C−x. Restore the already visible v with its observed K adjacencies. Finally add xv if and only if the degree of v observed in K is D−1. This uniquely reconstructs G from K and the two integers d,D, without identifying K−v with any prescribed labeling of a subgraph of C.

In any such card all nonexceptional remaining vertices have observed degree in {d−1,d,d+1}. The exceptional degree is either D or D−1. If D≥d+3 or D≤d−2, it is always outside that range. Thus every card other than the exceptional deletion identifies v, and no such card can equal the regular card C. A matching nonexceptional card in H would give the identical completion. This proves the first overlap bound and reconstruction in the separated case.

If D=d+2, use a deletion of a nonneighbor of v. In its card the exceptional observed degree is D=d+2, outside the nonexceptional degree range. The same card cannot match an exceptional deletion (that is the regular d-card), nor a neighbor deletion of the other parent (its maximum possible degree is d+1). It therefore certifies reconstruction by the same completion rule. Such a nonneighbor exists unless v is universal, whose extension is already uniquely determined by C. Only the exceptional card and the D neighbor deletions can contribute to overlap for a nonisomorphic pair. If D=d−1, use a deleted neighbor; then the exceptional observed degree is D−1=d−2, below the nonexceptional range, and no nonneighbor or exceptional deletion can match. Such a neighbor exists unless v is isolated, again an already unique extension of C. This leaves only the exceptional card and the m−D nonneighbor deletions in the overlap.

The argument deliberately does not handle D=d or D=d+1. In those cases the exceptional vertex can have the same parent and card degrees as many other vertices, though any two vertices *in one graph* whose deletion gives a d-regular card are twins: both belong to the same parent degree class, and connect to precisely the other vertices of observed parent degree d+1. That observation alone does not identify those twins in a matched different card.

## Application to the switch obstruction families

In the paired two-lift construction on a d-regular base X with t vertices, the card has 4t vertices and degree d+1; the added root has degree 2t. Thus for ordinary examples in this campaign (in particular t≥d+1 and d≥3) one has 2t≥(d+1)+3. For the cycle-base construction d=2 and t≥4 also gives the separation. Consequently every parent in those examples is reconstructible in the ordinary, unrestricted same-deck comparison. For every nonisomorphic switched pair, the deck multiset intersection is exactly one card even when all induced counts through a large order match. The earlier wheel calculations remain necessary for the *first induced-count discrepancy*, which this second-card argument does not quantify.

The observation applies without any voltage convention, small-defect argument, sign labeling, equitable partition or known identification of the switch set in a comparison graph. It separates the two questions: a family can force reconstruction methods based only on small induced counts to wait a long time, yet admit exact reconstruction from a second large card with an easily recognized vertex.

## Scope and sources

The residual-degree step is the standard elementary reconstruction of a regular graph from a card. See the reconstruction background in [Wang, Wen and Guo (2025)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33), and [Myrvold](https://doi.org/10.1016/0012-365X(92)90053-I) for degree-sequence reconstruction (only the elementary full-deck edge-count identity is used here). This is a focused check and does not claim the separated regular-extension criterion as a priority result. The proof verifies card multiplicities by excluding every common card in the identifiable class, including possible matching to a different deleted vertex. Next: study the two genuinely ambiguous root degrees D=d and D=d+1, where the regular-card roots are twins inside the parent but their position in a second card may not be marked.
