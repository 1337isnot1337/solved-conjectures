# Kelly–Ulam: the row-profile deletion operator and a degree-based inverse

**2026-12-17 · Issue #1643 · Restricted research note.** Summing the r-row profiles over the compressed vertex-deleted deck is a polynomial derivative of the parent profile. The exact linear kernel is explicit. For parents whose occupied degrees contain no consecutive integers, including all regular graphs, the full compressed deck nevertheless recovers the parent r-row profile for every 1≤r≤n−1, with no increase in row width. No general reconstruction claim is made.

## 1. Differential form of the aggregate

Fix a labeled induced graph F on the r ordered roots and introduce one variable x_p for each binary adjacency pattern p on the roots. In an n-vertex graph G form P_F(G) by summing the monomial ∏_p x_p^(a_p) over all ordered distinct tuples inducing F, where a_p counts nonroots of pattern p. The polynomial has degree n−r. It records the entire F-part of the [row-profile invariant](ROW-PROFILE-HOM-EQUIVALENCE.md).

Write D=∑_p ∂/∂x_p. Then

    ∑_(v∈V(G)) P_F(G−v) = D P_F(G).

A fixed ordered root tuple survives exactly the deletions of its nonroots; deleting one of the a_p vertices of pattern p removes exactly one factor x_p. This counts the correct multiplicity per monomial, including when many tuples give the same monomial. More generally summing over all d-element deletion sets gives D^d P_F(G)/d!, since every surviving sequence of distinct deletions represents its set exactly d! times.

Over the rationals, the kernel of D on homogeneous degree n−r consists precisely of the homogeneous degree n−r polynomials in all x_p−x_0 for p≠0. Indeed use coordinates y=x_0 and z_p=x_p−x_0: D is differentiation with respect to y, fixing every z_p. This describes the exact **linear** loss of the summed summaries. It does not assert that a nonzero vector in this kernel is the difference of two graph profiles, or that the full multiset of card summaries loses exactly the same data. The full multiset preserves which contributions came from the same card.

## 2. Recover the parent profile under a degree gap

The [cover-certificate counting identity](COMPRESSED-DECK-COVER-CERTIFICATE.md) gets the parent degree multiset from the r-row marginal deck: read edge totals in each card, use edge survival to recover the parent edge total, and subtract individual card totals to get omitted degrees. Let S be the resulting set of occupied degrees. If no two elements of S are consecutive, then for every vertex occurring in any card exactly one of its two possible parent degrees belongs to S. Indeed for a vertex of card degree d its parent degree is d or d+1, at least one is realized and the two cannot both be in S.

Now fix any row tuple in a card G−v. For each root its full card degree is read from the row summary, not from a separate assignment of vertex identities. The degree-gap rule determines the root's adjacency bit to v: it is one exactly when its parent degree is one larger. Collect these bits to recover the omitted column, add it to the tuple profile as a nonroot, and keep the tuple's root graph unchanged. This operation is performed on each tuple profile with its actual multiplicity. The reconstructed r-profile contributions now equal the parent r-profile repeated exactly n−r times, as every ordered r-tuple survives the same number of cards. Divide by n−r. The argument works for r=n−1 as well.

Since the degree set comes from the compressed deck itself, an arbitrary comparison graph with the same summary also satisfies the rule. If the recovered parent profile has an [alignment certificate](COMPRESSED-DECK-ANCHOR-ALIGNMENT.md) or a [cover certificate](COMPRESSED-DECK-COVER-CERTIFICATE.md), this supplies parent reconstruction directly, without first decoding an entire card. The CFI obstructions are consistent: their bounded-width parent profiles can already coincide, despite regularity.

## Audit and attribution

The deletion identity is an orbit-counting version of Kelly's survival principle. See [Dufresne et al.](https://arxiv.org/abs/2604.16567) for the different invariant-theoretic approach built from orbit sums. The exact coordinate change and the meaning of its kernel have been checked for this compression; no claim is made for arbitrary deck invariants. When degrees are consecutive the local decoder need not work and the larger inverse problem stays open. Written self-audit only; no priority claim or ordinary Kelly–Ulam resolution.
