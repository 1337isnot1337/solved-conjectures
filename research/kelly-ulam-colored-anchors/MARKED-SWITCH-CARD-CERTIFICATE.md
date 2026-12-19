# Kelly–Ulam: marked switching-cell cards reconstruct the missing row

**2026-12-15.** Restricted deck certificate for standard Godsil–McKay switches. Improves the [paired-path two-card test](PATH-SWITCH-TWO-CARD-CERTIFICATE.md) under its degree hypothesis: one *fully read* marked card is sufficient, even though the earlier test used only path-length vectors. Proof audited directly; no general Kelly–Ulam result, independent review, formal verification or priority claim.

## Single-cell completion lemma

Let B be a regular induced block of size k≥3. Suppose each exterior vertex has a number of neighbors in B belonging to a specified set S of integers, and consecutive integers never both belong to S. If a labeled copy of G−v for v∈B is given with B−v marked, there is at most one completion consistent with these conditions (up to the label of v itself).

For x outside the marked set, count r_x=|N(x)∩(B−v)| in the card. Its parent count is either r_x or r_x+1. At most one is allowed, and which occurs specifies xv. For y in B−v recover the parent's regular degree d of B from

    e(B−v) = (k−2)d/2.

Indeed e(B)=kd/2 and deleting v removes d edges. Consequently yv=1 exactly when the degree of y inside the marked B−v is d−1. If any test is incompatible the card and marks do not come from this class. Otherwise these are all missing incidences. A standard single Godsil–McKay cell of even size k≥4 has S={0,k/2,k}, which indeed has no consecutive elements. The argument does not require even row counts: it applies, for example, when k=6 and the middle count is three.

In particular, if G and H are two nonisomorphic such candidates, no card isomorphism between a B-deletion card of G and a B-deletion card of H can identify the marked cell remainders, because it would extend uniquely.

## Intrinsic marking without knowing the missing row

Two off-the-shelf settings make the marking visible in the uncolored deck. Both are comparisons inside the stated parent class, not claims about arbitrary other completions.

**Degree tag.** Suppose the cell size k and a common threshold t are fixed across the hypotheses, every B vertex in both parents has degree at least t+2, and all exterior vertices have degree at most t. In every card, the vertices of degree at least t+1 are exactly the surviving B vertices. Their number tells whether a B vertex was deleted, so no B-deletion card can match an exterior-deletion card. The completion lemma implies that every B-deletion card of two nonisomorphic candidates is disjoint across their decks. The full multiset intersection is therefore at most n−k. This applies to the paired-path family with t=3; the other part of its previous checkpoint, the exact common-card count in the long-path example, is unchanged.

**Clique tag.** Suppose a single standard cell B is a clique of even size k≥6, no exterior vertex sees all of B, and the exterior clique number is at most k/2−2. In both parents any clique meeting the exterior has size at most (k/2−2)+k/2=k−2: select an exterior clique member, which sees at most k/2 points of B. The same bound holds in every card. A B-deletion card has a unique (k−1)-clique, namely B−v, and no k-clique; an exterior-deletion card retains B as a k-clique. Thus a B-deletion card is recognizable and fully marks its B remainder without referring to vertex degrees. The same overlap bound n−k follows. By complementing both graphs, this also gives the independent-set version with the complementary hypotheses.

## Equitable multicell extension

In standard Godsil–McKay switching, the switching part is an equitable family of cells C_1,…,C_m, with the remaining set D having 0, half, or full adjacency into each switched cell. Suppose v belongs to a switched C_i of even size k_i≥4, and a card isomorphism identifies the marked cell remainders and the complete other cells. Its missing incidences are again unique:

1. For x in D, use the separated counts {0,k_i/2,k_i}.
2. For y in C_i−v use regularity and e(C_i−v) to recover the within-cell row.
3. For each other intact C_j, count the common number d_{ij} of neighbors in C_j of any surviving x in C_i−v. This is unaltered by deleting v because C_j is intact. The parent's equitable count d_{ji} for neighbors in C_i of any vertex of C_j is forced by k_i d_{ij}=k_j d_{ji}. Comparing with the card count of y into C_i−v determines yv for every y∈C_j.

Consequently if an intrinsic card rule identifies all cells, including which one has lost a vertex, and blocks matching between those cards and the rest, any collection of such recognized switching cells of total size s gives full-deck overlap at most n−s for different switch completions. A simple sufficient marking rule uses disjoint parent-degree bands for every cell and the exterior, separated by at least two between bands in both parents: upon subtracting at most one from each degree, the expanded bands remain disjoint, and the loss of one position is identified by comparing the resulting class sizes with the known original ones. The lemma only needs a correct intrinsic rule; degree bands are not necessary.

## Scope and checks

The classical switching setup is [Godsil and McKay (1982), §2](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf). For general isomorphism issues of switching, see [Abiad, Brouwer and Haemers](https://arxiv.org/abs/1406.4170). This is a conditional deck-collision exclusion derived from the classical row counts, not a priority claim. The gap in the unrestricted setting is recognition: an ordinary card isomorphism may send a switching cell remainder to another set on the same card, even if the underlying card is shared. The proof uses adjacency only once per missing incidence, treats odd half-counts, derives the lost internal degrees rather than assuming them, and compares *all* eligible card matches before counting the overlap bound. Next: analyze ties in the degree bands and whether indistinguishable alternate block markings must give a second switching description of the same pair.
