# Kelly–Ulam: exact clique-count change under a four-vertex switch

**2026-12-15.** Restricted continuation of [the four-switch degree test](FOUR-SWITCH-DEGREE-TEST.md), not a general reconstruction result. Direct written proof and self-audit; no priority, independent review or formal-verification claim.

## Exact formula

Let B be a regular induced four-set in a simple graph G, with every exterior vertex having 0, 2 or 4 neighbors in B. Write G' for the Godsil–McKay switch about B and X for the exterior. Identify B with the four triples of signs of product +1. A half-neighbor has type i and sign s if its neighbors in B are exactly the two vertices with i-th sign s; these are the six two-subsets of B. Full neighbors impose no constraint.

For an exterior clique C define w(C)=0 in any of these situations: C contains a vertex missing all of B; C contains opposing signs of a single type; or fewer than three half-neighbor types occur in C. Otherwise define w(C)=s_1 s_2 s_3 from its three consistent signs. If k_r counts ordinary unlabeled r-cliques, then for every r >= 2,

    k_r(G) - k_r(G') = sum_{C an (r-1)-clique of G[X]} w(C).

In particular, only exterior triangles made of one half-neighbor of each type contribute to the K4 difference. The degree test asks for an unconditioned imbalance; this test conditions on the exterior edges.

**Proof.** Partition the r-cliques by their exact exterior part C, which must be a clique in the unchanged graph on X. With no vertices in B the contributions agree. For a clique meeting B, a zero neighbor or conflicting signs makes the common neighborhood in B empty in both graphs. Otherwise, with q consistent types represented, the common neighborhood is the set of product-positive triples with those q coordinates prescribed; in G' every prescribed sign is negated. For q=0 the set B is unchanged. For q=1 the neighborhood consists of a pair and then its complement; the two pairs induce isomorphic graphs. Indeed, for any complementary pairs U,V of B, summing the equal B-degrees on each pair gives 2 e(U) + e(U,V) = 2 e(V) + e(U,V). For q=2 the two common neighborhoods each consist of one vertex. For q=3 exactly one of the two assignments has positive product; the difference in common-neighborhood size is s_1 s_2 s_3. Thus only cliques using exactly one vertex of B can contribute, and only in the stated q=3 case. Summing proves the formula.

**Deck certificate.** For r<n, the ordinary deck determines k_r: sum k_r over all cards and divide by n-r. Each r-clique appears precisely when a vertex outside it is deleted. Thus any switch with nonzero right-hand side for a proper order is rejected by the deck. In a fixed-card search which has just two remaining row orbits related by this switch, a nonzero sum certifies a unique deck-compatible orbit; this does not assert that the spectral machinery always gives two orbits.

## A fixed-card example, including matching degrees and generalized spectra

Take B to induce K4, with sign coordinates as above. Include exterior vertices a+, a−, b+, b−, z. Give a± their indicated type-1 signs, b± their indicated type-2 signs, and z positive type 3. The exterior edges are exactly a+b+, a−b−, za+, zb+. The only exterior triangle is {z,a+,b+}, of weight +1. The exact clique counts are 2 and 1: there is one internal K4 in both, and every exterior edge joins distinct types, so no such edge has two common neighbors in B. No exterior vertex has three neighbors in B and the exterior contains no K4.

Every B vertex has three internal neighbors, one from each of the balanced types 1 and 2, and either zero or one from z; its multiset of degrees stays {5,5,6,6}, while individual exterior degrees do not change. The two graphs share the card deleting z: on that card, simultaneously swapping a+ with a− and b+ with b− identifies switched and unswitched versions, exchanging the two exterior edges and restoring all incidences into B.

Their adjacency and complement spectra match: conjugate by the orthogonal matrix T with B-block J_4/2 - I_4 and exterior block I. It fixes the all-one vector. The B block of adjacency is unchanged by regularity, the exterior block is untouched, and cross rows of sum 2 are complemented. Hence T conjugates the adjacency matrices and, as T fixes J and I under conjugation, also the complement adjacency matrices. Following the indicated card relabeling yields two nonisomorphic completions of the same labeled card that match generalized spectra and degrees; the uncolored proper K4 count distinguishes them. This example does not claim simple hidden spectrum.

## Audit and sources

The proof tests all possible sizes of the common neighborhood and explicitly treats two vertices in B: equality of the *sizes* of opposite pairs would be insufficient without equality of their induced edge counts. Full neighbors, zero neighbors, repeated same-sign types and contradictory signs are covered by the feasibility cases. The sign product is unambiguous after a reference labeling of B; relabelings preserve the positive-product incidence description. The nine-vertex example has no other exterior triangles. The counting identity was checked directly, with no software or delegation.

Switching and the regular orthogonal conjugation are classical: [Godsil and McKay, Constructing cospectral graphs (1982)](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf), §2. For the fixed-card spectral setting see [Qiu, Wang, Wang and Zhang, A new criterion for almost controllable graphs being determined by their generalized spectra](https://doi.org/10.1016/j.disc.2022.113060); its generalized-spectrum criterion is not assumed here. The proper-subgraph counting step is the usual Kelly double count; for the modern reconstruction setting see [Groenland, Johnston and Scott, Reconstruction from smaller cards](https://doi.org/10.1007/s11856-025-2858-3). This was a focused literature check; no claim that the elementary clique identity or example is new in the switching literature.

**Next question.** Characterize when the exterior clique sums all vanish but triangle-conditioned non-clique motifs still expose the same switch, and separate those cases from genuine card-preserving symmetries.
