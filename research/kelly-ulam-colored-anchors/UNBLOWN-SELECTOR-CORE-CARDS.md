# Kelly–Ulam: an unblown selector with exact core-card overlaps

**2026-12-17, #1643. Research only.** The ordinary conjecture remains open. This gives smaller cores for the existing overlap construction and computes their common cards when only core vertices are deleted. It does not compute the full smaller-deck overlap after arbitrary deletions.

## Construction

Take t=2h≥12 with h even. Use exactly the graph before the clique blowup in the [middle-layer construction](MIDDLE-LAYER-SELECTOR.md#a-selector-with-only-the-middle-layer), forgetting the colors. It has t independent ports, two oriented states ±e_S for every h-subset S of the ports, and one universal marker. Each state is adjacent to the ports of S. Between supports differing by a single exchange, join states when their signed contractions to the common (h−1)-set agree. Between complementary supports, join states when their wedge is the positive volume form. No other edges between states occur. The complement test is symmetric because h is even. The new bare order is

    b = 2 binom(t,h) + t + 1,

rather than 8 binom(t,h)+6t+8. Attach distinct positive leaf loads to the ports and any q≥0 leaves to the marker. In the second graph swap two port loads, leaving the marker load fixed. For an r-deletion card with 1≤r≤h, let a pure core card mean all r deleted vertices were in the core.

**Claim.** The common pure core-card occurrences, with multiplicity, are exactly those deleting at least two ports. Their number is

    ∑_(2≤j≤r) binom(t,j) binom(b−t,r−j).

No pure core card matches a non-pure card. In particular there are no shared single core deletions, and exactly binom(t,2) shared double core deletions.

## Intrinsic recognition after deletions

In the bare core, a state has degree h²+h+2: one state in each of the h² exchange fibers, one in the complementary fiber, h ports, and the marker. A port has degree binom(2h,h)+1. Indeed twice binom(2h−1,h−1) states see it. Even after h deletions, the port degree exceeds the original state degree. For h≥6, binom(2h,h)≥binom(2h,3)>h²+2h+1. The marker is the only universal vertex if it survives: a port misses the other t−1 ports, and each state misses at least 2 binom(2h,h)−2−h² other states, more than h. Thus even after h deletions neither can become universal. These tests are applied only to the stripped core, where decorations do not change degrees. The surviving bare core has minimum degree at least two, so it is precisely the 2-core of the ordinary card. Its order recovers the number of omitted core vertices; among its vertices, the degree tests recover surviving ports and the marker. The ordinary card gives each surviving port's load for a pure core deletion, by counting its neighbors outside the 2-core. Orphan leaves are isolated.

## The case of at most one missing port

Suppose two pure core cards are isomorphic and at most one port is missing. The load alignment on surviving ports determines the odd transposition used in the construction, restricted to those ports. If one port is missing, there is exactly one extension of that alignment to the full port list, so it is still odd. More explicitly, the load values missing from both cards must be identical, and every surviving load is distinct. If one port is missing, a surviving state's full support is known: include the missing port if its visible support has size h−1, otherwise do not include it. With no missing port the visible support is complete. Thus any card isomorphism induces the full port permutation σ on the support labels.

A nonempty pair of state fibers, over S and σ(S), has size one or two and has a unique relative sign δ_S for the isomorphism, after comparison with the canonical exterior action of σ. For any exchange-adjacent nonempty supports the equivalence of edge and nonedge forces δ_S=δ_T: for any one selected pair of states, reversing exactly one of their signs reverses the contraction test. This also works when both fibers are singletons and no edge is present.

At most floor(h/2) supports can be empty. The Johnson graph on the nonempty supports is still connected. To prove this, start with the connected full exchange graph and remove the empty supports successively. The neighbors of any support form the rook graph on h×h exchanges (same removed element or same added element), equivalently the line graph of K_(h,h). After fewer than h of its vertices have been removed it stays connected: any cut of K_(h,h) crosses at least h edges. For a side of a cut of size s≤h containing a vertices in one part and b' in the other, the crossing number is hs−2ab'≥hs−s²/2≥h for 2≤s≤h, and is h for s=1. The smaller side always has size ≤h. Thus fewer than h edge deletions leave the bipartite graph connected, and its line graph connected. At each step, paths through the next removed support can therefore detour through its remaining neighbors. Induction gives connectivity of the nonempty supports.

All δ_S are consequently the same. At least one complementary pair has both supports represented, since there are binom(t,h)/2 complementary pairs and fewer empty supports. For a chosen pair of surviving states in these fibers, its edge/nonedge complement test is multiplied by sgn(σ)δ_Sδ_T=sgn(σ). Hence σ must be even, a contradiction. This also proves that the intact decorated graphs are nonisomorphic.

## Two or more missing ports and the multiplicity

Fix a subset of j≥2 omitted port loads and a set of r−j deleted nonport core vertices in the first graph. The odd alignment of all loads can be followed by a transposition of two of its omitted target ports, producing an even permutation. This canonical even core automorphism takes the omitted port set to the appropriate target set and maps all surviving port loads correctly. It also determines the target deleted nonport set and preserves the marker. The isolated leaves on each side have the same total number, so they can be paired without knowing their original hosts. For each fixed subset of omitted loads, use one fixed even permutation for all nonport deletion sets. This yields a bijection of occurrences across the two graphs. The preceding obstruction and intrinsic recognition exclude every other pure core occurrence, proving the formula.

## Effect on ordinary vertex decks

For consecutive port loads m,…,m+t−1 with m≥1, a single port-leaf deletion matches exactly when its load is not the smallest. The changed histogram identifies which load was decremented and a duplicated load then allows a compensating transposition. A marker-leaf deletion cannot match one from a port, since the marker is intrinsic, and cannot match another marker-leaf deletion because the port loads remain distinct. By the pure-core claim no single core deletion matches. Therefore

    n = b + tm + binom(t,2) + q,     D = b + m + q.

As before one may choose t≡0 mod 4 within four of log₂ n−(3/2)log₂ log₂ n and 0≤q<t by Euclidean division, so m≥1 for large n. This gives the same first two deficit terms at all sufficiently large orders. For fixed t,m,q, the unblown core is asymptotically one fourth the size of the previous clique implementation. No improvement of the first two asymptotic coefficients is claimed.

## Sources and audit

[Ivanov §3](https://arxiv.org/html/2608.11930v1) supplies the prior even-selector duplicate-load mechanism and concerns the separate strong overlap conjecture. The Johnson exchange signs are related to the exterior powers of signed graphs of [Mallory, Raz, Tamon and Zaslavsky](https://arxiv.org/abs/1301.0973). The complement edge rule is from our earlier linked middle-layer checkpoint, not asserted to originate here. A targeted check did not establish earlier occurrence of this exact unblown pure-core overlap formula; priority is unclaimed. The exact ordinary full-deck problem remains the target; the latest status check did not establish a generally accepted resolution.

Direct written audit: the marker test is applied after stripping leaves; parity tests use nonedges as well as edges when a fiber is partly deleted; the cut argument needs fewer than h prior deletions from each rook neighborhood, as supplied by the floor(h/2) bound; the counted object is a deletion occurrence, not an isomorphism type. No independent review, formal verification, or catalogue claim.
