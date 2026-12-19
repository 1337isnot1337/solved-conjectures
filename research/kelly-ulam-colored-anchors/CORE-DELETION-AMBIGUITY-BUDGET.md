# Kelly–Ulam: a budget for shared core-deletion cards

**2026-12-17, #1643. Research only.** The ordinary conjecture remains open. This removes the assumption of *zero* common core-deletion cards from the two-term selector bound when a fixed positive fraction of core deletions have an unambiguous missing neighborhood. The setting is a fixed bare core with minimum degree at least three and two permutations of distinct pendant-leaf loads on its invariant ports. It does not address arbitrary reconstruction pairs.

## Which core deletions can match?

Write B for the bare core, b for its order, and a(v) for a leaf load (zero off the ports). The parent graphs G and H use the same B and the same multiset of port loads but are nonisomorphic. Call v in B bad if there exist distinct w,z in B−v with vw an edge, vz a nonedge, and deg_B(w)=deg_B(z)+1. Set g equal to the number of vertices that are not bad. Then at most b−g common-card occurrences are core deletions. In particular, if the degree support of B has no consecutive integers, the previous no-common-core-card assumption is automatic. The condition is local and can apply even when the core's degree support has consecutive values.

**Proof.** The 2-core of a leaf card is exactly B; that of a core card is exactly B−v. Indeed B−v has minimum degree at least two, and the only other vertices are attached leaves and isolates. The sizes b and b−1 distinguish the two kinds of cards.

Consider an ordinary core card X, and strip it to its 2-core C. Let M_j be the number of C vertices of degree j. The omitted bare degree h is |E(B)|−|E(C)|. Consequently the degree census P_j of the surviving vertices *in the original bare core* is the degree census of B with one entry h removed. If q_j is the number of neighbors of v that have degree j in C, then
     
    P_j = M_j − q_j + q_(j−1),   q_(−1)=0.

This uniquely determines every q_j in increasing order. If v is not bad, each degree class in C is entirely adjacent or entirely nonadjacent to v: a mixed class is precisely the pair w,z in the definition. Thus every q_j is either 0 or M_j. The set of neighbors to restore is uniquely specified by C and the degree census of B. This uses the class in C, not a choice of a labeling or isomorphism from C to a stored card.

The isolated vertices outside C are exactly the pendant leaves of v, so their count gives the omitted load, including zero. Add one vertex adjacent to the recovered subset of C and attach those isolates as its leaves. All other leaves stay where they were. Any isomorphism to another core card with the same bare core has the same P and M, hence the same extreme q values, and extends to an isomorphism of the two parents. Since the parents were nonisomorphic, no core card from a good vertex matches, on either side. No assertion is made that bad vertices actually match. In particular this is a comparison within the common-bare-core construction, not a general algorithm that infers the bare core or its degree census from a single ordinary card.

## Effect on the two-term bound

Use the [active-chain setting](SPLIT-SELECTOR-OVERLAP-BARRIER.md), but allow common core cards. Let t be the number of ports, ℓ the largest active-chain order, U₀ the sum of the first loads of all active chains, n the parent order, and D its number of unmatched cards counted with multiplicity. Recoverability of B from all leaf cards is automatic by the 2-core observation; its invariant port set is recovered under every isomorphism of B, even if a load becomes zero. Thus the earlier histogram/alternating-chain argument remains unchanged and gives exactly U₀ unmatched leaf cards. By the core-card bound,
    
    D ≥ g+U₀ ≥ n/ℓ+g−b/ℓ−t/2.

The last inequality sums jx+binom(j,2) per chain of order j and first load x. Distinct nonnegative loads give binom(t,2)≤n−b, so t/2=O(√n), regardless of how many ports are inactive.

Assume g≥δb for a fixed δ>0 and that for ℓ≥10 the largest active chain satisfies one of the [sharp core-floor hypotheses](SELECTOR-KERNEL-CHECKPOINT.md), e.g. the split action or the central-times-simple-product setting. Then b≥½ binom(ℓ,⌊ℓ/2⌋). For ℓ≥max(10,2/δ), the preceding inequality gives D≥n/ℓ+(δ/2)b−O(√n). For smaller ℓ, if b≥n/2 use D≥g, and otherwise use U₀≥(n−b)/ℓ−t/2. This gives a linear bound in the small-ℓ case, with constant depending on δ. In the large-ℓ case, put L=log₂ n. The core floor implies ℓ≤2L for large n, and therefore D≥n/ℓ+c_δ·2^ℓ/√L−O(√n). The convex tangent 1/ℓ≥1/L+(L−ℓ)/L² and the substitution x=L−ℓ−(3/2)log₂ L give the same lower bound as before:

    D ≥ n/L + (3/2)n log₂ L/L² − O_δ(n/L²).

Here x+c_δ·2^(−x) has a finite minimum, and √n=o(n/L²). The first two terms thus survive even if a bounded-away-from-one fraction of core-card occurrences matches. This only says the previous barrier persists under the stated conditions; it is not a new construction. The remaining regime includes cores where all but o(b) deleted vertices have mixed degree classes, and cores destabilized by deletion because their minimum degree is below three.

## Attribution and checks

[Ivanov, arXiv:2608.11930v1, §3](https://arxiv.org/html/2608.11930v1) supplies the prior parity/leaf-load overlap mechanism for the separate Bowler–Brown–Fenner question. [West and Zhu, §1](https://dwest.web.illinois.edu/pubs/sregrec.pdf) recall Kelly's regular-card recovery by degree deficiency, a special case of the neighborhood recovery here. [Groenland et al.](https://doi.org/10.1016/j.jctb.2022.07.004) study recovering the degree census from a partial deck; here the census of the common bare core is supplied by the construction. [Zinchenko](https://arxiv.org/abs/2611.13728) treats the separate two-card-type case. Current checks for a general resolution did not establish one; earlier full-proof claims are not resolved by this note. No priority claim, independent review, formalization, or catalogue claim.

Self-audit: core and leaf deletion classes are disjoint before counting multiplicities; the bare degree is computed from the stripped card, not the decorated card. A good vertex forces the same extreme neighbor counts in any matching card, even one initially presumed bad. Zero loads cause no isolated leaf and need no separate case. The quantitative bound uses a fixed positive δ, with constants allowed to depend on it, and does not establish this hypothesis for all cores.
