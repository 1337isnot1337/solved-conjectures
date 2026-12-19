# Spreading complement pairs in overfull BEC grids

**Scope:** Structured exact-product BEC packing for overfull piece partitions. Large complement matchings let the exterior-degree bound scale with the original caps a,b, instead of the much smaller pair-pool sizes. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

Keep the setting and incidence construction of the [asymmetric double-slot theorem](bec-asymmetric-double-slot-grids.md), except for the exterior-degree condition. Let the source and target mean surpluses s̄,t̄ satisfy min(s̄,t̄)≫log n. Suppose each source piece has a complement matching of size at least ca, and each target piece has one of size at least cb, for fixed c>0. (Only the within-piece complement is used.) Assume maximum exterior degrees δa and δb respectively, for sufficiently small fixed δ. Then the graphs pack at the exact degree product. The same argument applies to the [balanced grid](bec-oriented-double-slot-grid.md) when its two oriented pair-pool sizes are comparable and much larger than log n.

## Randomly choose which matching edges to use

Fix the grid and its orientation-specific pair-pool sizes from the earlier flow proof. In each piece choose that many complement pairs uniformly from a fixed large complement matching for the piece, independently across pieces. This is possible since the pair-pool sizes are comparable to the respective mean surplus and hence are o(a) or o(b).

Consider a source vertex x. For each other source piece j, weight each pair of its fixed matching by 0, 1 or 2 according to the number of endpoints adjacent to x. If M_j is that matching's size and ℓ_j its sample size, then sampling without replacement satisfies

~~~math
\mathbb E\exp\!\left(\sum_{e\,\mathrm{sampled}} w_e\right)
\le \left(\frac{1}{M_j}\sum_e\exp(w_e)\right)^{\ell_j}
\le \exp\left(C\frac{\ell_j}{M_j}\sum_e w_e\right).
~~~

The first bound is the elementary symmetric mean inequality applied to the positive numbers exp(w_e) (equivalently, the bounded-sampling exponential-moment comparison). The second uses w in [0,2] and e^w−1≤(e²−1)w/2. Since matchings are disjoint within pieces, Σ_e w_e is at most the number of x-neighbors in that piece. Since ℓ_j/M_j=O(s̄/a) and all exterior neighbors of x number at most δa, multiplying these independent estimates bounds the moment of the number of selected exterior pair-**endpoints** incident to x by exp(O(δs̄)). For a small fixed α>0 choose δ sufficiently smaller. The chance that x sees more than αs̄ selected exterior endpoints is then exp(−Ω(s̄)). Union bound over all source vertices, and symmetrically over all target vertices at scale t̄, gives a simultaneous choice of the complement pairs with these bounded exterior incidences. The selection is of matching edges, while the random variable counts endpoints; this is why the moment allows weights up to two.

## Use the same weighted local lemma

In the subsequent grid permutations, selected pair endpoints have weights O(1/s̄) in H and O(1/t̄) in F. Thus the exterior weighted sum through selected pair labels is O(α). The exterior sum through all other labels is O(δ) since the singleton pools have sizes comparable to the degree caps. The within-piece weighted-neighbor bound of three is unchanged. The weighted local-lemma proof of the asymmetric grid therefore works verbatim with O(α+δ) exterior sums. Choosing α and then δ sufficiently small gives a packing. Independence here is applied to the permutation stage after the pair sets are fixed, not jointly to the two stages.

## Equality witness beyond the old raw exterior cap

In the [balanced construction](bec-oriented-double-slot-grid.md) take s odd and B=s²−s−1, b=B−1, m=s²−2s, and n=m(B+s)=B²−1, so d=2s−1. In each piece start with a clique of order B+s and delete an (s+2u)-regular circulant for u a small fixed positive multiple of b, rounded down. Because the piece order is even and s+2u is odd, use the antipodal perfect matching and u+(s−1)/2 symmetric inverse step pairs in that deletion. It contains a full complement matching. Link successive pieces cyclically by u disjoint perfect matchings per adjacent pair, restoring degree b. The full exterior degree is 2u=Θ(b), much larger than d=Θ(√b), so the prior exterior cap relative to d cannot certify this family. The new theorem packs both inputs at exact product, with no target discrepancy assumption.

**Audit and limits.** The large matching hypotheses are substantive: if complement nonedges are concentrated on a small set of high-interface vertices, random pair selection may not spread them. This proof does not cover that case or arbitrary exterior degrees. All subsequent slot capacities are exactly the previous oriented grid capacities. The weighted conflict argument and canonical injection lemma are inherited from the earlier proofs; no unrestricted BEC or priority claim is made.
