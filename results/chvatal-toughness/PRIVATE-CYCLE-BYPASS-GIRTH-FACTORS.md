# Excluding bounded-local families of short cycles in tough spanning factors

15 December 2026. Partial result toward [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). This gives high-girth spanning factors under a **local** cycle-incidence hypothesis, not a Hamilton cycle or an unrestricted girth-five threshold. No independent review, formalization, optimality or priority claim.

**Theorem.** Fix integers K≥4 and D≥0. Let G be finite simple of order at least K+1.

1. If each vertex belongs to at most D simple cycles of length at most K and G is 2(D+1)²-tough, then G has a spanning 2-factor of girth greater than K.
2. If each vertex belongs to at most D simple cycles of lengths 4 through K (with no restriction on triangles) and G is 20(D+1)²-tough, then G again has a spanning 2-factor of girth greater than K.

The number of short cycles globally may be unbounded, and their overlaps are unrestricted except by the given vertex incidence bound. In particular, bounded incidence of four-cycles at this toughness gives a 2-connected spanning factor with degrees in {2,3}, by [Hasanvand, Theorem 1.3 / Corollary 4.9](https://arxiv.org/html/2205.10874v1#S4.SS3). That is not a spanning cycle.

## Private cycles are simultaneous bypasses

Write L=2 for statement 1 and L=20 for statement 2, and let the target family be all simple cycles of the specified lengths. If G is complete then use a Hamilton cycle, which has length at least K+1. If the target family is empty, the first statement follows directly from [Enomoto–Jackson–Katerinis–Saito's 2-factor theorem](https://doi.org/10.1002/jgt.3190090106) at toughness two; the second follows from the [triangle-free spanning 2-factor theorem](TOUGH-TRIANGLE-FREE-TWO-FACTOR.md) at toughness 20. This handles D=0 as well.

Otherwise choose an inclusion-minimal edge set F hitting every target cycle. For each e in F, there is a private cycle C_e of the family with E(C_e) intersect F equal to {e}; if none existed, F minus e would still hit the family. The private cycles for different edges are distinct. Delete e from its own private cycle to get a bypass connecting its endpoints using only edges of G−F. Give each bypass weight q=1/D. Each vertex lies on at most D distinct private cycles, hence total internal load is at most one. Moreover the maximum degree of F is at most D, since the private cycles corresponding to any chosen edges incident with a vertex are distinct cycles containing that vertex. The deleted-edge graph therefore admits a proper coloring with r=D+1 colors by greedy coloring (r≥2 here).

The [color-aware bypass bound](COLOR-AWARE-BYPASS-RESERVES.md) gives
```text
toughness(G−F) ≥ min{ toughness(G)/(D+1)², |V(G)|/(D+1)−D }.
```
The first term is at least L. For the second, since G is noncomplete, leave any pair of nonadjacent vertices after deleting all others to get toughness(G)≤(|V(G)|−2)/2. Therefore |V(G)|≥2L(D+1)²+2, which gives |V(G)|/(D+1)−D≥L. The residual G−F is L-tough and contains no target cycle.

In statement 1 apply the ordinary 2-factor theorem to G−F; all its factor cycles have length greater than K. In statement 2 apply the triangle-free factor theorem to G−F on at least four vertices; no triangles occur in that factor, and all lengths 4 through K are already absent in G−F. In each case the same factor lies in G. When K=4, the factor has girth at least five, so the named Hasanvand criterion applies to the original graph (it is at least 16-tough). No assertion that all tough graphs have bounded local short-cycle incidence is used or obtained.

**Attribution and limits.** The ordinary factor, triangle-free factor, and connected subcubic-factor criteria are credited above. The private-cycle step uses basic inclusion minimality; the resilience theorem is the prior scoped repository proof. Related primary work studies [2-factors in tough graphs with forbidden induced linear forests](https://www.sciencedirect.com/science/article/pii/S0012365X23002649), a different input hypothesis. The obstruction to merging all squares in a single batch does not apply to this deletion-and-regenerate construction, but the latter now requires the local cycle-incidence bound. Priority is not certified.

[Bounded private-cycle replay](check_private_cycle_bypass.js) builds minimal hitting sets for explicitly enumerated short cycles, replays the distinct witness assignment and checks its internal load and maximum deleted degree. It is not independent mathematical review.
