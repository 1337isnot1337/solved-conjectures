# Arbitrarily long cycle bouquets cannot protect the terminal host

**Scope.** In the balanced complete-interface slot model with integer reserve t and total brick width at most 2t+1, the old terminal host of a disconnected minimum-component support has no spanning protection consisting of simple cycles of arbitrary lengths sharing a single hub and otherwise vertex-disjoint. This is a partial structural theorem, not a resolution of Chvátal's toughness conjecture. No independent review or priority claim.

Use the protected switching setup and notation of the [two-pole theorem](SEPARATOR-THETA-HOST.md): every exterior brick reaches a terminal K in C, its predecessor set W gives at least t−u marks of host edges, and d_R(K)≥2t. Every mark has both endpoints outside K. Any two releases on different cycles preserve connectivity, since each broken cycle becomes a path containing the hub.

Let a be the common hub, m the number of cycles, J the number of other vertices. Then J+u≤2t−1 and |P|=J+m+u, since the exterior has at least u+1 bricks and the host has J+1. A one-cycle protection is already ruled out by the spanning-cycle case; take m≥2.

**Claim: Every exterior-reached K contains a.** Suppose not. Write k=|K|≥t; all its vertices have protected degree two. The internal vertices outside K occur in rho nonempty intervals on the cycle paths obtained by removing a. These give J−k−rho available middle slots. If no K vertex is adjacent to a, both end vertices of each path are outside K, so rho≥m+s, where s≥1 counts the cycles touched by K. Therefore at least
```text
t−u−(J−k−m−s) ≥ m+s+1
```
marks touch the hub, including at least two marked cycles since each has only two ends. No K-incident protected slot can see Pred(a): then release it and a marked end slot on a different cycle, return via W, and obtain the forbidden mixed SCC. At least k+s≥t+s slots touch K (each touched cycle crosses the cut twice or more). Thus at most u+J+m−k−s≤t+m−1−s slots can see Pred(a); reverse reserve requires at least t+m since a has degree 2m. Contradiction.

If K has a vertex adjacent to a, take an arrival edge from that vertex to a. Every end slot from a on another cycle is unmarkable, since it could be released together with this arrival. The arrival slot is also unmarkable because it touches K. At most one end can therefore be marked. If there is an internal vertex outside K, rho≥1 and at most 1+J−k−rho≤t−u−1 marks exist. If there is none, all slots touch K and no mark exists. Both cases contradict t−u>0. This proves the claim.

There is now only one exterior-reached terminal, and we can use the predecessors of all exterior bricks. Its degree includes all 2u exterior incidences, so at least q≥t marks exist. Since a lies in K, they are all middle slots. If r cycles contain a mark, their marked edges have at least q+r distinct endpoints A (path forests on disjoint internal vertices, at least one component on each marked cycle). Every vertex of A has protected degree two. At least 2(m−r) protected slots, namely the ends at a on unmarked cycles, are invisible to Pred(A), because any available marked return at a reached A vertex uses a different cycle. But reverse reserve requires at least t+|A|≥2t+r visible protected slots, allowing at most m−1−r invisible. Contradiction.

The two-edge release criterion is an instance of the classical [cut-pair series relation](https://arxiv.org/abs/cs/0702113). The proof here uses the model's own forward and reverse Hall reserves and physical eligibility, not a claim about arbitrary Hamiltonicity of cacti or an earlier literature resolution. For the unrestricted target see [Chvátal](https://doi.org/10.1016/0012-365X(73)90138-6) and [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039).

Run `node check_bouquet_host.js` for 75 bouquet profiles, 6,948 paired deletions by direct connectivity, 112,761 masks, and 974,516 visibility-budget shapes. These do not replace the symbolic proof.
