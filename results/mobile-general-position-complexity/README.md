# Mobile general position complexity

**Lean status:** partial. The threshold, prescribed-start and labelled coverage problems are PSPACE-complete on diameter-two graphs with a strict majority of universal vertices. Membership for unrestricted graphs and the combined labelled prescribed-start theorem remain outside those statements. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-230). [Earlier scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mobile-general-position-complexity/FORMALIZATION.md).

**Solved.** The mobile general position threshold problem is PSPACE-complete even on diameter-two graphs with a majority of universal vertices. Checking a supplied initial configuration, and the variant where every robot must visit every vertex, are PSPACE-complete on the same family.

The reduction converts proper four-colouring reachability to covering a clique-reconfiguration component. A bank of universal vertices forces the mobile configurations to be cliques and implements the necessary addition/removal moves.

[Proof](PROOF.md) · [Literature and verification audit](AUDIT.md) · [Exact move checker](verify.py) · [Exact formula on three-layer cones](CONE.md)

**Shared Lean package.** [`MobileGPComplexity.lean`](../../lean/Conjectures/MobileGPComplexity.lean) proves that the reduction is correct in both directions for all four variants, and the structure of the host graph, using only the standard axioms. The complexity-class statements are not in the shared package. See the [formalization scope](FORMALIZATION.md).

**Related work.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P011163/v/1/paper.pdf#page=2) adapts this project’s controlled four-colouring construction to mutual visibility. His Theorems 1 and [2](https://worldresearchstate.com/research/papers/WRS-P011163/v/1/paper.pdf#page=4) treat reachability and coverage for that different placement rule.

**A sufficient condition for four robots.** [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P011670/v/1/paper.pdf#page=1) proves that a finite connected graph containing a clique of size $`10^8`$ has mobile general position number at least four. This rules out the family asked for in Problem 8.4 of Shallcross and coauthors. The complexity result here concerns deciding the threshold for an input graph.

## External Lean proof of the mission goal

[Threshold, prescribed start and completely mobile variants](../../integrations/prove2me/missions/mobile-general-position-complexity/goal.lean) · [Lean proof](../../integrations/mission-proofs/mobile_cover_complexity.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This covers PSPACE-completeness in the standard sense, for Turing machines with polynomial space and polynomial-time many-one reductions from every PSPACE language, of the threshold, prescribed-start and completely mobile variants, on encodings of diameter-two graphs in which more than half of the vertices are universal. PSPACE membership for other graphs, the completely mobile variant with a supplied initial set and the [three-layer cone](CONE.md) result are not part of the statement. The Lean proof uses the same kind of host graph, but it encodes Turing machine computations directly instead of citing the hardness of four-colouring reachability. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
