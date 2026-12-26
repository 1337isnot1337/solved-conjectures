# Mallik–Diwan–Kothari degree-count conjecture

**False for every $k\geq 3$.** Conjecture 8.9 predicts a lower bound on the number of degree-$`k+1`$ vertices in a minimal $k$-extendable bipartite graph. Two complete bipartite blocks and two matchings give counterexamples for each such $k$. The smallest graph in this family has 16 vertices, 36 edges and ten vertices of degree four, where the conjecture requires eleven.

- [Complete proof](PROOF.md)
- [Source and priority audit](AUDIT.md)
- [Independent exact checks](verify.py), run with `python3 verify.py`
- [Discovery issue #825](https://github.com/1337isnot1337/solved-conjectures/issues/825)

A direct matching proof is self-contained and does not depend on enumeration. The written proof awaits external refereeing.

**Lean status:** full. Lean constructs a minimal extendable bipartite counterexample for every stated even order and verifies its exact edge and degree counts. Explicit permutations identify the original 16-vertex search witness with the smallest family member. [Theorems and verification receipt](FORMALIZATION.md).

**Separate Lean witness.** [Genbox’s 27 November formalization](https://github.com/lefttosolve2/open-math-agents/pull/6168) verifies the smallest counterexample. The [Lean source](https://github.com/lefttosolve2/open-math-agents/blob/8be84599ad8c8ed3e78e4bb2142cf3161b722aff/proofs/arxiv-2404.06445.lean#L3-L5) credits the construction here. At 16 vertices and extendability three, ten vertices have degree four, below the proposed lower bound of 52/5. [Statement](../../integrations/mission-proofs/open-math-agents/OMAStatements/S_arxiv_2404_06445.lean) · [Lean proof](../../integrations/mission-proofs/open-math-agents/OMAProofs/P_arxiv_2404_06445.lean) · [Sources and checks](../../integrations/mission-proofs/OTHER-SOURCES.md#open-math-agents)

## Prove2Me submissions

- [Counterexamples for every k and every order in the explicit range](../../integrations/prove2me/missions/mallik-diwan-kothari-degree-count/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_75/hex_0d/Sol_Prove2MeMinimalExtendableDegreeCount_all_orders_counterexamples.lean) · [@ichxorya](https://prove2.me/submissions/40e396a8-0c7e-4030-911e-85c6a36bf2eb) · 2026-12-17. Reuses Lean code from this repository. @ichxorya ported the repository’s Lean counterexample family and added compatibility lemmas and the MallikBridge translation. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/MallikDegreeTheorems.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
