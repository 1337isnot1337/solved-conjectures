# Audit and scope

[Exact research proof](https://github.com/1337isnot1337/solved-conjectures/blob/a7a4b8a300d3e636936f286e5ce7c47c7aed4020/research/bermond-thomassen-near-minimum-order.md), blob `49234a696767444650a4b955e5132d73b4595b6f`. The theorem ranges over arbitrary positive cycle counts under the stated order relation, not a numerical check. It does not settle the conjecture for unrestricted order.

1. Apply Tutte–Berge to the undirected graph of opposite arc pairs. Odd-component deficiency is computed against a matching of size one less than the target. Arc counts across different components use at most one directed arc per unordered pair.
2. In the larger range, concavity rules out a nonempty deletion set. When all components are capped one below the maximum, convexity on their sizes gives a strict contradiction, leaving one large component and singleton vertices.
3. Cross digons are absent. Each chosen out-neighbor is therefore counted among those missing the return arc. The minimum out-degree bounds those missing returns by the internal out-degree, which is used in the Cauchy–Schwarz step to force a triangle made of actual arcs.
4. After taking the triangle, the remaining bidirected clique candidate has even order. Averaging a uniform perfect matching avoids all missing edges because their expected count is strictly below one.
5. The threshold construction rules out only a packing consisting entirely of digons. The 2026 asymptotic result and the near-directed relaxation solve different statements; the registry's empty-graph refutation is a mistranslation, not prior disproof. See the [proof note](PROOF.md#prior-art-and-remaining-scope) for primary links and uncertainty about priority.

Direct written self-audit only. No independent review or Lean formalization.
