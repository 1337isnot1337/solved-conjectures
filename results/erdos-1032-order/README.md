# Erdős’s minimum-degree problem for four-critical graphs

**The largest possible minimum degree has order $`n/\log n`$ for every sufficiently large number $`n`$ of vertices.** Here a four-critical graph needs four colors and deleting any single edge leaves a graph needing three.

[Erdős's question as recorded by Chung and Graham](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CriticalWithLargeMinDegree.html) asks for the magnitude of this extremal function. Simonovits and Toft obtained a lower bound of order $`n^{1/3}`$ in 1972. In 2026 [Ethan Yang](https://github.com/ethn-y/erdos-1032) ruled out linear minimum degree. His explicit estimate gives the upper bound used here.

The new step is a matching construction. Two binary addresses force the endpoints of an edge to have the same color in any attempted three-coloring. Changing the addresses can move that single conflict to any edge in a collection of complete bipartite graphs. Even the vertices that enforce the addresses lie in those graphs. Passing to a minimal obstruction preserves enough edges at every vertex.

1. [Main proof](PROOF.md) gives the construction, the argument for criticality, and the passage to every large order.
2. [Implementation and size bound](ROUTING.md) builds the address choices with graph edges and fits every vertex into the required space. This is part of the proof.
3. [Sources and verification](REVIEW.md) distinguishes the order question from the earlier yes-or-no results and describes the [finite checks](verify.py).

The [Lean proof](../../lean/Conjectures/Erdos1032Result.lean) gives both bounds and shows that a four-critical graph attains the maximum for every sufficiently large order. The leading constant remains undetermined. See the [verification record](REVIEW.md#lean-proof) for the formal statement and checks. The written construction has no independent review recorded here.

**External Lean check of the upper bound.** On 22 December 2026 Plasma AI [replayed](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/additive_combinatorics/davis_2026_solved_conjectures/evidence/verify/replay_receipt.md) the project’s [formalization of Ethan Yang’s bound](https://github.com/1337isnot1337/solved-conjectures/blob/4ecd83cc043b250f9fadf2b9595f438f31a23926/lean/Conjectures/Erdos1032UpperFinal.lean#L10-L14). The [statement review](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/additive_combinatorics/davis_2026_solved_conjectures/evidence/verify/statement_fidelity/grade.md) covers `Erdos1032.degree_bound`, which gives $`d\log n\le112n`$ for a four-critical graph of positive order $`n`$ and a lower bound $`d`$ on every degree. The matching construction and the two-sided order theorem lie outside that check.

If you use this construction, please credit its authors and cite [Cinna Davis’s project](https://itsdavis.com/) and [the proof record](https://github.com/1337isnot1337/solved-conjectures/issues/1495). Please also credit Erdős for the question and Yang for the upper bound.
