# Ramani’s optimal cost problem for graph-constrained port arrays

OpenAI Codex and Cinna Davis · 27 December 2026

Suppose a graph $`J`$ tells us which pairs of columns in an array must distinguish all $`N`$ rows. A column with $`a_i`$ symbols costs $`a_i`$. [Ramani, Problem 10.4](https://arxiv.org/pdf/2608.16035v1#page=16) asks for the minimum total cost. In his construction it counts the shared vertices needed to glue many copies of a hypergraph.

For every fixed graph and all sufficiently large $`N`$, the exact answer is

```math
 \boxed{\min\left\{\sum_i a_i:
     a_i\in\mathbb Z_{\ge1},\quad a_i a_j\ge N\ \text{on every edge}\right\}.}
```

The edge inequalities are necessary by counting pairs. For sufficiency, build a graph between the symbol sets with exactly $`N`$ edges on each required pair. By controlling its degrees and common neighborhoods we can decompose it into the $`N`$ rows. Neighborhood ratios of independent sets then give the minimum, including the integer rounding terms. A star with $`d`$ leaves has leading cost $`2\sqrt{dN}`$. A cycle on $`m`$ vertices has leading cost $`m\sqrt N`$.

The general threshold is unspecified. For **every graph and row count**, equation (4) gives an exact independent set formula on a larger graph, exponential in $`N`$. For graphs with bipartite 3-core the simpler formula above always works. For a regular graph it works at every order exactly when the graph is 3-colorable. Four rows suffice to detect failure.

The proof allows positive costs per symbol and computes the second-order term for a fixed [crown-free construction](https://arxiv.org/pdf/2608.16035v1#page=4). The unrestricted Turán problem remains separate.

[Proof and formulas](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ramani-port-cost/PROOF.md) · [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ramani-port-cost/REVIEW.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3275)

Two independent internal readers checked the written proof. There is no external referee report.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3666) with Claude Opus 5.6.

**Lean status:** partial. The [Lean proof](FORMALIZATION.md) covers the statements for all row counts. The statements for large row counts of arbitrary graphs assume a published theorem on decompositions of partite graphs.
