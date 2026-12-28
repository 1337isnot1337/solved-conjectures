# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3663) with Claude Opus 5.6.

The Lean development proves the theorem and the corollary of [PROOF.md](PROOF.md) for every infinite cardinal $`\kappa`$. No published theorem is assumed. The case of Komjáth's theorem that the construction uses is proved in Lean, following the shorter argument of [Pitz](https://arxiv.org/pdf/2005.05816).

## Main statements

All names are in the namespace `KrillMinorClass`.

- `exists_graphs` is the theorem. For every infinite $`\kappa`$ there are graphs $`G`$ and $`\Gamma`$ such that $`\Gamma-X`$ contains a copy of $`G`$ for every set $`X`$ of fewer than $`\kappa`$ vertices, and no two disjoint subgraphs of $`\Gamma`$ both have $`G`$ as a minor. The graph $`G`$ has exactly $`\kappa^{++}`$ vertices.
- `exists_graph_no_epp` is the corollary. For every infinite $`\kappa`$ there is a graph $`G`$ with $`\kappa^{++}`$ vertices such that no class $`\mathcal G`$ with $`G\in\mathcal G\subseteq\mathcal M(G)`$ has the $`\kappa`$-EPP or the EPP.
- `krill_problem_1_20` states this for the classes $`\mathcal T(G)`$ and $`\mathcal M(G)`$, with the same graph $`G`$ for both.
- `hasKappaEPP_of_card_lt` is the statement in the second remark of Section 5. If $`\kappa`$ is uncountable and $`G`$ has fewer than $`\kappa`$ vertices, then $`\mathcal T(G)`$ and $`\mathcal M(G)`$ have the $`\kappa`$-EPP. So $`G`$ has to depend on $`\kappa`$.

**Lean excerpt**

```lean
theorem krill_problem_1_20 (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = succ (succ κ) ∧
      ¬ HasKappaEPP (topologicalMinorClass G) κ ∧ ¬ HasKappaEPP (minorClass G) κ ∧
      ¬ HasEPP (topologicalMinorClass G) ∧ ¬ HasEPP (minorClass G)
```

## Definitions

- `IsMinor` uses branch sets: nonempty, connected, pairwise disjoint vertex sets, which may be infinite, with an edge between the sets of any two adjacent vertices.
- `IsTopologicalMinor` uses distinct branch vertices and one path for each edge. A path contains no branch vertices except its ends, and paths for different edges meet only in branch vertices.
- `GraphClass` is a class of graphs that is closed under isomorphism. The graphs have their vertices in one universe, which is also the universe of $`\kappa`$.
- `HasKappaEPP` and `HasEPP` are the two Erdős–Pósa properties as defined in Section 1 of the written proof. Disjoint subgraphs are given as an indexed family (for the graph without vertices the same empty subgraph may be used for all indices), and $`\Gamma-X`$ is the subgraph induced by the complement of $`X`$.

## Dependence on the cardinal

`hasKappaEPP_of_card_lt` gives both classes the property for every uncountable $`\kappa\gt|G|`$. So for every graph $`G`$ there is an uncountable cardinal from which on both classes have it (`exists_uncountable_hasKappaEPP`), and no single graph works for all $`\kappa`$.

## Proof steps

- `treeGraph_not_minor` is Pitz's theorem. For disjoint sets $`S`$ and $`R`$ of points of cofinality $`\omega`$ in an uncountable regular cardinal, where $`S`$ is stationary, the tree of finite sequences with tops for $`S`$ is not a minor of the one with tops for $`R`$.
- `exists_disjoint_stationary` gives $`\theta^+`$ pairwise disjoint stationary sets of such points in $`\theta^+`$ by Ulam's argument. Fodor's lemma is taken from Mathlib.
- `IsMinor.of_plus` is Lemma 1. `exists_labels` is the part of Fact 2 that is used: for every infinite $`\theta`$ there are $`\theta^+`$ suitable graphs of size $`\theta^+`$.
- `copy_avoiding` is part (1) of the theorem.
- `exists_block`, `exists_root` and `exists_index` are statement (a), Claim 1 and statement (∗) of Section 4. `not_disjoint` is part (2).

## Not covered

- Komjáth's theorem in full, with $`2^\mu`$ graphs for every uncountable $`\mu`$. The construction needs only $`\kappa^+`$ graphs of size $`\kappa^{++}`$.
- The remarks that cite Krill's results on trees or mention the ray for $`\kappa=\aleph_0`$.

## Sources

- [Main statements](../../lean/Conjectures/KrillMinorClass.lean)
- [Definitions](../../lean/Conjectures/KrillMinorClass/Basic.lean)
- [Stationary sets](../../lean/Conjectures/KrillMinorClass/Stationary.lean)
- [Label graphs](../../lean/Conjectures/KrillMinorClass/Labels.lean)
- [The two graphs of the construction](../../lean/Conjectures/KrillMinorClass/Core.lean)
- [Graphs smaller than the cardinal](../../lean/Conjectures/KrillMinorClass/Small.lean)

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
