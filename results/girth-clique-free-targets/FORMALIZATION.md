# Lean formalization of the girth theorems

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3713) with Claude Opus 5.6.

The main module is [GirthCliqueFreeTargets.lean](../../lean/Conjectures/GirthCliqueFreeTargets.lean). It proves Theorems 1, 2 and 3 of [the proof](PROOF.md), the answer to Problem 10.1, and the remark on the clique condition. The published theorems that the written proof cites are either proved in Lean or not needed, so no hypothesis is left.

## Definitions

* Graphs are Mathlib's `SimpleGraph` on a vertex type in an arbitrary universe, so they may have any cardinality.
* The girth is `SimpleGraph.egirth`. It is infinite for forests.
* `(⊤ : SimpleGraph ℕ).Free H` says that $`H`$ does not contain the countably infinite complete graph.
* `G →g H` is the type of homomorphisms. `Nonempty` and `IsEmpty` of it stand for $`G\to H`$ and $`G\not\to H`$.
* `IsHenson R` says that $`R`$ is countable, triangle-free and has the extension property: for disjoint finite vertex sets $`A`$ and $`B`$ with $`A`$ independent, some vertex outside both is adjacent to all of $`A`$ and to nothing in $`B`$. This is the usual characterization of Henson's graph. `hensonGraph` is an explicit such graph on the natural numbers. The uniqueness of such a graph up to isomorphism is not formalized and not used.

## Main theorems

**Lean excerpt**

```lean
theorem problem_10_1 (l : ℕ) :
    (∀ (W : Type u) (H : SimpleGraph W), ¬ H.IsBipartite → (⊤ : SimpleGraph ℕ).Free H →
      ∃ (V : Type u) (G : SimpleGraph V), (l : ℕ∞) < G.egirth ∧ IsEmpty (G →g H)) ↔ l ≤ 5

theorem theorem_1 : Countable Label ∧ (⊤ : SimpleGraph ℕ).Free target ∧
    ∀ (V : Type u) (G : SimpleGraph V), 7 ≤ G.egirth → Nonempty (G →g target)

theorem theorem_2 {W : Type u} (H : SimpleGraph W) (hH : (⊤ : SimpleGraph ℕ).Free H) :
    ∃ (V : Type u) (G : SimpleGraph V), 6 ≤ G.egirth ∧ IsEmpty (G →g H)

theorem theorem_3 : IsHenson hensonGraph ∧
    (∀ (V : Type u) (G : SimpleGraph V), 13 ≤ G.egirth → Nonempty (G →g hensonGraph)) ∧
    ∀ (W : Type v) (H : SimpleGraph W), H.CliqueFree 3 →
      ∃ (V : Type v) (G : SimpleGraph V), G.egirth = 12 ∧ IsEmpty (G →g H)
```

The graph `target` is the graph $`H_0`$ of Theorem 1. It is one explicit graph on a countable type and does not depend on the universe of $`G`$. `target_not_isBipartite` states that it is not bipartite. `target_counterexample` collects these properties and concludes that this single graph refutes the statement of the problem for every $`l\ge6`$, with $`G`$ in any universe. `exists_girth_eq_six` is Theorem 2 with girth exactly 6.

`nonempty_hom_of_clique` states that a graph containing the infinite complete graph receives every graph without a four-cycle. `clique_condition_necessary` draws the consequence for $`l\ge4`$ in Section 5 of the proof.

## Supporting results

* [Filtration.lean](../../lean/Conjectures/GirthCliqueFreeTargets/Filtration.lean) contains the filtrations of Section 1 (`exists_filtration`), stated for sets closed under any operation with countable values. It bounds the size of the pieces $`A_{\alpha+1}\setminus A_\alpha`$, which is all the proofs use, and does not state the bound on $`\lvert A_\alpha\rvert`$.
* [Henson.lean](../../lean/Conjectures/GirthCliqueFreeTargets/Henson.lean) constructs Henson's graph and shows that every countable triangle-free graph is an induced subgraph of any graph with `IsHenson` (`IsHenson.nonempty_embedding`).
* [LargeGirth.lean](../../lean/Conjectures/GirthCliqueFreeTargets/LargeGirth.lean) proves Theorem 1. It also proves the theorem of Erdős and Hajnal that a graph without a four-cycle has a proper colouring with countably many colours (`exists_nat_coloring`).
* [GirthSix.lean](../../lean/Conjectures/GirthCliqueFreeTargets/GirthSix.lean) proves Theorem 2.
* [TriangleFree.lean](../../lean/Conjectures/GirthCliqueFreeTargets/TriangleFree.lean) proves Theorem 3. The first part holds for every graph with `IsHenson` (`nonempty_hom_henson`), and `exists_order_reach` is the Lemma of Section 4.

## Differences from the written proof

* The written proof makes two labels adjacent in $`H_0`$ if some graph realizes them. The Lean graph uses the properties of such labels that the clique argument needs, including (2.2), as the definition. The clique argument uses an ultrafilter on the natural numbers in place of Ramsey's theorem and successive subsequences.
* The nested cells are built by induction on the cardinality of the graph, with levels numbered from $`0`$. The colouring $`\rho`$ comes from the Erdős–Hajnal theorem and not from the order of the cells.
* Theorem 2 is proved by recursion along the common neighbourhoods of the finite cliques of $`H`$. The ordinal rank, the graphs $`G_\xi`$ and statement (3.1) are not formalized. The step that attaches copies along all injections is the same.
* That $`H_0`$ is not bipartite follows from Theorem 3 applied to an edge, and not from the seven-cycle.
* The second part of Theorem 3 uses the shift graph on pairs from a large linear order. It is triangle-free, has large chromatic number and contains an explicit four-cycle, so the cited theorems of Erdős and Rado and of Erdős and Hajnal are not needed there.

## Scope

The formalization covers the mathematical statements, not the literature claims. The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
