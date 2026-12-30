# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3905) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The Lean modules prove Theorem 1, Theorem 2 and the negative answer to Problem 6.3 of the [written proof](PROOF.md). There are no hypotheses for published theorems: weaker or explicit forms of all cited results are proved too. The main module is [FaithfulUniversalGraphs.lean](../../lean/Conjectures/FaithfulUniversalGraphs.lean).

## Definitions

- `NoMinor t G` says that $`G`$ has no $`K_t`$ minor: there are no $`t`$ pairwise disjoint, nonempty connected sets of vertices with an edge between any two of them.
- `G ⊑ U` is Mathlib's `SimpleGraph.IsContained`: $`G`$ is isomorphic to a subgraph of $`U`$, not necessarily induced.
- `PathwidthLE G k` says that $`G`$ has a path-decomposition whose bags have at most $`k+1`$ vertices.
- `IsFaithfulUniversal t n U` says that $`U`$ has no $`K_t`$ minor and contains every graph on `Fin n` without a $`K_t`$ minor.
- `minOrder t n` is $`u_t(n)`$, the least $`N`$ such that some graph on `Fin N` is faithful universal. `exists_minOrder` shows for $`t\ge1`$ that the minimum is attained, and `minOrder_le` shows that it is a lower bound for faithful universal graphs on every finite vertex type.
- `Real.logb 2` is the logarithm to base $`2`$.

## Main theorems

All names are in the namespace `FaithfulUniversalGraphs`.

`theorem_one` is Theorem 1. The constant $`C`$ depends only on $`t`$.

**Lean excerpt**

```lean
theorem theorem_one : ∀ t : ℕ, 4 ≤ t → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, t ≤ n →
    ∀ {V : Type u} [Fintype V] (U : SimpleGraph V), NoMinor t U →
      (∀ G : SimpleGraph (Fin n), PathwidthLE G (t - 2) → G ⊑ U) →
        C⁻¹ * ((t : ℝ) - 2) ^ (((n : ℝ) - t + 1) / 2) ≤ Fintype.card V
```

`noMinor_of_pathwidthLE` shows that graphs of pathwidth at most $`t-2`$ have no $`K_t`$ minor, and `minOrder_ge` is the resulting bound for $`u_t(n)`$.

`theorem_two` is Theorem 2.

**Lean excerpt**

```lean
theorem theorem_two : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (2 : ℝ) ^ (c * t * n) ≤ minOrder t n ∧
      (minOrder t n : ℝ) ≤ 2 ^ (C * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n)
```

`theorem_two_pathwidth` is the stronger form of the lower bound, in which $`U`$ only has to contain the $`K_t`$-minor-free graphs with $`n`$ vertices and pathwidth less than $`2t`$.

**Lean excerpt**

```lean
theorem theorem_two_pathwidth : ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ {V : Type u} [Fintype V] (U : SimpleGraph V), NoMinor t U →
      (∀ G : SimpleGraph (Fin n), NoMinor t G → PathwidthLE G (2 * t - 1) → G ⊑ U) →
      (2 : ℝ) ^ (c * t * n) ≤ Fintype.card V
```

`problem_6_3` is the negative answer to Problem 6.3. It refutes the statement even if it is only required for $`t\ge4`$ and for large $`n`$. `exists_lt_minOrder` says more: for every real $`c`$ there is a $`t\ge4`$ with $`u_t(n)\gt 2^{cn}`$ for all large $`n`$. `problem_6_3_all` is the form with all $`t\ge1`$ and all $`n`$.

**Lean excerpt**

```lean
theorem problem_6_3 : ¬ ∃ c : ℝ, ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (N : ℕ) (U : SimpleGraph (Fin N)), IsFaithfulUniversal t n U ∧ (N : ℝ) ≤ 2 ^ (c * n)
```

## The lemmas of the written proof

- The claim in the proof of Theorem 1 is `claim` in [ShortProof.lean](../../lean/Conjectures/FaithfulUniversalGraphs/ShortProof.lean).
- Lemma 3 is `lemma_three` in [Matrices.lean](../../lean/Conjectures/FaithfulUniversalGraphs/Matrices.lean). At least half of all matrices have the three properties. Probabilities are replaced by counting.
- Lemmas 4 and 5 are `lemma_four` and `lemma_five` in [Minors.lean](../../lean/Conjectures/FaithfulUniversalGraphs/Minors.lean). They are stated for cliques in $`U`$ that are linked as in $`G_w`$ (`Link`, `Chain`). `IsWordCopy.chain` in [Words.lean](../../lean/Conjectures/FaithfulUniversalGraphs/Words.lean) shows that the copies of $`G_w`$ have this form.
- Lemma 6 is `lemma_six` in [Chains.lean](../../lean/Conjectures/FaithfulUniversalGraphs/Chains.lean).
- The counting in Section 5 is `card_words_le_of_copies` in [WordCount.lean](../../lean/Conjectures/FaithfulUniversalGraphs/WordCount.lean), and the lower bound is completed in [LowerBound.lean](../../lean/Conjectures/FaithfulUniversalGraphs/LowerBound.lean).
- Lemma 7 is `lemma_seven` in [UpperBound.lean](../../lean/Conjectures/FaithfulUniversalGraphs/UpperBound.lean), for all large $`t`$ and all $`n\ge1`$. Here $`g(n)`$ is `numClasses t n`, the number of isomorphism classes. The bound $`u_t(n)\le n\,g(n)`$ is `minOrder_le_numClasses`.

The words "for large $`t`$" are replaced by explicit inequalities between the parameters: `RandParams` in Lemma 3, `Params` in Lemmas 4 to 6, and `Low` at the end of Section 5. `exists_params` in [Parameters.lean](../../lean/Conjectures/FaithfulUniversalGraphs/Parameters.lean) proves, with the values from Section 2, that such parameters exist for all large $`t`$.

## Cited theorems

- Kostochka and Thomason: `arcs_le_sqrt_log` proves that a graph with $`N`$ vertices and without a $`K_t`$ minor has at most $`480\,t\sqrt{\log t}\,N`$ edges, for $`t\ge2`$. The proof in [KostochkaThomason.lean](../../lean/Conjectures/FaithfulUniversalGraphs/KostochkaThomason.lean) follows [Alon, Krivelevich and Sudakov](https://arxiv.org/abs/2202.08530). `card_cliques_le_sqrt_log` is the bound for the number of cliques. Both are in [UpperBound.lean](../../lean/Conjectures/FaithfulUniversalGraphs/UpperBound.lean), and the main step is `arcs_le` in the first file.
- Alon, Seymour and Thomas: `exists_separation` in [Separation.lean](../../lean/Conjectures/FaithfulUniversalGraphs/Separation.lean) gives a balanced separation with at most $`(t+1)^2\sqrt n`$ common vertices. The published bound is $`t^{3/2}\sqrt n`$. The weaker one suffices for Lemma 7.
- Menger's theorem and the separator theorem with weights come from the modules for apex-forest blowups and pathwidth-four blowups in this repository. Hall's theorem is in Mathlib.

## Differences from the written proof

- In the proofs of Theorem 1 and of the lower bound in Theorem 2 the number of cliques is bounded with $`2^{2^t}`$ instead of $`2^{2d_t}`$. In Theorem 1 the factor $`(t-1)!`$ is replaced by $`(t-1)^{t-1}`$. These changes affect only the constants that depend on $`t`$.
- In Lemma 4 the sets $`S_1,\dots,S_\kappa`$ are chosen one after the other instead of at random.
- In Theorem 1 the constant $`C_t`$ is not given explicitly in the statement. The letters of a word refer to the older vertices of the clique in an order that depends on the construction, not in the order of their indices.
- The written proof derives the answer to Problem 6.3 from Theorem 1. The Lean proof derives it from Theorem 2.
- For small $`t`$ the upper bound in Theorem 2 uses that a graph without a $`K_t`$ minor has no $`K_T`$ minor for $`T\ge t`$.

The remarks at the end of the written proof about other papers and the finite checks in `check.py` are not formalized.
