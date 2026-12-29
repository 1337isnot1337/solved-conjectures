# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3818) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The written results of the [proof](PROOF.md) are formalized completely in Lean 4 with Mathlib. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The main file is [MetricCompletionsInd.lean](../../lean/Conjectures/MetricCompletionsInd.lean). All names below are in the namespace `MetricCompletionsInd`.

## Main theorems

| Text | Lean name | Statement |
| --- | --- | --- |
| Theorem 1 | `theorem_1` | For every natural number $`n`$ there is a metrizable space $`Y`$ with ind = 0 and covering dimension $`n`$. Every completely metrizable space that contains $`Y`$ as a subspace contains a copy of the cube $`[0,1]^n`$. |
| Corollary 2, for all completely metrizable spaces around $`Y`$ | `corollary_2` | There is a metrizable space $`Y`$ with ind = 0 such that every completely metrizable space $`Z`$ that contains $`Y`$ has infinite ind and contains a copy of every finite-dimensional separable metrizable space. |
| Corollary 2, for completions | `corollary_2_completions` | The same for every complete metric space $`Z`$ with a dense embedding of $`Y`$. |
| Remark after Corollary 2 | `spaceY_one_completions` | No completion of the space $`Y_1`$ preserves ind. |
| The completion of the space in Corollary 2 | `ind_completion_sumY`, `covDim_sumY` | For every metric that gives its topology, the metric completion has infinite ind. The space itself has infinite covering dimension. |
| Question 2 of Kulesza | `kulesza_question_2` | There is a metric space with ind = 0 such that no completion has the same ind. |

**Lean excerpt**

```lean
theorem theorem_1 (n : ℕ) : ∃ (Y : Type) (_ : TopologicalSpace Y),
    TopologicalSpace.MetrizableSpace Y ∧ smallInductiveDimension Y = 0 ∧ covDim Y = n ∧
      ∀ (Z : Type u) [TopologicalSpace Z] [TopologicalSpace.IsCompletelyMetrizableSpace Z]
        (e : Y → Z), IsEmbedding e → ∃ g : Cube n → Z, IsEmbedding g
```

The text assumes $`n\ge1`$. The Lean theorem also includes the trivial case $`n=0`$.

## Definitions

- The small inductive dimension is `smallInductiveDimension` from Mathlib. It is defined recursively by a base of open sets whose boundaries have smaller dimension. The empty space has the value `⊥`, and a space without finite dimension has the value `⊤`.
- The covering dimension is `WeakSelectionsMetrizable.covDim`, defined by finite open covers and their finite open refinements. The empty space has the value 0 here instead of −1. This does not affect the theorems. It is reused from the [formalization on weak selections](../../lean/Conjectures/WeakSelectionsMetrizable/Dimension.lean).
- A subspace is modelled by an embedding (`IsEmbedding`). A completion of $`Y`$ is a complete metric space $`Z`$ with a dense embedding of $`Y`$ (`IsDenseEmbedding`). The metric of $`Z`$ only has to give the topology of $`Y`$, as in the text.
- In Corollary 2 a separable metrizable space is called finite-dimensional if its covering dimension or its small inductive dimension is finite. The Lean statement covers both cases.

## Lemmas of the text

| Text | Lean name | Source |
| --- | --- | --- |
| Lemma 1 | `lemma_1` | [Cuts.lean](../../lean/Conjectures/MetricCompletionsInd/Cuts.lean) |
| Lemma 2 | `lemma_2` | [Cuts.lean](../../lean/Conjectures/MetricCompletionsInd/Cuts.lean) |
| Lemmas 3, 4, 5 and 6 | `CutSystem.lemma_3`, `CutSystem.lemma_4`, `CutSystem.lemma_5`, `CutSystem.lemma_6` | [Space.lean](../../lean/Conjectures/MetricCompletionsInd/Space.lean) |
| Section 6, upper bound | `CutSystem.dimLE_preimage`, `CutSystem.dimLE_Y` | [CoveringDimension.lean](../../lean/Conjectures/MetricCompletionsInd/CoveringDimension.lean) |
| Section 6, lower bound | `CutSystem.not_dimLE_Y` | [CoveringDimension.lean](../../lean/Conjectures/MetricCompletionsInd/CoveringDimension.lean) |

Lemmas 3 to 6 are proved for every space with finitely many sequences of cuts as in Lemma 1. Lemmas 4 and 5 need compactness, and Lemma 5 also needs a nonempty space. The cube has such sequences by Lemma 1 (`nonempty_cutSystem`).

## Published theorems that are proved

| Theorem | Lean name | Source |
| --- | --- | --- |
| Lavrentieff | `lavrentieff` | [Lavrentieff.lean](../../lean/Conjectures/MetricCompletionsInd/Lavrentieff.lean) |
| Poincaré and Miranda | `poincare_miranda` | [CubeDimension.lean](../../lean/Conjectures/MetricCompletionsInd/CubeDimension.lean) |
| The cube $`[0,1]^n`$ has ind and covering dimension $`n`$ | `ind_cube`, `covDim_cube` | [CubeDimension.lean](../../lean/Conjectures/MetricCompletionsInd/CubeDimension.lean) |
| A metrizable union of $`n+1`$ subspaces of covering dimension 0 has covering dimension at most $`n`$ | `dimLE_of_decomposition` | [Decomposition.lean](../../lean/Conjectures/MetricCompletionsInd/Decomposition.lean) |
| Menger and Nöbeling: a separable metrizable space of covering dimension at most $`d`$ embeds in $`[0,1]^{2d+1}`$ | `menger_nobeling` | [Embedding.lean](../../lean/Conjectures/MetricCompletionsInd/Embedding.lean) |

The theorem of Poincaré and Miranda is derived from the [smooth fixed point theorem](../../lean/Conjectures/CompactPerfectSetSquare/SmoothFixedPoint.lean) that was already in this repository. The cuts of the line and the diagonal argument for the labels are reused from the formalization on weak selections.

## Differences from the text

1. The hedgehog with spines indexed by $`C`$ is realized inside the Hilbert space $`\ell^2(C)`$. The point $`t\cdot c`$ is the vector with the entry $`t`$ at $`c`$ and zeros elsewhere. The ambient space $`E`$ has this Hilbert space as a factor in place of the hedgehog.
2. The text derives the lower bound for the covering dimension of $`Y_n`$ from the theorem of Katětov and Morita on completions. The Lean proof does not use this theorem and does not contain it. It takes separators in $`Y_n`$, extends them to open sets of $`E`$, and applies Lemma 6 and the theorem of Poincaré and Miranda.
3. In the upper bound the partitions of Section 6 are indexed by the members of a countable base of clopen sets instead of a partition of each cut into clopen sets.
4. Lemma 2 is stated as in the text. When it is applied to the index set $`P_k`$, one additional point is added to this set, so that it is visibly nonempty.

Section 7 of the text describes earlier work and is not part of the formalization.
