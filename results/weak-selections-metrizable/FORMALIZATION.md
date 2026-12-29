# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3796) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The two theorems of the [written proof](PROOF.md), the answers to the three questions of Gutev and Remarks 1 and 2 are proved in Lean 4 with Mathlib. No published theorem is assumed. The parts of the cited theorems that the Lean proof needs are proved as well, including the existence of a zero-dimensional metrizable space of positive dimension as in Roy's theorem. Some cited theorems are avoided and are not formalized; see the last two sections.

- Main file: [WeakSelectionsMetrizable.lean](../../lean/Conjectures/WeakSelectionsMetrizable.lean). All names below are in the namespace `WeakSelectionsMetrizable`.
- Submodules: [Dimension](../../lean/Conjectures/WeakSelectionsMetrizable/Dimension.lean), [Upper](../../lean/Conjectures/WeakSelectionsMetrizable/Upper.lean), [Transversal](../../lean/Conjectures/WeakSelectionsMetrizable/Transversal.lean), [Cuts](../../lean/Conjectures/WeakSelectionsMetrizable/Cuts.lean), [Example](../../lean/Conjectures/WeakSelectionsMetrizable/Example.lean), [Suborderable](../../lean/Conjectures/WeakSelectionsMetrizable/Suborderable.lean), [Selections](../../lean/Conjectures/WeakSelectionsMetrizable/Selections.lean).

## Definitions

- `DimLE X n` says that every finite open cover of the space has a finite open refinement that covers it and in which every point lies in at most $`n+1`$ members. `covDim X` is the least such $`n`$, or $`\infty`$. This is the covering dimension $`\dim`$ of nonempty spaces. The empty space gets the value 0 instead of $`-1`$.
- `ZeroDim X` says that the clopen sets form a base. Strongly zero-dimensional means `covDim X = 0`. By `covDim_eq_zero_iff_clopen` this holds for a normal space if and only if disjoint closed sets are separated by clopen sets (`ClopenSeparated X`).
- `TwoSets X` is the family of all sets with one or two points. A family of subsets carries the subspace topology of the Vietoris topology `TopologicalSpace.vietoris` of Mathlib. `IsContSelection F σ` says that `σ S ∈ S` for all `S ∈ F` and that `σ` is continuous. `IsContWeakSelection σ` is the case `F = TwoSets X`.
- `WeaklyOrderable X` says that there is a linear order whose order topology is contained in the topology of the space.
- `ExtensionProperty X` is the property in Question 14: every continuous weak selection for a nonempty closed subspace extends to a continuous weak selection for the whole space.
- `SelLT σ x y` is the relation $`x\lt_\sigma y`$, and `selTopology σ` is the topology $`T_\sigma`$. `IsCWS X` says that the topology is the supremum of the topologies $`T_\sigma`$ for a family of continuous weak selections. Mathlib orders topologies in the opposite way, so the definition contains an infimum.
- `Suborderable X` says that the space embeds in a linearly ordered space with its order topology. The ordered space may lie in any universe.

## Main theorems

**Theorem 1.** `theorem_1`: for every nonempty metrizable space $`X`$ there are a discrete space $`D`$ and a nonempty subspace $`E`$ of $`X\times D^{\mathbb N}`$ such that the projection to $`D^{\mathbb N}`$ is injective on $`E`$ and $`\dim E=\dim X`$. The value $`\infty`$ is allowed.

**Lean excerpt**

```lean
theorem theorem_1 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : DiscreteTopology D) (E : Set (X × (ℕ → D))),
      E.Nonempty ∧ InjOn Prod.snd E ∧ covDim E = covDim X
```

**Theorem 2.** `theorem_2`: there is a zero-dimensional metrizable space $`E`$ that is weakly orderable, has $`\dim E>0`$ and has a continuous weak selection.

**Lean excerpt**

```lean
theorem theorem_2 : ∃ (E : Type) (_ : TopologicalSpace E),
    TopologicalSpace.MetrizableSpace E ∧ ZeroDim E ∧ WeaklyOrderable E ∧ 0 < covDim E ∧
      ∃ σ : TwoSets E → E, IsContWeakSelection σ
```

`WeaklyOrderable.exists_weakSelection`, `WeaklyOrderable.exists_finiteSelection` and `WeaklyOrderable.exists_compactSelection` give continuous selections for every weakly orderable space, on the sets with one or two points, on all nonempty finite sets and on all nonempty compact sets.

**The questions of Gutev.** `question_15`, `question_14` and `question_16` are the negations of the three universal statements, for spaces in `Type`. The survey assumes that all spaces are infinite. The example is infinite by `infinite_of_covDim_pos`, and `single_example` states all its properties for one space.

- `question_14_general`: a zero-dimensional weakly orderable Hausdorff space with the extension property is strongly zero-dimensional.
- `WeaklyOrderable.isCWS`: a zero-dimensional weakly orderable Hausdorff space is a CWS-space.
- `Suborderable.covDim_eq_zero`: a suborderable space in which any two points are separated by a clopen set has covering dimension 0.
- `question_16_example`: one zero-dimensional metrizable space that is weakly orderable, is a CWS-space and is not suborderable.

**Remarks.** `remark_1`: for every nonempty zero-dimensional metrizable space there is a nonempty zero-dimensional weakly orderable metrizable space of the same dimension. `remark_2`: there is a zero-dimensional metrizable space of positive dimension with a sequence of clopen partitions that separates its points. `covDim_eq_zero_of_partitions`: a space with a sequence of clopen partitions whose members together form a base has covering dimension 0.

## How the cited theorems are handled

- *Theorem on partitions* [En, Theorem 3.2.6]. `dimLE_iff_separators` proves it for normal spaces.
- *Subspace and product theorems.* Only one consequence is needed, and `DimLE.of_isInducing` proves it: if $`X`$ is metrizable and $`\dim X\le n`$, then every subspace of $`X\times D^{\mathbb N}`$ has dimension at most $`n`$. The proof uses Dowker's theorem on arbitrary open covers (`DimLE.fineCover`) and a criterion of Vopěnka by sequences of covers (`DimSeq.dimLE`).
- *The spaces of Roy and Kulesza.* `exists_zeroDim_not_separated` constructs a nonempty metrizable space with a base of clopen sets in which two disjoint closed sets are not separated by a clopen set. It is not Roy's space. It is a variant of the space in [the note on completions](../metric-completions-ind/PROOF.md) for $`n=1`$, with the real line in place of the interval.
- *Question 14.* The written proof cites Theorem 4.3 of Gutev's survey and a theorem of Herrlich. The Lean proof does not use them. For disjoint closed sets $`A,B`$ and a point $`q`$ outside both, it extends a weak selection for $`A\cup\{q\}\cup B`$ with $`A\lt q\lt B`$. The extension separates $`A`$ and $`B`$ by a set whose boundary lies in $`\{q\}`$, and a small clopen neighbourhood of $`q`$ removes the boundary.
- *Question 16.* The proposition of Purisch is proved in `Suborderable.lean`. For the CWS property the written proof uses one order for every clopen set and point. The Lean proof uses two orders that are reversed on the complement of the clopen set.

## Differences and limits

- In Theorem 1 the written proof uses the cardinal equation $`\kappa^{\aleph_0}=2^\kappa`$. The Lean proof constructs $`D`$ from iterated power sets and proves directly that the power set of $`D`$ injects into $`D^{\mathbb N}`$ (`exists_big`). It reserves a slice for every closed set, not only for the intersections of separators, and so $`E`$ meets every closed set that meets all slices.
- The written proof of Theorem 2 mentions $`\dim E=1`$, because the spaces of Roy and Kulesza have dimension 1. The Lean theorem states $`\dim E>0`$, as in the statement of Theorem 2.
- Remark 3 is not formalized. It describes the weight of the space and cites a theorem on complete metrizability to explain why an open question of Gutev and Nogura is not answered.
- Theorem 4.3 of the survey, Herrlich's theorem and the general theorem of García-Ferreira, Miyazaki, Nogura and Tomita are not formalized as separate statements.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
