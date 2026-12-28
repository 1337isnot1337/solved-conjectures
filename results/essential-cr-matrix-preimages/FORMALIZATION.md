# Lean formalization of the matrix criterion

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3764) with Claude Opus 5.6.

All theorems of the written proof are verified in Lean 4, with no published theorem left as a hypothesis. The main file is [EssentialCrMatrixPreimages.lean](../../lean/Conjectures/EssentialCrMatrixPreimages.lean) and all names below are in the namespace `EssentialCrMatrixPreimages`.

## Definitions

* `IsCR` is the array definition of combinatorially rich sets in any commutative additive semigroup, reused from [SplittingRichSets/Rich.lean](../../lean/Conjectures/SplittingRichSets/Rich.lean). `RowBound B k R` says that `R` rows are enough for all arrays with `k` columns, and `shiftSum a f H` is the element $`a+\sum_{t\in H}f(t)`$.
* `IsEssentialCR B` says that `B` belongs to an additive idempotent ultrafilter all of whose members are CR. The addition of ultrafilters is the one of Mathlib's file on Hindman's theorem. `IsJSet` and `IsCSet` are the analogous definitions with infinitely many rows.
* `solPNat A C` and `solInt A C` are the sets of vectors $`x`$ over the positive integers and over the integers such that every entry of $`Ax`$ belongs to $`C`$. The matrix has rational entries and finite index types for rows and columns. The positive integers are the type `ℕ+`.
* `ImagePartitionRegular A` says that every coloring of the positive integers with finitely many colors has a color class $`C`$ for which `solPNat A C` is nonempty.

These are in [Defs.lean](../../lean/Conjectures/EssentialCrMatrixPreimages/Defs.lean).

## Main theorems

In the first three theorems the matrix has at least one row. It may have no columns, so they contain the written cases with at least one row and one column.

**Lean excerpt**

```lean
theorem tfae_pnat [Nonempty ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℕ+, IsEssentialCR C → IsCR (solPNat A C),
     ∀ C : Set ℕ+, IsEssentialCR C → IsEssentialCR (solPNat A C),
     (∃ z : κ → ℚ, A *ᵥ z = 1) ∧ ImagePartitionRegular A]

theorem tfae_int [Nonempty ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℤ, IsEssentialCR C → IsCR (solInt A C),
     ∀ C : Set ℤ, IsEssentialCR C → IsEssentialCR (solInt A C),
     ∃ z : κ → ℚ, A *ᵥ z = 1]

theorem isCR_solInt_iff [Nonempty ι] (A : Matrix ι κ ℚ) :
    (∀ C : Set ℤ, IsCR C → IsCR (solInt A C)) ↔
      ∃ z : κ → ℤ, (A *ᵥ fun j => (z j : ℚ)) = 1

theorem schur_counterexample : ∃ C : Set ℕ+, IsEssentialCR C ∧ IsCSet (solPNat schur C) ∧
    (∀ R, ¬ RowBound (solPNat schur C) 2 R) ∧ ¬ IsCR (solPNat schur C)

theorem debnath_question : ∃ A : Matrix (Fin 3) (Fin 3) ℚ, ImagePartitionRegular A ∧
    (∃ C : Set ℕ+, IsCR C ∧ solPNat A C = ∅ ∧ ¬ IsCR (solPNat A C)) ∧
    ∃ C : Set ℕ+, IsEssentialCR C ∧ ¬ IsCR (solPNat A C)
```

`tfae_pnat` and `tfae_int` are the equivalence of the three conditions over the positive integers and over the integers. `isCR_solInt_iff` is the integral criterion for all CR targets over the integers.

`schur` is the matrix of the forms $`x`$, $`y`$, $`x+y`$. In `schur_counterexample` the pairs form a C-set, but no number of rows is enough for all arrays with two columns. `debnath_question` answers Question 1.9 of Debnath in the negative for both readings, with the same three forms on three variables. The CR target there is the set of odd numbers.

## Other statements

* `exists_two_column_failure_pnat` and `exists_two_column_failure_int` give, for every matrix without a rational solution $`z`$ of $`Az=\mathbf1`$, one essential CR target for which no number of rows is enough with two columns.
* `exists_localized` is the lemma of Section 3. It holds for every real $`\theta`$ and every $`\eta\gt0`$. The function `distInt` is the distance to the nearest integer.
* `isCSet_solPNat` is the theorem of Hindman and Strauss that an image partition regular matrix pulls C-sets of positive integers back to C-sets.
* `imagePartitionRegular_schur` is Schur's theorem. `isCR_odd` and `solPNat_schur_odd` are the example with odd numbers.
* `double_example` and `solPNat_double_odd` are the example of doubling from the landing page.
* `regular_isCR`, `Regular.exists_ultrafilter_mem`, `isClosed_family` and `Regular.add` contain the facts from Section 1 about the ultrafilters all of whose members are CR, in every nonempty commutative semigroup.
* `isCR_incl` and `isEssentialCR_incl` pass from the positive integers to the integers. `isCR_image` says that surjective additive maps preserve CR sets.

## Differences from the written proof

The written proof cites the partition regularity of CR sets, the theorem of Hindman and Strauss, and the finite unions theorem. The formalization proves them.

* CR sets and J-sets are shown to be partition regular with the Hales–Jewett theorem from Mathlib.
* For the theorem of Hindman and Strauss, colorings by the logarithm order the rows of $`A`$ by the size of their outputs. Farkas' lemma over the rational numbers then gives, for each rank, a nonnegative input with output one on the rows of this rank and zero on the rows of larger rank. The inputs are combined with one J-set test for each rank.
* The finite unions theorem comes from an idempotent ultrafilter on finite sets in the module for [J-sets with prescribed differences](../../lean/Conjectures/JSetsPrescribedDifferences/Ultra.lean) and a compactness argument.
* The patterns in Section 3 are not limited to a number of elements depending on their weight. This limit is not needed.

The remark that the correction in Section 2 costs no extra rows has no separate Lean statement. The comments on the wording of the preprint and the literature search are outside the formalization.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
