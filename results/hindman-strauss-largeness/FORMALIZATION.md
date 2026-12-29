# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3832) contributed the Lean formalization with Claude Opus 5.6. The written proofs are by OpenAI Codex and Cinna Davis.

The Lean development proves the theorem of the [proof for D-sets and quasi-central sets](PROOF.md) and the theorem of the [proof for strongly central sets](STRONG.md). No published theorem is assumed. The density Hales–Jewett theorem, which the first proof cites, is proved in this repository as [`HindmanStraussDensityJ.density_hales_jewett`](../../lean/Conjectures/HindmanStraussDensityJ/DensityHalesJewett.lean).

[Main Lean file](../../lean/Conjectures/HindmanStraussLargeness.lean). The other files are in the folder with the same name. All names below are in the namespace `HindmanStraussLargeness`, unless another one is given.

## Definitions

* The positive integers are `ℕ+`. For a rational matrix $`A`$ with finitely many rows and columns, `solPNat A C` is the set $`S_A(C)`$ of the vectors of positive integers that $`A`$ maps to vectors with all entries in $`C`$.
* `ImagePartitionRegular A` says that for every finite coloring of the positive integers some set $`S_A(C)`$ with $`C`$ a color class is nonempty.
* Ultrafilters are added as in Mathlib: $`B`$ belongs to $`p+q`$ if the set of all $`s`$ with $`\{t:s+t\in B\}\in q`$ belongs to $`p`$.
* `IsLeftIdeal`, `IsMinimalLeftIdeal` and `smallestIdeal` are left ideals, minimal left ideals and the union $`K`$ of the minimal left ideals.
* `IsDSet` and `IsDSetNat` say that a set of vectors or of integers belongs to an idempotent ultrafilter all of whose members have positive upper Banach density. The density is computed with boxes whose sides are all long.
* `IsQuasiCentral C` says that $`C`$ belongs to an idempotent ultrafilter in the closure of $`K`$. `isQuasiCentral_iff` gives the equivalent form with an idempotent all of whose members are piecewise syndetic.
* `IsStronglyCentral C` says that every minimal left ideal contains an idempotent ultrafilter that has $`C`$ as a member. `isStronglyCentral_iff` proves that all left ideals may be used instead.
* `IsPiecewiseSyndetic C` says that finitely many translates of $`C`$ have a thick union. `isPiecewiseSyndetic_iff_boxes` gives the form with large cubes, and `isPiecewiseSyndetic_iff` the form with $`K`$.

## Main theorems

* `largeness_tfae`: a rational matrix is image partition regular exactly if the preimage of each D-set is a D-set, and exactly if the preimage of each quasi-central set is quasi-central. There is no condition on the rank.
* `strongly_central_iff`: the preimage of each strongly central set is strongly central exactly if all entries are nonnegative and the distinct rows are linearly independent over the rational numbers.
* `pairs_quasiCentral`: for a quasi-central set $`C`$ the pairs $`(x,y)`$ with $`x`$, $`y`$ and $`x+y`$ in $`C`$ form a quasi-central set. This is the affirmative answer to Question 4.11. `pairs_dSet` is the same statement for D-sets.
* `pairs_not_stronglyCentral`: for some strongly central set $`C`$ these pairs do not form a strongly central set.
* `odd_example`: the odd numbers are piecewise syndetic and have positive upper Banach density, but no $`x`$, $`y`$ and $`x+y`$ are all odd. So `pairs_dSet` and `pairs_quasiCentral` need an idempotent.

**Lean excerpt**

```lean
theorem largeness_tfae (A : Matrix ι κ ℚ) : List.TFAE
    [ImagePartitionRegular A,
     ∀ C : Set ℕ+, IsDSetNat C → IsDSet (solPNat A C),
     ∀ C : Set ℕ+, IsQuasiCentral C → IsQuasiCentral (solPNat A C)]

theorem strongly_central_iff (A : Matrix ι κ ℚ) :
    (∀ C : Set ℕ+, IsStronglyCentral C → IsStronglyCentral (solPNat A C)) ↔
      (∀ i j, 0 ≤ A i j) ∧ LinearIndependent ℚ ((↑) : Set.range A → κ → ℚ)
```

## Displayed assertions of the proof for D-sets and quasi-central sets

* `smallestIdeal_subsemigroup` is formula (1), for every compact Hausdorff additive semigroup with continuous right translations.
* `map_form_mem` is formula (2), for integral forms that are positive at some vector with nonnegative entries.
* `firstEntries_density` and `firstEntries_quasi` are assertion (3) for first entries matrices. An idempotent whose members have positive upper Banach density, or one in the closure of $`K`$, is the common image under all rows of an idempotent of the same kind.
* `mem_closure_smallestIdeal` describes the closure of $`K`$ by piecewise syndetic members, and `closure_smallestIdeal_add` shows that it is closed under addition. `density_of_piecewiseSyndetic` proves that piecewise syndetic sets have positive upper Banach density.
* `common_return` is the step with the Hales–Jewett theorem, formula (7).

## Steps of the proof for strongly central sets

* `exists_side_idempotent`: every minimal left ideal contains an idempotent on each side of zero under an irrational rotation.
* `mem_iff_of_sparse`: if $`H`$ satisfies `SparseChanges`, the answer to $`H\in p`$ is constant on each minimal left ideal. `sparseChanges_of_distances` proves this condition when the distances between successive changes of $`H`$ tend to infinity.
* `isStronglyCentral_signed`: the set in formula (1) of that proof is strongly central.
* `nonneg_of_strong`, `row_ne_zero_of_strong` and `exists_failure` give the necessity of the two conditions.
* `IsStronglyCentral.dilate` and `isStronglyCentral_solPNat` give the sufficiency.

## Differences from the written proofs

* The proof of `largeness_tfae` does not pass to a first entries matrix, so the theorem of Hindman, Leader and Strauss on such matrices is not needed. It uses ranks of the rows of an image partition regular matrix, from `EssentialCrMatrixPreimages.ImagePartitionRegular.exists_layers`. First entries matrices have such ranks as well, which gives assertion (3).
* The implication for D-sets is `HindmanStraussDensityJ.isDSet_solPNat`. Its proof replaces the limiting proportions on intervals by invariant means.
* The last step for quasi-central sets does not use the smallest ideal of a finite product. `exists_lift` directly finds a point of the smallest ideal with the prescribed images.
* In the sufficiency proof the auxiliary ultrafilter on integer vectors is not formed. The sum with $`q`$ is defined as an ultrafilter on the vectors of positive integers.

Statements about what the cited papers prove or ask are outside the formalization.
