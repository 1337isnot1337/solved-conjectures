# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3794) contributed the Lean formalization with Claude Opus 5.6. The written proofs are by OpenAI Codex and Cinna Davis.

The Lean development proves the main theorem and the four lemmas of the [density proof](PROOF.md), the [J-set counterexample](JSETS.md) and the results of the [note on translates](SIGN.md). No published theorem is assumed. The development includes a proof of the density Hales–Jewett theorem. It uses the matrix and J-set definitions from `EssentialCrMatrixPreimages`.

[Main Lean file](../../lean/Conjectures/HindmanStraussDensityJ.lean). The other files are in the folder with the same name. All names below are in the namespace `HindmanStraussDensityJ`.

## Definitions

* The positive integers are `ℕ+`. For a rational matrix $`A`$ with finitely many rows and columns, `solPNat A C` is the set $`S_A(C)`$ of the vectors of positive integers that $`A`$ maps to vectors with all entries in $`C`$.
* `upperBanachDensity U` is defined for a set $`U`$ of vectors of positive integers. It is the infimum over $`L`$ of the supremum of the proportions of $`U`$ in boxes with all sides at least $`L`$. `upperDensity C` is the case of one variable, and `upperDensity_eq` writes it with intervals.
* `Unital A` is condition (h): $`A`$ is image partition regular over the positive integers, and $`Az=\mathbf 1`$ for some integer vector $`z`$.
* `IsJSet` is the definition of a J-set by finite lists of sequences, for any commutative additive semigroup.
* `IsPiecewiseSyndetic C` says that finitely many translates of $`C`$ have a thick union.
* `PosShift L B` says that $`B-a`$ belongs to an idempotent ultrafilter all of whose members have the property $`L`$, for some positive integer or vector of positive integers $`a`$. `NegShift L B` says the same for $`a+B`$, and `IntShift L B` allows a translation by any integer vector.

## Main theorems

* `density_tfae`: three statements about a rational matrix $`A`$ are equivalent. The preimage of each set of positive upper Banach density has positive upper Banach density. The preimage of each such set is nonempty. Condition (h) holds.
* `jSet_counterexample`: the matrix `jMatrix` with the twelve rows of the written note satisfies condition (h), and for some J-set of positive integers its preimage is empty.
* `question_5_7`: the answer to both parts of the question. Condition (h) is equivalent to each of the two statements for positive upper Banach density. For one matrix with twelve rows and four columns condition (h) holds, but neither J-set statement does.

**Lean excerpt**

```lean
theorem density_tfae (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℕ+, 0 < upperDensity C → 0 < upperBanachDensity (solPNat A C),
     ∀ C : Set ℕ+, 0 < upperDensity C → (solPNat A C).Nonempty,
     Unital A]
```

## The lemmas of the density proof

* `lemma_one` and `lemma_two` are Lemmas 1 and 2, with the same thresholds. They also hold for tuples of length zero.
* `lemma_three` is Lemma 3. The limiting proportions are given by a translation invariant mean on the integer vectors that is concentrated on vectors with large entries.
* `lemma_four` is Lemma 4 for first entries matrices. It does not need the hypothesis that $`D`$ consists of multiples of $`gM(B)`$.
* `density_hales_jewett`: for each finite alphabet and each $`\delta\gt 0`$, every set of words of density at least $`\delta`$ contains a combinatorial line once the words are long enough.

## Translates

* `piecewiseSyndetic_tfae`: conditions (a), (e) and (h) are equivalent.
* `intShift_iff_posShift`: arbitrary integral shifts give exactly the positive convention.
* `posShift_isJSet_tfae` and `posShift_density_tfae`: for J-sets and for positive upper Banach density, condition (h) is equivalent to preservation under the positive convention. It is also equivalent to the existence of images under either convention. There is no condition on the rank.
* `negShift_counterexample`: the matrix with the rows $`x`$ and $`2x+y`$ has rank two and satisfies condition (h). One set $`C`$ satisfies the negative convention for J-sets and for positive upper Banach density, but its preimage does not satisfy the negative convention for any property.
* `negShift_isJSet_iff` and `negShift_density_iff`: for a matrix with nonnegative entries, preservation under the negative convention holds exactly if the matrix is image partition regular and $`At=\mathbf 1`$ for some vector $`t`$ of positive integers.
* `isDSet_solPNat`: an image partition regular matrix pulls members of idempotents with members of positive upper Banach density back to such members. The note cites this theorem, and it is proved here. The theorem for C-sets is `EssentialCrMatrixPreimages.isCSet_solPNat`, which is also proved in this library.

## Differences from the written proofs

* Averages over boxes and ultrafilter limits are replaced by invariant means. `exists_mean_of_le` and `le_of_mean` translate between means and upper Banach density.
* The proof of the main theorem does not pass to a first entries matrix. It uses the ranks of the rows of an image partition regular matrix, from `EssentialCrMatrixPreimages.ImagePartitionRegular.exists_layers`. The finite induction in `exists_stage` covers both this case and Lemma 4.
* `lowerDensity_U_pos` proves that the sets $`U_j`$ in the note on translates have positive lower density. The proofs of the main theorems use only positive upper Banach density.
* The lemma on differences between blocks is `Spaced.no_translate`, for every sequence of short and widely spaced blocks.

`upperBanachDensity_eq_cubes` proves that cubes may replace boxes in the definition of upper Banach density. Statements about which conditions appear in the published version of the comparison theorem are outside the formalization.
