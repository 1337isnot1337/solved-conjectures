# Lean formalization of the matrix subring spectrum

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization with Claude Opus 5.6 in [#3870](https://github.com/1337isnot1337/solved-conjectures/pull/3870). The written proof was developed with OpenAI Codex in Cinna Davis’s project.

The [Lean source](../../lean/Conjectures/MauldinMatrixSubrings.lean) proves the theorem and the gap proposition of the [written proof](PROOF.md), conditional on the version of the Fourier decay theorem described below. The formalization is therefore partial.

## The assumed theorem

The hypothesis `ODSTheorem` is a version of [Theorem 1.5 of Orponen, de Saxcé and Shmerkin](https://arxiv.org/pdf/2309.03068v2#page=2) on the Fourier decay of multiplicative convolutions. The quantifiers cover at least two factors, exponents in $`(0,1]`$ with sum larger than one, measures on $`[-1,1]`$ whose regularised energies at scale $`\delta`$ are at most $`\delta^{-\varepsilon}`$, and frequencies between $`\delta^{-1}`$ and $`2\delta^{-1}`$ in absolute value.

The [notation on page 3](https://arxiv.org/pdf/2309.03068v2#page=3) fixes a normalized, radially decreasing kernel for the regularisation. The Lean statement asserts the theorem for some kernel $`P`$ satisfying `IsKernel`: smooth, nonnegative, even, nonincreasing on $`[0,\infty)`$, bounded below by a positive constant on $`[-1/2,1/2]`$, zero outside $`[-1,1]`$, and with integral one. The source writes the lower bound on $`[-1/2,1/2]`$ as 1. No smooth nonnegative kernel that vanishes outside $`[-1,1]`$ and has integral one can satisfy this, so Lean allows any positive constant. Such kernels exist by `exists_isKernel`.

No other result is assumed.

## Theorems that use the hypothesis

* `gap_theorem`: for every $`m`$, an analytic subring of $`\mathbb R^m`$ with coordinatewise operations and positive Hausdorff dimension has dimension at least one.
* `borel_spectrum`: the Hausdorff dimensions of Borel subrings of the real two-by-two matrices are exactly the numbers in $`[0,1]`$ together with 2, 3 and 4.
* `borel_spectrum_unital`: the same for Borel subrings that contain the identity matrix.
* `analytic_spectrum` and `analytic_spectrum_unital`: the same for analytic subrings, without and with the identity.
* `mauldin_problem_4_6`: Problem 4.6 as posed. For $`\alpha\gt1`$ there is a Borel subring of dimension $`\alpha`$ if and only if $`\alpha`$ is 2, 3 or 4.

**Lean excerpt**

```lean
theorem borel_spectrum (hODS : ODSTheorem) :
    {t : ℝ≥0∞ | ∃ A : NonUnitalSubring Mat, MeasurableSet (A : Set Mat) ∧ matDim (A : Set Mat) = t} =
      ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4}
```

## Results that do not use `ODSTheorem`

* `exists_subring_of_mem_spec`: every number in $`[0,1]`$ and each of 2, 3 and 4 is the dimension of a Borel matrix ring containing the identity. The rings are those of the written proof.
* `borel_spectrum_above_two`: the dimensions above two of Borel subrings are exactly 3 and 4. The assumed theorem is needed only to exclude dimensions strictly between one and two, and for `gap_theorem`.
* `erdos_volkmann`: for every $`s\in[0,1]`$ the real line has a Borel additive subgroup of dimension $`s`$.
* `edgar_miller_real` and `edgar_miller_complex`: if some finite power of an analytic subring of $`\mathbb R`$ has positive dimension, the ring is $`\mathbb R`$. Over $`\mathbb C`$ it is $`\mathbb R`$ or $`\mathbb C`$.
* `exists_frostman_ball`: Frostman's lemma for analytic sets in finite-dimensional spaces, with a compactly supported measure.
* `dimH_cyl`: the product of a nonempty analytic set in $`\mathbb R^n`$ with a line has dimension one more than the set.

## Definitions

* `Mat` is the ring of real two-by-two matrices. Subrings are Mathlib's `Subring` (with identity) and `NonUnitalSubring` (identity not required). Borel and analytic sets are Mathlib's `MeasurableSet` and `AnalyticSet` for the usual topology.
* `matDim` is Mathlib's Hausdorff dimension `dimH` for the Euclidean metric on the four entries. The theorem `matDim_eq` shows that any injective linear map to a normed space gives the same value, so the choice of norm does not matter.
* Dimensions are elements of `ℝ≥0∞`. In `gap_theorem` the space $`\mathbb R^m`$ carries the maximum norm.

## Differences from the written proof

The proof of the gap proposition follows the same plan with a discrete choice of scales. For each resolution and each sample it selects one coordinate and two dyadic levels from a finite list. Integer combinations of these two levels reach all the frequencies needed. This replaces the compact space of limiting profiles and its finite subcover. The matrix argument follows Section 2 of the written proof.
