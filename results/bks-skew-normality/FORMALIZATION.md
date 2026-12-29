# Lean formalization of the Gaussian criterion for skew tableaux

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3813) contributed the Lean formalization with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/BksSkewNormality.lean) proves the criterion of [PROOF.md](PROOF.md), which is Conjecture 8.6 of Billey, Konvalinka and Swanson, and the boundary limit. No theorem is assumed: the results that the written proof cites (Greene's theorem, the tableau correspondence, the skew Schur expansion, the hook formula for the major index, and the two limit theorems for straight shapes) are proved in the submodules in the form needed.

## Final theorems

All names are in the namespace `BksSkewNormality`.

- `normal_iff`. Let a sequence of skew diagrams have positive standard deviation from some index on. The distribution function of the standardized major index converges at every real point to that of the standard normal law if and only if the number of cells outside a longest row or column tends to infinity.
- `boundary`. Let the number of cells tend to infinity, and let the number of cells outside a longest row or column be equal to a fixed $`m\ge1`$ from some index on. The distribution functions converge at every point to that of `unif m`, the law of

```math
\frac{U_1+\cdots+U_m-m/2}{\sqrt{m/12}}
```

for independent uniform variables on $`[0,1]`$. The theorem `unif_standard` shows that this law has mean zero and variance one.

**Lean excerpt**

```lean
theorem normal_iff (s : ℕ → Diagram) (hs : ∀ n, skew (s n)) (hv : ∀ᶠ n in atTop, 0 < sd (s n)) :
    (∀ x : ℝ, Tendsto (fun n => cdf (s n) x) atTop
      (𝓝 (∫ t in Set.Iic x, Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi)))) ↔
        Tendsto (fun n => (s n).card - longest (s n)) atTop atTop
```

## Definitions

The [definitions](../../lean/Conjectures/BksSkewNormality/Defs.lean) are finite and explicit. A diagram is a finite set of pairs (row, column), with rows numbered from the top. It is skew when it contains every cell between two of its cells in the componentwise order. This allows any number of components in any position, and empty rows and columns. A standard tableau is a bijection from positions to cells whose labels increase to the right and downwards. The major index adds the labels $`i`$ for which $`i+1`$ is in a strictly lower row. The mean `avg`, the standard deviation `sd` and the distribution function `cdf` are averages over all standard tableaux of the diagram. The number `longest` is the largest number of cells in one row or column. By `skew_iff_sdiff` the skew diagrams in this sense are exactly the differences of two straight diagrams, and `longest_eq_arm_leg` compares `longest` with the arm and leg in the source.

## The supporting notes

From [MIXTURE.md](MIXTURE.md):

- `coupling` and `card_shape` give the random straight shape `V`: given $`V=\nu`$, the descent pattern is that of a uniform standard tableau of shape $`\nu`$, and the number of tableaux with this shape is the multiplicity times the number of tableaux of $`\nu`$. `exists_col` and `Col.card_le` are Greene's theorem for its first $`k`$ rows.
- `schur_expansion` identifies the multiplicities with the coefficients of the skew Schur polynomial, in any number of variables. `mult_tr` is the transpose law.
- `first_row` and `choose_bound` are estimate (1).
- `variance_content` is inequality (2). `Prof.mean_content` contains the two trace formulas (3).

From [LINES.md](LINES.md):

- `rowTop_le` is the lower bound for the first $`k`$ rows of the random shape, and `lines_rows` is the $`o(n)`$ upper bound (1), uniform over all skew diagrams of large size.
- `colTop_le` and `lines_cols` are the statements for columns.

From [PROOF.md](PROOF.md):

- `straight.small` gives the mean and variance formulas (1), and `sd_mix` with `var_mean_le_sharp` gives (2).
- `dominant` is the estimate (3) for a dominant row (columns follow by transposition), and `straight.D12_row` is (4).
- `concentration` puts the two regimes together: the conditional variance is close to the variance in mean, and the variance of the conditional mean is negligible, once enough cells lie outside a longest line.

## Differences from the written proof

- Weak convergence is stated through distribution functions at every point. Both limit laws are continuous, so this is convergence in distribution. The proof uses characteristic functions and Lévy's theorem from Mathlib.
- The relaxation cost (2) in LINES.md is not stated as $`\exp(o(n))`$. The theorem `separate` bounds it explicitly, `bad_count` bounds the exceptional tableaux in the relaxed model, and `lines_core` combines them to give (1). The only consequence of Naruse's formula that is used, the hook lower bound for skew diagrams, is proved as `hook_bound` by the hook walk.
- The variance scale is the variance itself. The explicit scale in the regime without a dominant line is not stated as a separate asymptotic formula.
- The trace formulas (3) in MIXTURE.md come from averages over descent patterns, without characters of the symmetric group. The intermediate formula (4) there is not stated separately.

The finite checks in [check_skew.py](check_skew.py) are not part of the Lean proof.

## Attribution

The hook formula for the major index of straight shapes and the estimate near zero, in the submodules `Hook` and `SmallArc`, are adapted from the [uniform bound proof](../../integrations/mission-proofs/uniform_bound.lean) by Jaaaayden, under the Apache License 2.0.
