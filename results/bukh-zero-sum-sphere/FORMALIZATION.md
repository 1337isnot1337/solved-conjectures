# Lean formalization of the bounds for zero-sum triples on the sphere

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3814) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The target is [Bukh's Problem 9](https://www.borisbukh.org/problems.html). The module proves the theorems of [the fixed-dimension note](PROOF.md) and [the frame argument](frames.md). No published result is assumed as a hypothesis.

[Lean source](../../lean/Conjectures/BukhZeroSumSphere.lean), with its parts in `lean/Conjectures/BukhZeroSumSphere/`.

## Definitions

- `ZeroSumFree A`, for a set `A` of points of the unit sphere of `EuclideanSpace ℝ (Fin d)`, says that $`x+y+z\ne0`$ for all $`x,y,z\in A`$. Repetition is allowed.
- `surf d` is Mathlib's surface measure `volume.toSphere` divided by its total mass.
- `maxDensity d` is the supremum of `(surf d).real A` over the measurable zero-sum-free sets `A`. This is $`m_d`$. By `le_maxDensity_of_nullMeasurableSet` the same bound holds for sets that are measurable up to a null set, so it makes no difference whether Borel or Lebesgue measurable sets are used.

## Final statements

**Lean excerpt**

```lean
theorem maxDensity_log_bound : ∃ C : ℝ, ∀ d : ℕ, 3 ≤ d →
    1 / 2 ≤ maxDensity d ∧ maxDensity d ≤ 1 / 2 + C * Real.log d ^ 4 / (d : ℝ) ^ 2

theorem maxDensity_table :
    (∀ d ≥ 3, maxDensity d < 5 / 8) ∧ (∀ d ≥ 5, maxDensity d < 23 / 40) ∧
    (∀ d ≥ 6, maxDensity d < 14 / 25) ∧ (∀ d ≥ 8, maxDensity d < 6 / 11) ∧
    (∀ d ≥ 10, maxDensity d < 8 / 15) ∧ (∀ d ≥ 12, maxDensity d < 10 / 19) ∧
    (∀ d ≥ 14, maxDensity d < 25 / 48) ∧ (∀ d ≥ 16, maxDensity d < 14 / 27) ∧
    ∀ d ≥ 24, maxDensity d < 31 / 60
```

- `maxDensity_log_bound` is the theorem of the frame argument. The constant does not depend on $`d`$.
- `maxDensity_table` contains the nine strict bounds of the fixed-dimension note, each for all larger dimensions as well. The passage to larger dimensions is `maxDensity_anti`.
- `maxDensity_lt_previous` compares the table with $`\lfloor(d+1)^2/2\rfloor/(d(d+1))`$ and $`\lfloor d^2/2\rfloor/(d(d-1))`$. For $`d=3`$ and $`5\le d\le29`$ the density is strictly below both. `maxDensity_5_lt` gives $`m_5\lt71/120`$. The attribution of these numbers to earlier papers is not part of the Lean statements.
- `half_le_maxDensity` is the lower bound from the open hemisphere, for $`d\ge1`$.

## Numbered formulas of the fixed-dimension note

- Formula (1) is `avg_score_nonpos`, for each point with both antipodes in the set, and `inner_both_sop_nonpos` for the inner product.
- Formula (2) is `spectral_inequality`. The hypothesis is that the eigenvalues in positive even degrees lie in $`[-a,b]`$ with $`a+b>0`$. The conclusion is stated for $`\beta>0`$.
- Formula (3) is `qev_rec`, for every inner product $`t`$.
- `energy_antitone` and `qev_sq_le` give the monotonicity of $`H_j`$ and the resulting bound for all later eigenvalues. `qev_two_half` and `qev_four_half` are the formulas for $`q_2`$ and $`q_4`$. The rational checks for the nine rows are `maxDensity_3` to `maxDensity_24`.

## Numbered formulas of the frame argument

- Formula (1) is `both_mul_score_add`.
- Formula (2) is `integral_ratio_nonpos`. A random isometry applied to a fixed unit vector and to the unit vectors perpendicular to it gives the random frame.
- Formula (3) is `integral_quotient`.
- Formula (4) is `qev_eq_integral`. The action of the averaging operator by this scalar is `sop_D`, and the moments are `integral_inner_pow` and `mom_even`.
- Formula (5) is the definition `resid` with the estimate `norm_resid_le`, which has the constant $`3/(n-1)^2`$ on the unit sphere of an $`n`$-dimensional space.
- Formula (6) is `lintegral_D_two_sq_le`, with the constant $`20e^{31}`$. It is stated for a lower Lebesgue integral, so that measurability of the squared norm in the frame is not needed. It assumes $`\log d\ge3`$ and $`1442(\log d)^4\le d-2`$.
- Formula (7) consists of `integral_inner_sop` and `integral_mean_sq`, with `mean_sq_le` for the comparison with $`B`$.
- Formula (8) is `integral_pow_degree_two`, with the bound $`15p\|Q\|_2`$ for all real $`p\ge1`$.
- Formula (9) consists of `weighted_abs` and `norm_D_two_le`, with the constant $`47`$. They hold for functions with values in $`[0,1]`$ and mean at least $`e^{-3L}`$, where $`L\ge1`$.
- `normalization_error` corresponds to the estimate at the end of the section on the normalization error, for $`L\ge1`$ and $`n-1\le e^L`$. Its additive error is $`1.6\cdot10^8L^4/(n-1)^2`$ in place of the written $`Cd^{-2}`$, which is enough for the theorem. `integral_score_le` combines everything for large $`d`$.

## Differences from the written proofs

- Degrees are defined without harmonic polynomials. `V E j` is the closed span in $`L^2`$ of the powers $`\langle a,x\rangle^i`$ with $`i\lt j`$, and `D j f` is the component of $`f`$ in `V E (j + 1)` orthogonal to `V E j`. The identification of these components with restrictions of homogeneous harmonic polynomials is not formalized, and the final statements do not need it. The Taylor expansion in the written notes is replaced by a direct computation for powers of linear functionals.
- The sets are only assumed measurable, so there is no reduction to compact sets.
- The separate bound $`Cd^{-2}`$ for the weighted measure of the set where $`\lvert W-s\rvert>s/2`$ is not formalized. A pointwise inequality (`ratio_pointwise`) with a second moment replaces it, and this gives the factor $`L^4`$ in `normalization_error`.
- The eigenvalues in degrees above a multiple of $`\log d`$ are bounded with the monotone quadratic form of the fixed-dimension note. The written argument uses an exponential moment. The degree cutoff is about $`30\log d`$.
- Formula (9) is derived from an exponential moment and not from formula (8) with Hölder's inequality.

The conjecture $`m_d=1/2`$ remains open and is not claimed.
