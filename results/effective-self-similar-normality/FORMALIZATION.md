# Lean formalization of the discrepancy rate for self-similar measures

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3838) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

Every numbered statement of [PROOF.md](PROOF.md), [AVERAGES.md](AVERAGES.md), [WALK.md](WALK.md) and [LATTICE.md](LATTICE.md) is proved in Lean 4 with Mathlib, together with the example in [README.md](README.md). No published theorem is assumed. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The main module is [EffectiveSelfSimilarNormality.lean](../../lean/Conjectures/EffectiveSelfSimilarNormality.lean), and all names below are in the namespace `EffectiveSelfSimilarNormality`. Codes, stopping rules and the coding map come from the package of [PisotRajchmanNormality.lean](../../lean/Conjectures/PisotRajchmanNormality.lean).

## What the definitions model

- `IsSelfSimilar μ p r t`: $`\mu`$ is a Borel probability on the real line and is the invariant law of the maps $`x\mapsto r_jx+t_j`$ with weights $`p_j`$. The weights are positive with sum one, and $`0\lt|r_j|\lt1`$. The library proves that this is the same as being the law of the coded point (`IsSelfSimilar.map_pt`, `isSelfSimilar_map_pt`). No separation condition is imposed.
- `NullSingletonClass μ`: points have measure zero, so $`\mu`$ has no atoms.
- `IntervalMass μ σ`: for some constant $`C`$ every compact interval $`[x,y]`$ has mass at most $`C(y-x)^\sigma`$.
- `Incommensurable r b`: some $`\log|r_j|/\log b`$ is irrational.
- `NotPower B`: $`B`$ is not of the form $`c^k`$ with $`k\ge2`$. Every integer $`b\ge2`$ is $`B^v`$ with such a $`B\ge2`$ and $`v\ge1`$ (`exists_notPower`). The numbers $`a_j=-\log_B|r_j|`$ are `lens B r j`, and `nrm` is the distance to the nearest integer.
- `rate c₀ σ B (lens B r) N`: the rate function $`Q_b(N)`$ of formula (2) in AVERAGES.md. It is a natural number, and `qStar` is the least denominator in that formula.
- `disc y N`: the supremum of the error over all boxes $`\prod_i[a_i,b_i)`$ with $`0\le a_i\le b_i\le1`$, for the fractional parts of $`y_1,\ldots,y_N`$. The one-dimensional form over intervals is `disc₁`.
- `HolderC1 α f S`: $`f`$ is differentiable on an open set containing $`S`$, and its derivative is Hölder continuous there with exponent $`\alpha`$. It is used with $`S`$ the topological support of $`\mu`$.
- `PowerCondition r B`: condition (3) of PROOF.md. For some $`D>0`$ and all sufficiently large $`q`$ some $`\|qa_j\|`$ is at least $`\exp(-q^D)`$.

## Main theorems

In every statement "for almost every $`x`$" refers to $`\mu`$. The constant $`C`$ may depend on $`x`$, and the bound holds for all $`N`$ beyond a point that may also depend on $`x`$.

**`discrepancy_rate`** (bound (1), and the answer to Problem 4.1). Let $`\mu`$ be self-similar without atoms, let $`0\lt\sigma\le1`$ satisfy `IntervalMass μ σ`, and let the integer $`b\ge2`$ satisfy `Incommensurable r b`. Then for almost every $`x`$ the discrepancy of $`(b^nx)`$ modulo one is at most $`C(\log\log N)^{-\sigma/8}`$.

**Lean excerpt**

```lean
theorem discrepancy_rate (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {b : ℕ} (hb : 2 ≤ b)
    (hr : Incommensurable r b) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ C * Real.log (Real.log N) ^ (-(σ / 8))
```

**`exists_intervalMass`** proves that an exponent $`\sigma`$ always exists. **`exists_discrepancy_rate`** combines the two: one $`\kappa>0`$ gives the rate $`(\log\log N)^{-\kappa}`$ for all bases that satisfy the hypothesis. The null set may depend on the base.

**`discrepancy_rate_Q`** is the sharper bound $`CQ_b(N)^{-\sigma/8}`$, for every sufficiently small $`c_0>0`$.

**`joint_discrepancy`** (bound (2)). Let $`b_i=B_i^{v_i}`$ be finitely many distinct bases, each satisfying the hypothesis. Let $`f_i`$ be of class $`C^{1,\alpha_i}`$ near the support with $`\alpha_i>0`$, and let $`f_i'\ne0`$ almost everywhere. For every sufficiently small $`c_0>0`$ and almost every $`x`$, the discrepancy of the points $`(b_i^nf_i(x))_i`$ is at most $`CQ(N)^{-\sigma/8}`$, where $`Q(N)=\min_iQ_{b_i}(N)`$. The version **`joint_discrepancy_loglog`** has the rate $`(\log\log N)^{-\sigma/8}`$.

**`joint_discrepancy_power`** and **`discrepancy_power`** (power saving). If `PowerCondition r (B i)` holds for every base, there is one $`\delta>0`$ such that for almost every $`x`$ the discrepancy is at most $`CN^{-\delta}`$. A polynomial lower bound implies the condition (`powerCondition_of_polynomial`).

**`continuous_error_le`** (estimate (4)). For a continuous function $`f`$ on the circle with values in a Banach space, any points $`y_n`$, and all $`N,k\ge1`$, the average over $`n=0,\ldots,N-1`$ differs from the integral by at most

```math
2\omega_f(1/k)+k\|f\|_\infty D_N+2\|f\|_\infty/N .
```

**`continuous_rate`** takes $`k=\max(1,\lfloor Q^{\sigma/16}\rfloor)`$ with $`Q=Q_b(N)`$, and bounds the error by $`2\omega_f(1/k)+C\|f\|_\infty Q^{-\sigma/16}`$. The null set, $`C`$ and the range of $`N`$ are the same for all $`f`$ with values in a fixed Banach space. **`continuous_rate_loglog`** is the same bound with $`Q=\log\log N`$, for every integer base $`b\ge2`$ that satisfies the hypothesis.

**`koksma`** and **`bounded_variation_rate`**. In dimension one, the error for a function of bounded variation on $`[0,1]`$ is at most its variation times $`D_N`$. For the samples $`n=0,\ldots,N-1`$ of the orbit it is at most the variation times $`CQ_b(N)^{-\sigma/8}`$, uniformly in the function.

**`no_uniform_rate`**. For every orbit $`(b^nx)`$ and every positive sequence $`\rho_N\to0`$ there is a continuous real function on the circle whose error is not $`O(\rho_N)`$. The proof uses `norm_errorFunctional`: the error functional on continuous real functions has norm exactly two for every $`N\ge1`$. The general form for arbitrary points is `exists_not_isBigO`.

**`example_power_rate`**. For the maps $`x\mapsto2x/3`$ and $`x\mapsto1-x/2`$ with probabilities $`9/10`$ and $`1/10`$, some $`\delta>0`$ satisfies the following. For almost every $`x`$ the discrepancy of the pairs $`(2^nx,4^nx)`$ over axis-parallel rectangles is at most $`CN^{-\delta}`$. The invariant probability exists by `exists_example`.

## The supporting files

| Written statement | Lean theorem | Source |
| --- | --- | --- |
| AVERAGES (1), interval estimate | `exists_intervalMass` | [Interval](../../lean/Conjectures/EffectiveSelfSimilarNormality/Interval.lean) |
| AVERAGES, Proposition and (3) | `exponential_sum_bound` | [Joint](../../lean/Conjectures/EffectiveSelfSimilarNormality/Joint.lean), [Sums](../../lean/Conjectures/EffectiveSelfSimilarNormality/Sums.lean) |
| AVERAGES (4) and (5) | `exists_averages`, `code_azuma` | [Averages](../../lean/Conjectures/EffectiveSelfSimilarNormality/Averages.lean), [Azuma](../../lean/Conjectures/EffectiveSelfSimilarNormality/Azuma.lean) |
| AVERAGES (6) | `ae_condAvg_sub` | [Conditional](../../lean/Conjectures/EffectiveSelfSimilarNormality/Conditional.lean) |
| AVERAGES (7) | `norm_condAvg_le_ft`, `orbitPhase_linear` | [Orbit](../../lean/Conjectures/EffectiveSelfSimilarNormality/Orbit.lean) |
| WALK (2) | `exists_energy`, `exists_unit_sup` | [Energy](../../lean/Conjectures/EffectiveSelfSimilarNormality/Energy.lean), [Transfer](../../lean/Conjectures/EffectiveSelfSimilarNormality/Transfer.lean) |
| WALK (6) | `exists_concentration` | [Spread](../../lean/Conjectures/EffectiveSelfSimilarNormality/Spread.lean) |
| WALK, Lemma and (4) | `walk_lemma_one`, `walk_lemma_two` | [WalkScale](../../lean/Conjectures/EffectiveSelfSimilarNormality/WalkScale.lean) |
| LATTICE, Lemma and (1) | `lattice_decay`, `lattice_decay_of_no_common_fixedPoint` | [Lattice](../../lean/Conjectures/EffectiveSelfSimilarNormality/Lattice.lean) |
| LATTICE (2) and (3) | `norm_ft_le_two`, `norm_ft_le_sum` | [Freeze](../../lean/Conjectures/EffectiveSelfSimilarNormality/Freeze.lean) |
| LATTICE (4) | `exists_good_level` | [Radical](../../lean/Conjectures/EffectiveSelfSimilarNormality/Radical.lean) |
| LATTICE (5) and section 4 | `visit_step`, `visits` | [Visit](../../lean/Conjectures/EffectiveSelfSimilarNormality/Visit.lean) |
| Exponential sums to discrepancy | `disc_le_of_sums` | [Discrepancy](../../lean/Conjectures/EffectiveSelfSimilarNormality/Discrepancy.lean) |

In `exponential_sum_bound` the base with index $`i_0`$ satisfies the hypothesis and is larger than the other bases with nonzero coefficients. The other functions only need to be Lipschitz on the support. The coefficients may be as large as $`Q^{1/2}`$, which includes the written range $`Q^{1/8}`$.

## Where the Lean proof differs from the written one

- The written walk has an additional identity map. The Lean proof uses the maps $`F_i`$ and $`F_i\circ F_j`$ with weights $`w_i/2`$ and $`w_iw_j/2`$. This system has the same invariant law, all its maps are contractions, and two of its letters differ in length by any given $`a_j`$. The walk lemmas are stated for a hypothesis `Table` that covers both systems (`table_still` is the written one).
- The sum over $`z`$ in WALK (3) is replaced by `perio`, a sum over the first $`A`$ nonnegative numbers congruent to $`u`$ modulo one, for a natural number $`A`$.
- The written proof cites the Erdős–Turán–Koksma inequality. The Lean proof shows a weaker form, with $`H^{-1/3}`$ in place of $`H^{-1}`$, from a Fejér kernel majorant. The larger coefficient range compensates for the loss, so the final exponents are the written ones.
- The first case of the walk lemma uses a bound for the mass of short arcs in place of the Erdős–Turán inequality. The number of letters read before a given time is bounded by the shortest length, so the strong law of large numbers is not needed.
- `lattice_decay` does not need the assumption $`q\le\log H`$. Its hypothesis names two maps with different fixed points. `lattice_decay_of_no_common_fixedPoint` has the written hypothesis that the maps have no common fixed point.

## Not covered

The comparison with earlier work in [SOURCES.md](SOURCES.md) is not a mathematical statement of this package and is not formalized. The bounds are stated for all sufficiently large $`N`$, as in the written proof, and nothing is claimed about optimality.
