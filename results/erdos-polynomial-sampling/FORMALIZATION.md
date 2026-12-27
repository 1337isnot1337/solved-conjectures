# Lean formalization: optimal sampling of polynomials with all zeros on the unit circle

This page records the Lean 4 formalization of the written result by OpenAI Codex and Cinna Davis. The written proof is [PROOF.md](PROOF.md). The sources are [ErdosPolynomialSampling.lean](../../lean/Conjectures/ErdosPolynomialSampling.lean), which imports the four modules [Basic](../../lean/Conjectures/ErdosPolynomialSampling/Basic.lean), [Design](../../lean/Conjectures/ErdosPolynomialSampling/Design.lean), [Norm](../../lean/Conjectures/ErdosPolynomialSampling/Norm.lean) and [Power](../../lean/Conjectures/ErdosPolynomialSampling/Power.lean). All names below are in the namespace `ErdosPolynomialSampling`. There is no `sorry`, custom axiom or native computation; the main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

`sharp_sampling_bound`: for every $`n\ge1`$, with $`N=n+1`$, some tuple of $`N`$ points of the unit circle has sampled minimum $`N\sin(\pi/(2N))`$, and every such tuple has a sampled minimum at most this, with equality exactly when its entries are distinct and have a common $`N`$th power of modulus one.

**Lean excerpt**

```lean
theorem sharp_sampling_bound :
    ∀ n : ℕ, 1 ≤ n →
      (∃ w : Fin (n + 1) → ℂ, IsUnitTuple w ∧ IsSamplingMinimum w (sharpValue n)) ∧
      ∀ w : Fin (n + 1) → ℂ, IsUnitTuple w →
        ∃ a : ℝ, IsSamplingMinimum w a ∧ a ≤ sharpValue n ∧
          (a = sharpValue n ↔ IsRegularDesign w)
```

`IsSamplingMinimum w a` says that $`a`$ is the least value, over tuples of $`n`$ unit zeros, of the greatest of $`\lvert P(w_j)\rvert`$. The definitions in this statement are copies of those in the [mission definitions file](../../integrations/prove2me/Definitions/Def_Prove2MeErdosPolynomialSampling.lean), so this theorem also proves the statement of the [mission goal](../../integrations/prove2me/missions/erdos-polynomial-sampling/goal.lean).

## Models

- Distinct samples are $`e^{it_j}`$ with `IsSorted t`: the angles increase strictly within one turn. Indices run from $`0`$ to $`n`$, and `nxt t j` is the next angle.
- `absW t j` is the product of the distances from sample $`j`$ to the other samples, which is $`\lvert W'(w_j)\rvert`$.
- `IsAdm n P`: $`P`$ is a product of $`n`$ factors $`z-z_k`$ with $`\lvert z_k\rvert=1`$.
- `OmitsGap t i P`: $`P`$ has one zero in every open gap except gap $`i`$, and no others.
- `IsMinimizer t lam P`: $`P`$ is admissible and minimizes the greatest of $`\lambda_j\lvert P(w_j)\rvert`$.
- `regT n t0` is the regular grid starting at $`t_0`$.
- `IsAbsNorm Φ`: a seminorm which is definite and does not depend on the signs of the coordinates. `dual Φ` is its dual norm.

## Coverage by section of the written proof

**Sections 1 to 3.**

- `theorem_two`: for distinct samples and positive weights, the minimum is $`1/\max h`$ and is attained; the minimizers are exactly the polynomials of formula (4) at maximizing $`s`$; each has all weighted moduli equal to the minimum and omits a gap; two minimizers omitting the same gap are equal.
- `exists_adm_zero`: if two samples coincide, some admissible polynomial vanishes at all of them.
- `regular_minimizers`: on a regular polygon with constant weights there is exactly one minimizer for each omitted gap, $`N`$ distinct polynomials in all.
- `sharp_sampling_bound`: the value and the equality case of Theorem 1. `regular_minimizers` gives the number of minimizers and their gaps.

**Section 4.**

- `formula_six`: `P0 n` of formula (6) is the minimizer on the grid $`t_j=(2j-n)\pi/N`$ omitting the last gap, the one through $`-1`$.
- `formula_six_rotations` and `minimizers_rotated_grid`: the lists of all minimizers on that grid and on every rotated grid.
- `stability`: inequality (7) and its equality case (regular samples and constant weights).

**Section 5.**

- `theorem_three`: formula (8), with attainment, and the description of the minimizers by pairs attaining the maximum.
- `concaveOn_log_B`: for $`n\ge1`$, $`\log B_{\Phi,\lambda}`$ is jointly concave in the positive gaps of sum $`2\pi`$ and the numbers $`\log\lambda_j`$. The angles are taken with $`t_0=0`$.

**Section 6.**

- `theorem_four`: for $`n\ge1`$, distinct samples and a cyclically invariant absolute norm, inequality (9) and its equality case.
- `symmetric_norm_design`: for unit weights, any tuple of unit samples (repetitions included) and a permutation invariant absolute norm, the minimum is at most $`N/M`$, with equality exactly for regular designs. Here $`M`$ is the maximum in (9).
- `topSum_isAbsNorm` and `topSum_perm`: the sum of the $`k`$ largest magnitudes, $`1\le k\le N`$, is such a norm.

**Section 7.**

- `formula_ten` ($`1\lt p\lt\infty`$) and `formula_ten_sup` ($`p=\infty`$): the sharp value (10) and the regular designs as the only maximizers. `regular_value` gives the attained minimum on a regular polygon for every cyclically invariant absolute norm.
- `S_max_of_pos`, `S_max_of_neg`, `S_const`: the comparison of $`S_q`$ according to the sign of $`\sigma`$ (`sig n q`), for all $`q\gt0`$.
- `S_even`: the constant $`N\binom{2r}{r}/4^r`$ for integers $`1\le r\lt N`$. `sharp_l2`: the value $`\sqrt{2N}`$ on the regular polygon.
- `lp_minimizers`: for $`1\lt p\lt\infty`$ the minimizers on a regular polygon are exactly the polynomials `Pθ` at maximizing angles.
- `Pθ_periodic` and `Pθ_injective`: maximizing angles give the same polynomial exactly when they agree modulo $`2\pi`$.
- `lp_minimizers_card`: if $`\sigma\ne0`$ there are exactly $`N`$ such polynomials. `lp_circle` and `lp_continuous`: if $`\sigma=0`$ every angle is maximizing and the coefficients depend continuously on it.
- `zeros_at_sample`: at the angle $`\theta=t_i`$, sample $`i`$ is a zero of `Pθ` and each of the gaps not adjacent to it contains a zero.
- `l1_minimizers`: for $`p=1`$ the value is $`N`$ and the minimizers are exactly the $`W(z)/(z-w_j)`$. `l2_minimizers`: for $`p=2`$ they are exactly $`z^n+c`$ with $`\lvert c\rvert=1`$.
- For $`p=\infty`$ the minimizers are those of `regular_minimizers` and `minimizers_rotated_grid`.

**Small cases.** `P0_two` gives $`z^2-z/2+1`$ for the cube roots of unity, and `two_samples` gives $`z\mp i`$ for the samples $`1,-1`$.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `sharp_l1_all`, `sharp_l2_all` | the unnormalized $`\ell^1`$ and $`\ell^2`$ sharp values over all samples |
| `minimizers_ncard` | every optimal configuration has exactly $`N`$ minimizers |
| `repeated_samples` | with coincident samples the minimizers are exactly the polynomials vanishing at all of them |
| `B_of_sorted` | the gap function does not depend on a rotation |
| `regular_isMax_iff`, `signed_sum_max` | the maxima on a regular polygon and the signed vector sum |
| `cube_root_example` | the cube root identity of the landing page |

## Not formalized

The historical and literature statements of the written result and its review are not formalized. The approach in Lean differs from the written proof in places, for example in using a real half-angle interpolant instead of the reflected polynomial; the statements proved are those listed above.
