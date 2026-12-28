# Lean formalization of the exact order for distinct set sizes

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3664) with Claude Opus 5.6.

Theorems 1 and 2 of the [written proof](PROOF.md) are proved in Lean, with no assumed results. The final statements are in [DistinctSizeFractionalFamilies.lean](../../lean/Conjectures/DistinctSizeFractionalFamilies.lean), in the namespace `DistinctSizeFractionalFamilies`.

## Definitions

- `IsClosedIntersecting θ r F`: for every subfamily `S` of the finite family `F` with $`2\le \lvert S\rvert\le r`$, the common intersection of the members of `S` has size $`\theta\lvert A\rvert`$ for some `A` in `S`. The number `θ` is rational and the equation is an equation of rational numbers.
- `DistinctSizes F`: two members of `F` with the same size are equal.
- `IsExceptional θ F A`: $`\lvert A\cap B\rvert=\theta\lvert B\rvert`$ for every member `B` other than `A` with $`\lvert B\rvert\ge\lvert A\rvert`$.
- `maxFamily r θ n`: the largest number of members of an `r`-closed `θ`-intersecting family of subsets of `Fin n` with distinct sizes. This is $`f_{r,\theta}(n)`$. The lemmas `le_maxFamily` and `maxFamily_attained` show that it is the maximum.

## Main theorems

**Theorem 1** is `maxFamily_bounds`. For every rational $`\theta`$ with $`0\lt\theta\lt 1`$ there are $`c,C\gt 0`$ and $`n_0`$ such that both bounds hold for all $`r\ge 3`$ and all $`n\ge n_0`$. The constants are chosen before $`r`$.

**Lean excerpt**

```lean
theorem maxFamily_bounds {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ r ≥ 3, ∀ n ≥ n₀,
      c * √(n * Real.log (Real.log n)) ≤ maxFamily r θ n ∧
      (maxFamily r θ n : ℝ) ≤ C * √(n * Real.log (Real.log n))
```

- `exists_family_closed_for_all`: for all large $`n`$ one family of subsets of `Fin n` with distinct sizes is `r`-closed for every `r` and has at least $`c\sqrt{n\log\log n}`$ members.
- `maxFamily_isTheta`: the same order in Mathlib's `=Θ[atTop]` notation, for fixed $`r\ge 3`$.
- `not_isBigO_sqrt`: for $`r\ge 3`$ the maximum is not $`O(\sqrt n)`$, so the answer to Question 4.4 is no.
- `isLittleO_id`: for $`r\ge 3`$ the maximum is $`o(n)`$, so the answer to Question 4.5 is yes.

**Theorem 2** is `exceptional_card_le`.

**Lean excerpt**

```lean
theorem exceptional_card_le {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) (n : ℕ)
    (F : Finset (Finset (Fin n))) (hd : DistinctSizes F) (hex : ∀ A ∈ F, IsExceptional θ F A) :
    (F.card : ℝ) ≤ 2 * √(3 * (1 - θ) * n / θ) + 1
```

There is no separate hypothesis that the family is $`\theta`$-intersecting, because the hypothesis on exceptional members implies it when the sizes are distinct.

## Where the steps are

| Written proof | Lean module | Main lemmas |
| --- | --- | --- |
| Section 2 | [Exceptional](../../lean/Conjectures/DistinctSizeFractionalFamilies/Exceptional.lean) | `exceptional_core`, `exceptional_family_bound` |
| Section 3, Lemma 1 | [Petals](../../lean/Conjectures/DistinctSizeFractionalFamilies/Petals.lean) | `exists_core`, `exists_petals`, `exists_petalSystem` |
| Section 4, Lemmas 2 and 3 | [Growth](../../lean/Conjectures/DistinctSizeFractionalFamilies/Growth.lean) | `growth`, `psi_step` |
| Section 4, Lemma 4 and the upper bound | [UpperBound](../../lean/Conjectures/DistinctSizeFractionalFamilies/UpperBound.lean) | `potential_gain`, `sum_later_le`, `upper_bound_explicit` |
| Section 5, Lemma 5 | [Tower](../../lean/Conjectures/DistinctSizeFractionalFamilies/Tower.lean) | `Tower`, `Tower.next`, `exists_tower` |
| Section 6.1 | [Sizes](../../lean/Conjectures/DistinctSizeFractionalFamilies/Sizes.lean) | `del_le`, `dd_le` |
| Section 6.2 | [Block](../../lean/Conjectures/DistinctSizeFractionalFamilies/Block.lean) | `wt_spec`, `mult_pair`, `inc_of_inc`, `mult_single` |
| Sections 6.3 and 6.4 | [Realize](../../lean/Conjectures/DistinctSizeFractionalFamilies/Realize.lean), [Blocks](../../lean/Conjectures/DistinctSizeFractionalFamilies/Blocks.lean) | `realize`, `allSize_injective`, `tower_family` |
| Section 6.5 | [LowerBound](../../lean/Conjectures/DistinctSizeFractionalFamilies/LowerBound.lean) | `size_bound`, `exists_height`, `lower_bound` |

## Differences from the written proof

- The potential function is $`\psi(z)=22\ln(1+\ln z)`$, with natural logarithms, in place of $`2\log_{10/9}(1+\log_2z)`$. So the explicit bound `upper_bound_explicit` has the form of the last display of Section 4 with this $`\psi`$.
- In Lemma 2 the number $`M`$ is a non-negative integer. This is enough because the median used in Lemma 4 is an integer.
- Lemma 4 is proved by induction on a threshold for the later indices, not on the sets of a laminar family. The inequality (4.2) for each step is the same.
- Levels of a tower are numbered from 0. A node of level $`k`$ is a pair of $`k`$ and an element of one set of size $`H`$.
- Divisibility of the numbers $`G_k`$ is proved in `exists_tower`, but the construction uses rounded-down quotients and does not need it.
- The constant in (6.4) is $`5g+4g^2+1+a(2+4g)`$, where $`\theta=a/(a+g)`$ in lowest terms. The height is $`\lfloor w/D\rfloor`$, where $`w=\lfloor\log_2\lfloor\log_2n\rfloor\rfloor`$ and $`D`$ depends only on $`\theta`$, in place of $`\lfloor\frac12\log_2\log_2n\rfloor`$.

## Not covered

The remarks in Section 7 and the finite checks in `check_construction.py` are not formalized. Theorem 2 assumes distinct sizes, as in the written statement. For families whose members are all exceptional in the sense of the paper this holds automatically (`distinctSizes_of_tor_eq_empty`), and `card_le_of_tor_eq_empty` gives the bound without that assumption. Nothing is claimed for $`r=2`$ apart from Theorem 2.
