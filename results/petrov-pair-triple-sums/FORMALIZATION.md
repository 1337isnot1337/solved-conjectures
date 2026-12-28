# Lean formalization: distinct pair sums and triple sums

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3498) with Claude Sonnet 5.6.

This covers the theorems of the written proof (`PROOF.md`), of the sharp asymptotic ratio (`ASYMPTOTIC.md`) and of the estimate for higher orders (`UNIFORM.md`). Everything is in the namespace `PetrovPairTripleSums`.

## Definitions

`S k A` is the finite set of sums of the `k`-element subsets of a finite set of integers `A`, and `W k A` is its size. `minRatio k n` is the infimum of $`W_{k+1}(A)/W_k(A)`$ over all sets of $`n`$ integers; `exists_minRatio` proves that some set attains it.

## Pair sums and triple sums

[Lean source](../../lean/Conjectures/PetrovPairTripleSums/Main.lean)

**Lean excerpt**

```lean
theorem two_le_three (A : Finset ℤ) (hA : 6 ≤ A.card) : W 2 A ≤ W 3 A

theorem eq_iff (A : Finset ℤ) (hA : 6 ≤ A.card) :
    W 2 A = W 3 A ↔ ∃ c i j : ℤ, 0 < i ∧ 0 < j ∧ A = (family i j).image (c + ·)

theorem two_lt_three (A : Finset ℤ) (hA : 7 ≤ A.card) : W 2 A < W 3 A

theorem family_counts {i j : ℤ} (hi : 0 < i) (hj : 0 < j) :
    W 2 (family i j) = (if i = j then 11 else 13) ∧
      W 3 (family i j) = (if i = j then 11 else 13)
```

Here `family i j` is $`\{0,i,i+j,3i+j,3i+2j,4i+2j\}`$.

## The asymptotic ratio

[Lean source](../../lean/Conjectures/PetrovPairTripleSums/Asymptotic.lean)

`pair_triple_bound` is the inequality $`4W_3\ge(5-6/t)W_2-2\binom{2t}{2}-3`$ for $`t\ge1`$ and $`2t+2\le |A|`$. `tendsto_min_ratio` says that `minRatio 2 n` tends to $`5/4`$. `min_ratio_error` states the error term without fractional powers: for $`n\ge8`$, if $`e`$ is $`5/4`$ minus `minRatio 2 n`, then $`e\ge0`$ and $`e^3n\le512`$. `sharp_counts` computes the two counts, $`4b+1`$ and $`5b-1`$, for the set $`\{-b\}\cup[0,b]\cup\{2b\}`$ with $`b\ge3`$.

**Lean excerpt**

```lean
theorem tendsto_min_ratio : Tendsto (fun n => minRatio 2 n) atTop (𝓝 (5 / 4))
```

## Higher orders

[Lean source for the bound](../../lean/Conjectures/PetrovPairTripleSums/Uniform.lean)

`card_S_le` is the bound $`|S_k|\le 2^{12k^2}|S_{k+1}\setminus S_k|`$ for $`k\ge1`$ and $`|A|\ge2k+2`$.

**Lean excerpt**

```lean
theorem uniform_growth (k : ℕ) (hk : 1 ≤ k) (A : Finset ℤ) (hA : 2 * k + 2 ≤ A.card) :
    (1 + 1 / (2 : ℝ) ^ (12 * k ^ 2) - k / A.card) * W k A ≤ W (k + 1) A

theorem strict_growth (k : ℕ) (hk : 1 ≤ k) (A : Finset ℤ) (hA : k * 2 ^ (12 * k ^ 2) < A.card) :
    W k A < W (k + 1) A
```

[Lean source for the examples](../../lean/Conjectures/PetrovPairTripleSums/Examples.lean)

`bb i` is $`(3^i-1)/2`$, and `blocks N j` is the set $`A_{j+1}`$ of the written construction. `block_order_counts` is formula (4) with explicit error constants: for $`i=j+1`$, $`c\in\{0,1\}`$ and $`N\ge i+1`$,

```math
(b_i+c)N+1-4^{i-1}\cdot 2(i+1)^2\le \lvert (i+c)\wedge A_i\rvert\le (b_i+c)N+1 .
```

**Lean excerpt**

```lean
theorem limsup_min_ratio_le (k : ℕ) (hk : 1 ≤ k) :
    limsup (fun n => minRatio k n) atTop ≤ 1 + 2 / ((3 : ℝ) ^ k - 1)
```

## Scope

Some smaller remarks of the pages are proved in the root module: the bound $`W_2\ge2n-3`$ (`two_mul_sub_three_le_W_two`), equality at $`n=5`$ by complementation (`W_two_eq_W_three_of_card_five`) and the two hand examples (`family_one_one_sums`, `family_one_two_sums`). Tao's monotonicity theorem for a fixed order follows from `strict_growth` (`eventually_W_lt`). The earlier counterexamples at later steps and Tao's example with ratio $`4/3`$, which the pages quote from others, are not formalized.

The root module is [PetrovPairTripleSums.lean](../../lean/Conjectures/PetrovPairTripleSums.lean).
