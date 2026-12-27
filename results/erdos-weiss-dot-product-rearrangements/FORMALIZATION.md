# Lean formalization: full rays of rearranged dot products

[Lean source](../../lean/Conjectures/ErdosWeissDotProducts.lean). All names below are in the namespace `ErdosWeissDotProducts`. The source questions are Question 1 and the preceding Note on p. 417 of P. Erdős and G. Weiss, *Dot product rearrangements* (1983). The written argument is in [PROOF.md](PROOF.md).

## What the definitions model

Sequences and permutations are indexed from $`0`$, while the written proof indexes from $`1`$. So paper row $`i`$ is Lean index `i - 1`.

* `cost a x σ` is $`\sum_i a_i x_{\sigma(i)}`$ in $`[0,\infty]`$, for any bijection `σ` of the naturals. $`D`$ is `cost a x 1`.
* `IsStrictPair a x` says that both sequences are positive, `a` increases strictly to infinity and `x` decreases strictly to $`0`$.
* `HasDivergentNullProducts a x` is condition (2): two strictly increasing index sequences whose paired products tend to $`0`$ and have infinite sum.
* A cycle length is `Function.minimalPeriod σ i`, which is $`0`$ on an infinite cycle. An involution is `Function.Involutive σ`.
* `excess a b τ` is $`\sum_i b_i H_i`$, where `τ` is the inverse permutation (column to row).

`A` is the common row sequence $`1, 3, 19, \dots`$ with gaps $`2^{(i+1)^2}`$; it takes integer values (`aN`). `x3` and `x4` are the column sequences of the two constructions.

## The two questions

`question_one_negative` gives an integer sequence and a strict partner with $`D \lt \infty`$, set of sums exactly $`[D,\infty]`$, and condition (2) false. `note_negative` says that for both `x3` and `x4` the sums are exactly $`[D,\infty]`$ and involutions do not give all of them.

**Lean excerpt**

```lean
theorem question_one_negative :
    ∃ (a : ℕ → ℕ) (x : ℕ → ℝ≥0), IsStrictPair (fun i => a i) x ∧
      cost (fun i => a i) x 1 < ⊤ ∧
      Set.range (cost (fun i => a i) x) = Set.Ici (cost (fun i => a i) x 1) ∧
      ¬ HasDivergentNullProducts (fun i => a i) x

theorem note_negative :
    ∀ x ∈ ({x3, x4} : Set (ℕ → ℝ≥0)),
      Set.range (cost A x) = Set.Ici (cost A x 1) ∧
      cost A x '' {σ | Function.Involutive σ} ≠ Set.range (cost A x)
```

## Cuts, swaps and condition (2)

* `cost_eq_add_excess`: $`C(\pi)=D+\sum_i b_iH_i`$, with $`H_i`$ computed from $`\sigma=\pi^{-1}`$, for monotone `a` and any summable gaps `b` of `x`, including infinite values. `gap_sec2` gives it for every strict pair.
* `le_head`, `cross_le`, `jump_le`: the lower bounds for $`H_i`$ at a crossed cut.
* `cost_involutive`, `cost_swap`: the excesses of disjoint swaps add, and the swap of $`i \lt j`$ costs $`(a_j-a_i)(x_i-x_j)`$.
* `excess_glue`: permutations of consecutive blocks contribute block by block.
* `small_products`: for any choice of one row per column, the products below $`1`$ have sum at most $`2D+3/2`$ in the first construction and $`2D+1`$ in the second.
* `distinct_columns_finite_sum`: in both constructions, products tending to $`0`$ with distinct column indices have finite sum, with no condition on the row indices.
* `finite_cost_finite_cycles`: in both constructions every permutation of finite cost has only finite cycles.
* `A_ratio_tendsto`: the ratios of successive terms of `A` tend to infinity.

## Swaps and one three-cycle

* `three_cycle_construction`: the pair is strict, $`D \lt \infty`$, condition (2) fails, and every value in $`[D,\infty]`$ is attained with finite cycles by a permutation that is either an involution or a three-cycle on the first three points together with disjoint swaps beyond them (`SwapsAndOneThreeCycle`, applied to the inverse permutation). No involution has cost in $`(D+5/2, D+3)`$.
* `three_cycle_involution_values`: the values of involutions up to $`D+3`$ are exactly $`[D,D+5/2]\cup\{D+3\}`$.
* `three_cycle_eleven_quarters`: $`D+11/4`$ is attained, but by no involution.
* `three_cycle_orientations`: the two rotations of the first block have excesses $`17/8`$ and $`10`$.

## The unique permutation and bounded cycle lengths

`full_ray_with_unique_all_lengths_realization` states the following for one strict pair. $`D \lt \infty`$, condition (2) fails, $`D`$ is the minimum and every value in $`[D,\infty]`$ is attained with finite cycles. Exactly one permutation gives $`D+1`$. It has infinitely many fixed points, and for every $`n\ge 2`$ exactly one cycle of length $`n`$. For every $`r\ge 1`$, a permutation with all cycle lengths at most $`r`$ and cost at most $`D+1`$ has cost at most $`D+1-1/(r+1)!`$.

`bounded_cycles_gap` gives the stronger gap of the written proof: permutations with cycle lengths at most $`r`$ miss $`(D+1-\Delta_r, D+1]`$, where `Δ r` is

```math
\Delta_r=\sum_{n\ge2}\frac{\lceil n/r\rceil-1}{n!}\ge\frac1{(r+1)!}.
```

The block facts used in the written proof are `sB_lower`, `w4_B_bounds`, `w4_cases`, `w4_big`, `tsum_w4_small` and `pair_weights`.

The proof of the gap differs slightly from the written one. It does not split a block into cycles. Instead, among the cuts of $`B_n`$ it finds at least $`\lceil n/r\rceil-1`$ preserved ones, one in each run of $`r`$ consecutive cuts.

## Young's pair

`young_example` treats $`a_i=2^{2^i}`$, $`x_i=1/a_{i+1}`$. The pair is strict with $`D \lt \infty`$. The cut weights increase strictly from $`45/64`$ to $`1`$. Every non-identity permutation costs at least $`D+45/64`$, which the first adjacent swap attains, so the sums do not fill $`[D,\infty]`$. There are only countably many finite sums. A three-cycle gives $`D+T`$ with $`1 \lt T \lt w_1+w_3 \lt 2`$ (paper indices), and no involution gives $`D+T`$. The weights are computed in `coe_wY`, and the bound for non-adjacent swaps in `young_jump`.

## Coverage

The constructions and claims of the written proof about these three pairs are formalized as listed. The intermediate claims of the written proof and the review are in `gap_A`, `gap_A2`, `gap_X`, `gap_AX`, `gap_87`, `gap_W`, `gap_s`, `gap_interval`, `review_ratio` and `review_T`. The statement of the formalization goal `erdos-weiss-unbounded-cycle-lengths` is proved with the same hypotheses and conclusion, using local copies of its three definitions.

Not formalized here:

* the theorems of Erdős and Weiss that are only quoted (that condition (2) implies the full ray, and their Theorem 2);
* the historical and literature-search statements.
