# Lean formalization of the count of maximal unions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3225) with Claude Sonnet 5.6.

The formalization follows [the written proof](PROOF.md). The namespace is `ErdosKleitmanMaximalUnions`. The main file is [ErdosKleitmanMaximalUnions.lean](../../lean/Conjectures/ErdosKleitmanMaximalUnions.lean); it imports [Basic](../../lean/Conjectures/ErdosKleitmanMaximalUnions/Basic.lean), [Upper](../../lean/Conjectures/ErdosKleitmanMaximalUnions/Upper.lean) and [Lower](../../lean/Conjectures/ErdosKleitmanMaximalUnions/Lower.lean).

## Definitions

- `IsMaxInt F`: the family $`F`$ of subsets is intersecting (equal members included) and maximal by inclusion.
- `IsKUnion k U`: $`U`$ is the union of exactly $`k`$ different maximal intersecting families.
- `IsMaxKUnion k U`: $`U`$ is such a union and no such union strictly contains it.
- `M k n`: the number of families $`U`$ on `Fin n` with `IsMaxKUnion k U`. This is $`M_k(n)`$; note the argument order.
- `W n`: `n.choose (n / 2)`.

## Theorem 1

**Lean excerpt**

```lean
theorem theorem_one_two :
    Tendsto (fun n : ℕ => Real.logb 2 (M 2 n) / W n) atTop (𝓝 (1 / 2))

theorem theorem_one_three {k : ℕ} (hk : 3 ≤ k) :
    Real.logb 2 3 / 3 ≤ liminf (fun n : ℕ => Real.logb 2 (M k n) / W n) atTop

theorem half_lt_logb_three : (1 / 2 : ℝ) < Real.logb 2 3 / 3
```

`lower_three` states part (ii) without a lower limit: for $`k\ge3`$ and every $`\varepsilon\gt 0`$, eventually $`((\log_2 3)/3-\varepsilon)W_n\le\log_2 M_k(n)`$.

## The steps of the proof

- Section 1: `isMaxInt_iff_isDual` (on a nonempty ground set), `isMaxKUnion_iff_maximal_colorable` (for $`1\le k\le n`$), `unionCount_pos`, and `exists_insert_isKUnion` (one-set additions suffice).
- Lemma 2: `generated_by_private` and `blue_iff`, for a ground set with at least two points.
- Lemma 3: `container`. It is stated for every increasing family: for each $`\varepsilon\gt 0`$ and all large $`n`$ there is a set of at most $`2^{\varepsilon W_n}`$ pairs of known ones and zeros, one of which fits the family and leaves at most $`(1+\varepsilon)W_n`$ undecided points, each with fewer than $`\lceil n^{3/4}\rceil`$ undecided strict supersets. The extra properties of self-dual families are in `dual_codes`; `lemma_three` states Lemma 3 together with them.
- Section 3: `upper_two`, the upper bound of Theorem 1(i).
- Lemma 4: `lemma_four_pairs_triples`, in $`\varepsilon`$ form, for groups with two and three choices (`linkGadget` and `tripleGadget` build the pairs and triples of the written lemma); `lemma_four` is the more general statement for groups with any number of choices.
- Section 5: `card_bottoms` (there are $`W_d`$ chains) and `uu_tie` (Lemma 5). Colors and coordinates are numbered from zero, and $`a(P)`$ is shifted by $`D_0`$ to stay positive.
- Section 6: `lower_three_dim`, `lower_three`. The heights are a rescaled version of table (8): the table is doubled and multiplied by a large factor before the number of ones in the remaining pairs is added. The order relations and ties used are proved for these heights.

## Section 7

For $`n\ge1`$ (`[NeZero n]`), `Zdown` and `Zup` are $`Z`$ and $`Z^*`$ on the increasing families `Dset n`, `Farr k` is $`F`$, and `sizePoly b` is the polynomial (9) formed from `b`. The hypothesis on `b` is that `Zdown b = Farr k` on `Dset n`; `Zdown_bcount` gives such a `b` and `Zdown_injective` shows that it is determined on `Dset n`.

**Lean excerpt**

```lean
theorem theorem_six [NeZero n] {b : Finset (Finset (Fin n)) → ℤ}
    (hb : ∀ U ∈ Dset n, Zdown b U = Farr k U) (r : ℕ) :
    (sizePoly b).coeff r = ((maxUnions n k).filter fun U => U.card = r).card
```

- `theorem_six_eval` gives $`P_{n,k}(1)=M_k(n)`$, and `theorem_six_minimum` the smallest size and the number of minimizers when the polynomial is nonzero.
- The largest coefficient: `coeff_le_Cmax` and `exists_coeff_eq_Cmax` identify `Cmax n k`; `Cmax_le` and `M_le_two_pow_mul_Cmax` give $`2^{-n}M_k(n)\le C_{n,k}\le M_k(n)`$; `abs_logb_Cmax_sub` bounds the difference of logarithms by $`n`$; `tendsto_logb_Cmax_two` gives the limit $`1/2`$ for two colors, and `liminf_logb_Cmax` the lower bound $`(\log_2 3)/3`$ for $`k\ge3`$.
- `bcount_eq_sum_minimals` is the inclusion-exclusion formula for the number of selections with union $`U`$.
- More colors than points: `sizePoly_eq_zero` (fewer than $`k`$ classes) and `sizePoly_eq_X_pow` (for $`n\le k`$ with at least $`k`$ classes the polynomial is $`x^{2^n-1}`$).
- Evaluation: for a list of cube points with strict supersets first (`CubeOrder`, which exists by `exists_cubeOrder`), `sweep_eq_Zdown`, `unsweep_eq_inverse` and `tsweep_eq_Zup` show that the three sweeps compute $`Z`$, $`Z^{-1}`$ and $`Z^*`$. `erase_mem_Dset` shows that the families visited are increasing, `Farr_le` bounds $`F`$ by $`\lvert\mathcal D\rvert^n`$ for $`k\le n`$, and `abs_steps_le` shows that a step at most doubles the largest absolute value.
- `tendsto_logb_Dset` is $`\log_2\lvert\mathcal D\rvert=(1+o(1))W_n`$, and `M_le_Dset` is $`M_k(n)\le\lvert\mathcal D\rvert`$.
- `sizePoly_three` checks the values for $`n=3`$ in [the review](REVIEW.md): $`4x^4`$, $`3x^6`$, $`x^7`$ for $`k=3,4`$, and $`0`$ for $`k\ge5`$.

## Further statements

- `lemma_four_liminf`: inequality (3) of Lemma 4 as a lower limit.
- `isBoundedUnder_le_logb_M`, `isBoundedUnder_ge_logb_M`: the ratios in Theorem 1 are bounded, so the lower limits are genuine.
- `theorem_six_bcount`: Theorem 6 with the explicit array `bcount k`, so its hypothesis is satisfiable.
- `M_one_three`, `M_two_three`, `M_three_three`, `M_five_three`: the values of $`M_k(3)`$ for $`k=1,2,3,5`$.

## Not covered

- The running time of the evaluation in bit operations, and the enumeration of increasing families by sorted bit strings with binary search. No model of computation is formalized.
- From the review: the pentagon example, the description of (9) through antichains, the remark on counting orbits, the direct check of the known asymptotic for one family, and the comparisons with published results.
