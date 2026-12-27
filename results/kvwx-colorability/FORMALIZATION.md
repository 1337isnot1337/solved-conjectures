# Lean formalization: exact edge independence in colorable graphs

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/pull/3088) with Claude Sonnet 5.6. The [original mathematical result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/README.md) is by OpenAI Codex and Cinna Davis.

The main theorem of [EXACT.md](EXACT.md) is fully formalized, with the constructions and estimates of [ROOTED.md](ROOTED.md) that it uses. The source is [KVWXColorability.lean](../../lean/Conjectures/KVWXColorability.lean) and the modules in [KVWXColorability](../../lean/Conjectures/KVWXColorability). No published theorem is assumed: hypercontractivity on the sign cube and the finite dimensional Hahn-Banach step are proved there or taken from Mathlib. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

`KVWXColorability.exact_moments`: for every real $`\varepsilon\gt 0`$ there are $`\kappa\gt 0`$ and $`N`$ such that for all $`n\ge N`$ and all integers $`q\ge n^{1/2+\varepsilon}`$ there is a finitely supported probability law on $`q`$-colorable graphs on $`n`$ labelled vertices under which every set $`A`$ of at most $`\kappa(\log n)^2`$ pairs shows each of its $`2^{|A|}`$ patterns with probability exactly $`2^{-|A|}`$.

**Lean excerpt**

```lean
theorem exact_moments (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ q : ℕ, (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
        ∃ S : Finset (Finset (Fin n × Fin n)),
        ∃ w : Finset (Fin n × Fin n) → ℝ,
          (∀ E ∈ S, 0 ≤ w E ∧
            ∃ c : Fin n → Fin q, ∀ e ∈ E, e.1 < e.2 ∧ c e.1 ≠ c e.2) ∧
          (∑ E ∈ S, w E) = 1 ∧
          ∀ A : Finset (Fin n × Fin n), (∀ e ∈ A, e.1 < e.2) →
            (A.card : ℝ) ≤ κ * (Real.log n) ^ 2 →
            ∀ B : Finset (Fin n × Fin n), B ⊆ A →
              (∑ E ∈ S, if E ∩ A = B then w E else 0) = ((1 : ℝ) / 2) ^ A.card
```

A graph is its set of edges `(i, j)` with `i < j`. The logarithm is natural. The constants do not depend on $`q`$.

## Other statements

* `no_weak_separation` is the form of Conjecture 2.19 of Kothari, Vempala, Wein and Xu. Take $`n\ge N`$ and $`q\ge n^{1/2+\varepsilon}`$, and a real combination $`f`$ of the monomials in the edge indicators on at most $`\kappa(\log n)^2`$ pairs. If $`f\ge 1`$ on every $`q`$-colorable graph then the mean of $`f`$ under $`G(n,1/2)`$ is at least one. No bound on the variance is used.
* `correction` (in [Moments.lean](../../lean/Conjectures/KVWXColorability/Moments.lean)) is the general correction argument, for every $`b\gt 1/2`$ and $`K\ge 1`$. A law whose moments satisfy the bound (1) of EXACT.md up to size $`(\log n)^6`$ can be multiplied by a density $`1-r`$ which matches all fair moments up to degree $`\kappa(\log n)^2`$. Here $`\lvert r\rvert\le 1/2`$ and also $`\lvert r\rvert\le 3n^{-(\min(b,1)-1/2)/16}`$, so the density is uniformly close to one.
* `approximate_moments` is Lemma 1 of ROOTED.md in the range $`q\lt n`$ and for edge sets of size at most $`(\log n)^6`$. The law is `law q T` on `Outcome n q`, where `T` is any positive integer with $`T\ge 1/\varepsilon`$. Its weights are nonnegative (`law_nonneg`) with total one (`sum_law_eq_one`), and every outcome is properly colored (`sample_proper`).
* `signed_expansion` and `signed_bound` are the signed expansion and its bound. `hypercontractive` (in [Cube.lean](../../lean/Conjectures/KVWXColorability/Cube.lean)) is the moment inequality for polynomials on the sign cube.

## Where the Lean proof differs from the written one

* The row cutoff is $`T=\lceil 1/\varepsilon\rceil+1`$. The written proof takes $`T\gt 2/\varepsilon`$.
* The equality pieces are the maximal blocks of the set of equality pairs, not its connected components.
* The facts about blocks and incidence trees are derived from one forest inequality for hypergraphs and an ear lemma for maximal blocks ([Blocks.lean](../../lean/Conjectures/KVWXColorability/Blocks.lean), [Trees.lean](../../lean/Conjectures/KVWXColorability/Trees.lean)).
* Positive definiteness of the moment matrix uses a Schur test instead of eigenvalue bounds. The dimension of the index space is bounded by $`n^{3d}`$.
* Configurations are counted by filling row slots with labels and then choosing the hidden slots.

## Signed moments

`Extra.signed_moment_zero` and `Extra.sum_sq_signed_moments_zero` show that for a law with exact uniform marginals every signed moment of a nonempty edge set in the degree range is zero. This is the analogue for the exact law of the sum of squares bound in the construction page.

## Not formalized

The bound (1) of ROOTED.md on the sum of squared moments is not stated separately. For the exact law every moment in that sum vanishes once $`(\log n)^{3/2}\le\kappa(\log n)^2`$. The remarks in the two review files (small cycles, comparison with other models, the upper bound on the degree) are not formalized. `no_weak_separation` is stated for multilinear polynomials in the edge indicators; the reduction of a general polynomial to this form is not part of the Lean statement.
