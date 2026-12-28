# Lean formalization: mixing operators among the perturbations of the identity by weighted shifts

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3737) with Claude Opus 5.6.

The Lean proof covers the complete [written theorem](PROOF.md): the mixing operators are dense in the family of all $`I+B_w`$ with $`w\in c_0(\mathbb Z)`$, on $`\ell^p(\mathbb Z)`$ for $`1\le p\lt\infty`$ and on $`c_0(\mathbb Z)`$. This answers Question 5.9 of [Li and Liao](https://arxiv.org/pdf/2609.10957v2#page=30), who ask it for $`1\lt p\lt\infty`$. No unproved mathematical result is assumed. The scalars are the real or the complex numbers.

## Main theorems

All names are in the namespace `MixingShiftPerturbations`.

**Lean excerpt**

```lean
theorem dense_isMixing_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {T : lpFamily 𝕜 p | IsMixing (T : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p)}

theorem dense_isMixing_c0 :
    Dense {T : c0Family 𝕜 | IsMixing (T : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜))}

theorem exists_weight_isMixing_lp_c0 (v : C₀(ℤ, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C₀(ℤ, 𝕜), ‖w - v‖ < ε ∧ IsMixing (1 + c0Shift w) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → IsMixing (1 + lpShift p w)
```

* `dense_isMixing_lp` and `dense_isMixing_c0` state density in the family itself, with the topology of the operator norm.
* `exists_weight_isMixing_lp_c0` is the theorem for the weights. It holds for every positive $`\varepsilon`$. One weight sequence serves $`c_0(\mathbb Z)`$ and all $`\ell^p(\mathbb Z)`$ at the same time, which is slightly more than the written statement.
* `norm_lpShift_sub` and `norm_c0Shift_sub` prove that the norm of $`B_w-B_v`$ is $`\|w-v\|_\infty`$.
* `one_stage_linear` is the Lemma of the written proof, and `one_stage` is the same statement for a bounded operator. The time $`N`$ is chosen before the weight at $`-k`$, the space, the operator and the two target vectors. The targets are given by their coordinates, each of modulus at most $`k`$. On the sequence spaces this includes all vectors of norm at most $`k`$.
* `isMixing_of_small_left_weights` proves the positive part of the second remark. If the weights are non-zero and bounded by some $`A\ge1`$, and from some $`m`$ on the weight at $`-k`$ is at most `leftThreshold A k w`, then $`I+B_w`$ is mixing. The threshold is positive (`leftThreshold_pos`) and depends only on $`A`$ and the weights to the right of $`-k`$ (`leftThreshold_congr`).
* `dense_isTopologicallyErgodic_lp` and `dense_isMildlyMixing_lp` prove the density of the two larger classes in the first remark, on $`\ell^p(\mathbb Z)`$ for $`1\le p\lt\infty`$. `dense_isTopologicallyErgodic_c0` and `dense_isMildlyMixing_c0` are the same on $`c_0(\mathbb Z)`$. The implications themselves are `IsMixing.isTopologicallyErgodic`, on every normed space, and `IsMixing.isMildlyMixing`, on every separable Banach space.

## Definitions

* The weights and the space $`c_0(\mathbb Z)`$ are Mathlib's `C₀(ℤ, 𝕜)` with the supremum norm. The spaces $`\ell^p(\mathbb Z)`$ are Mathlib's `lp (fun _ : ℤ ↦ 𝕜) p`.
* `lpShift p w` and `c0Shift w` are the bounded operators with $`(B_wx)_j=w_{j+1}x_{j+1}`$. The theorems `lpShift_basis` and `c0Shift_basis` give $`B_we_k=w_ke_{k-1}`$.
* `lpFamily 𝕜 p` and `c0Family 𝕜` are the sets of all operators $`I+B_w`$.
* `IsMixing T` says that for all non-empty open sets $`U`$ and $`V`$ only finitely many $`n\ge0`$ satisfy $`T^nU\cap V=\emptyset`$. This is the definition in Section 2 of the source. Mathlib has no definition of a mixing operator. By `not_isMixing_one` the identity is not mixing on a non-trivial space.
* `IsTopologicallyErgodic T` says that all these return time sets have bounded gaps. `IsMildlyMixing T` says that $`T\oplus S`$ has a dense orbit for every operator $`S`$ with a dense orbit on a Banach space. These also follow the source.

## The proof

The argument is that of the written proof, with two technical changes. The polynomial interpolation is stated for coefficients in the binomial basis (`exists_joining_coeffs`), so it contains no weights at all. The part that leaves the finite section is estimated directly from the powers of the shift (`norm_pow_chain_sub_le`) and not through a projection. The final step works on every normed space with vectors $`e_j`$ of norm at most one and dense span on which the shift acts as above (`exists_weight_isMixing`).

## Not covered

The two remarks quote results of other authors that are not formalized here: that the topologically ergodic and the mildly mixing operators are meager in the family, and Shkarin's theorem on weights with $`|w_n|=|w_{-n}|`$. The proof of the theorem does not use them.

## Files

* [Main theorems and sequence spaces](../../lean/Conjectures/MixingShiftPerturbations.lean)
* [Coefficient estimate](../../lean/Conjectures/MixingShiftPerturbations/Coefficients.lean)
* [One stage](../../lean/Conjectures/MixingShiftPerturbations/Stage.lean)
* [Criterion for the left weights](../../lean/Conjectures/MixingShiftPerturbations/Criterion.lean)
* [Definitions and consequences of mixing](../../lean/Conjectures/MixingShiftPerturbations/Dynamics.lean)

The main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
