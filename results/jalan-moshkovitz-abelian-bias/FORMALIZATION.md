# Lean formalization of constant-bias sets for finite abelian groups

The target is the constant-bias question of Jalan and Moshkovitz (FSTTCS 2021, §1.5): symmetric subsets of $`G^n`$ of size $`O(n\log\lvert G\rvert)`$ whose character bias is bounded by an absolute constant $`\rho\lt1`$, uniformly over all finite abelian groups. Twelve Lean modules under [`lean/Conjectures/JalanMoshkovitzAbelianBias.lean`](../../lean/Conjectures/JalanMoshkovitzAbelianBias.lean) prove the constant-bias existence theorem, the $`G^n`$ corollary, the generating property and the matching logarithmic lower bound unconditionally, together with the underlying construction pipeline and selected lemmas from the variable-error amplification argument.

In Lean, for an additive character `χ : AddChar H ℂ` and a finite subset `S : Finset H`, `JalanMoshkovitz.charBias χ S` is defined as `‖∑ x ∈ S, χ x‖ / (S.card : ℝ)`.

## Main constant-bias theorems

`JalanMoshkovitz.jalan_moshkovitz_constant_bias` proves the existence of uniform constants $`0\le\rho\lt1`$ and $`C\gt0`$ valid for every nontrivial finite abelian group $`H`$.

**Lean excerpt**

```lean
theorem jalan_moshkovitz_constant_bias :
    ∃ (ρ C : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (H : Type*) [AddCommGroup H] [Fintype H] [DecidableEq H],
        1 < Fintype.card H →
        ∃ S : Finset H,
          S.Nonempty ∧
          (∀ s ∈ S, -s ∈ S) ∧
          (S.card : ℝ) ≤ C * Real.log (Fintype.card H) ∧
          (∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ ρ) ∧
          AddSubgroup.closure (S : Set H) = ⊤
```

`JalanMoshkovitz.jalan_moshkovitz_constant_bias_product` specializes this to $`H=G^n`$ (`Fin n → G`), giving $`\lvert S\rvert\le C n\log\lvert G\rvert`$.

**Lean excerpt**

```lean
theorem jalan_moshkovitz_constant_bias_product :
    ∃ (ρ C : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ),
        1 < Fintype.card G → 1 ≤ n →
        ∃ S : Finset (Fin n → G),
          S.Nonempty ∧
          (∀ s ∈ S, -s ∈ S) ∧
          (S.card : ℝ) ≤ C * (n : ℝ) * Real.log (Fintype.card G) ∧
          (∀ χ : AddChar (Fin n → G) ℂ, χ ≠ 1 → charBias χ S ≤ ρ) ∧
          AddSubgroup.closure (S : Set (Fin n → G)) = ⊤
```

`JalanMoshkovitz.generates_of_bias_lt_one` shows that any nonempty subset with bias strictly below $`1`$ on all nontrivial characters generates $`H`$. `JalanMoshkovitz.log_lower_bound` proves the circle-arc pigeonhole lower bound from [the landing page](README.md): if $`b\ge4`$, $`\rho\lt\cos(2\pi/b)`$ and $`b^{\lvert S\rvert}\lt\lvert H\rvert`$, then some nontrivial character has mean real part and absolute bias strictly greater than $`\rho`$.

**Lean excerpt**

```lean
theorem log_lower_bound {H : Type*} [AddCommGroup H] [Fintype H]
    {S : Finset H} (hS : S.Nonempty) {ρ : ℝ} {b : ℕ} (hb : 4 ≤ b)
    (hcos : ρ < Real.cos (2 * Real.pi / (b : ℝ)))
    (hcard : b ^ S.card < Fintype.card H) :
    ∃ χ : AddChar H ℂ, χ ≠ 1 ∧
      ρ < (∑ s ∈ S, χ s).re / (S.card : ℝ) ∧
      ρ < charBias χ S
```

## Module structure

### Part I: constant-bias construction (unconditional)

- [`JalanMoshkovitzCore.lean`](../../lean/Conjectures/JalanMoshkovitzCore.lean): character bias `charBias`, phase distance, list-to-set symmetrization and greedy halving potential.
- [`JalanMoshkovitzScalar.lean`](../../lean/Conjectures/JalanMoshkovitzScalar.lean): scalar rational and integer phase tests (`exists_scalar_rational_test`, `exists_scalar_int_test`).
- [`JalanMoshkovitzMargulis.lean`](../../lean/Conjectures/JalanMoshkovitzMargulis.lean): the 8-regular Gabber–Galil quadratic-form bound `margulis_quad_bound` with constant $`5\sqrt2`$.
- [`JalanMoshkovitzLossless.lean`](../../lean/Conjectures/JalanMoshkovitzLossless.lean): explicit bipartite lossless-expander family (`exists_lossless_family`, matching [lossless.md](lossless.md)).
- [`JalanMoshkovitzEncoder.lean`](../../lean/Conjectures/JalanMoshkovitzEncoder.lean): recursive linear encoder over arbitrary additive groups with a length function (`exists_universal_encoder`, matching [encoder.md](encoder.md)).
- [`JalanMoshkovitzGroups.lean`](../../lean/Conjectures/JalanMoshkovitzGroups.lean): invariant-factor decomposition `exists_invariant_factor_equiv`, `generates_of_bias_lt_one` and `log_lower_bound`.
- [`JalanMoshkovitzConstantBias.lean`](../../lean/Conjectures/JalanMoshkovitzConstantBias.lean): separating lists for large and small cyclic factors (`exists_large_factors_separating_list`, `exists_small_factors_separating_list`), `jalan_moshkovitz_constant_bias` and `jalan_moshkovitz_constant_bias_product` (matching [construction.md](construction.md)).

### Part II: variable-error amplification components

- [`JalanMoshkovitzEnumeration.lean`](../../lean/Conjectures/JalanMoshkovitzEnumeration.lean): unconditional small-group symmetric subset bound `exists_small_group_symmetric_subset` ([enumeration.md](enumeration.md)).
- [`JalanMoshkovitzLayers.lean`](../../lean/Conjectures/JalanMoshkovitzLayers.lean): unconditional independent block partition `exists_independent_block_partition` and translated-block character-bias bound `layers_block_translation_bias` ([layers.md](layers.md)).
- [`JalanMoshkovitzRegisters.lean`](../../lean/Conjectures/JalanMoshkovitzRegisters.lean): unconditional non-backtracking two-step bound `two_step_nonbacktracking_eigenvalue_le`, Goursat product surjectivity `subgroup_eq_top_of_surj_simple_distinct_card`, quaternion matrix proportionality `IntQuat.eq_or_neg_of_proportional_toMat`, and the conditional spectral transfer `spectral_bound_of_trace_asymptotic` taking the trace asymptotic as an explicit hypothesis ([registers.md](registers.md)).
- [`JalanMoshkovitzAmplification.lean`](../../lean/Conjectures/JalanMoshkovitzAmplification.lean): unconditional schedule adjacency `regSchedule_sublist_hasUniqueAdjPair`, projection exponent `projExponent_ge`, word-count inequalities `amplification_word_count_ineqs`, collision-free assignment `exists_collision_free_assignment` and involution-aware symmetrization `amplification_symmetrize_bias` ([amplification.md](amplification.md)).
- [`JalanMoshkovitzAbelianBias.lean`](../../lean/Conjectures/JalanMoshkovitzAbelianBias.lean): umbrella root importing Parts I and II.

## Coverage and limits

The mathematical existence theorem for constant-bias symmetric generating subsets of logarithmic size, its $`G^n`$ specialization, the matching logarithmic lower bound and all Part I construction components are proved unconditionally with only the standard axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry` and no custom axioms).

The entry’s Lean status is **Partial** because three parts of the written package remain outside the formalization:

- Deterministic polynomial-time runtime bounds for constructing the sets ([construction.md](construction.md)) and converting groups given by generating permutations into cyclic coordinates ([input.md](input.md)).
- The Lubotzky–Phillips–Sarnak modular-form trace asymptotic used in [registers.md](registers.md), which appears only as an explicit theorem hypothesis in `spectral_bound_of_trace_asymptotic`.
- End-to-end assembly of the $`\epsilon\to0`$ variable-error bound in [amplification.md](amplification.md).
