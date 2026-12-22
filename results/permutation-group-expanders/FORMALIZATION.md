# Lean formalization of linear-size expanding sets for permutation groups

Eighteen Lean modules under [`lean/Conjectures/PermExpandersMain.lean`](../../lean/Conjectures/PermExpandersMain.lean) formalize the structural and spectral arguments of [`results/permutation-group-expanders/`](README.md) (`tools.md`, `synchronization.md`, `alternating.md`, `primitive.md`, `accuracy.md`, `rounding.md`). All 295 public declarations use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry` and no custom axioms). Because the main assembly theorems carry explicit `Prop` hypotheses for cited published results and omit computational complexity bounds, the entry’s Lean status is **Partial**.

## Main theorems

### Constant-gap linear-size generating lists and symmetric sets (`README.md`, `tools.md`–`primitive.md`)

`PermExpanders.perm_group_good_list` and `PermExpanders.perm_group_linear_expander_set` construct $`O(n)`$-size good lists (`HasBias S (1 / 2)`) and nonempty inverse-closed finite sets (`Finset G`) with all nonconstant complex Cayley eigenvalues bounded by $`(1+\sqrt{3/4})/2\lt19/20`$ (`constant_gap_lt_one`) for every $`n\ge1`$ and every subgroup $`G\le\mathop{\mathrm{Sym}}(n)`$. Both take only two explicit published `Prop` hypotheses (`KassabovGridShiftKazhdan` and `MarotiPrimitiveClassification`), discharging `GabberGalilBound` unconditionally via `gabberGalilBound_holds` (imported from `Conjectures.JalanMoshkovitzMargulis`) and the cyclic-product constant-bias input unconditionally via `exists_good_list_cyclicProd` / `abelianBiasProvider_64`.

**Lean excerpt**

```lean
theorem perm_group_linear_expander_set
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification) :
    ∃ C_set : ℕ, 1 ≤ C_set ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ S : Finset G,
          S.Nonempty ∧
          (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
          S.card ≤ C_set * n ∧
          FinsetHasBias S ((1 + Real.sqrt (3 / 4)) / 2) ∧
          (∀ (f : G → ℂ) (μ : ℂ), (∃ x y : G, f x ≠ f y) →
            cayleyAvgFinsetC S f = (fun x => μ * f x) →
            ‖μ‖ ≤ (1 + Real.sqrt (3 / 4)) / 2)
```

### Prescribed-bias and $`1/4`$ eigenvalue bounds (`accuracy.md`, `rounding.md`)

`PermExpanders.perm_group_prescribed_bias_set` and `PermExpanders.perm_group_quarter_expander_set` refine the gap to any fixed $`\epsilon\gt0`$ and to $`1/4`$ while keeping linear cardinality $`\lvert S\rvert\le C n`$, under three additional explicit `Prop` hypotheses (`GoldenThompsonIneq`, `FeitThompsonOddOrder` and `PrescribedWalkScaffold`).

**Lean excerpt**

```lean
theorem perm_group_quarter_expander_set
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification)
    (hGT : GoldenThompsonIneq)
    (hFT : FeitThompsonOddOrder)
    (hWalk : PrescribedWalkScaffold) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ S : Finset G,
          S.Nonempty ∧
          (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
          S.card ≤ C * n ∧
          FinsetHasBias S (1 / 4) ∧
          (∀ (f : G → ℂ) (μ : ℂ), (∃ x y : G, f x ≠ f y) →
            cayleyAvgFinsetC S f = (fun x => μ * f x) → ‖μ‖ ≤ 1 / 4)
```

### Unconditional components and sharpness lower bound

- `gabberGalilBound_holds : GabberGalilBound`: proved directly from `JalanMoshkovitz.lazyMargulisOp_l2_bound` ([PR #2790](https://github.com/1337isnot1337/solved-conjectures/pull/2790)).
- `sym_disjoint_swaps_min_generators`: unconditional $`\lfloor n/2\rfloor`$ generator lower bound in $`\mathop{\mathrm{Sym}}(n)`$.
- `exists_good_list_cyclicProd` and `abelianBiasProvider_64`: unconditional constant-bias cyclic-product bound.
- Unconditional structural, spectral, walk, collision, rounding and sign-control theorems: `good_list_to_symmetric_set`, `finset_eigenvalue_le_of_finsetHasBias`, `good_list_poly_log`, `minimal_block_decomposition`, `RegisterWalkSystem.matrix_walk_bias_bound`, `noncommuting_collision_free`, `odd_order_walk_to_symmetric_finset`, `sign_control_subgroup`, `sign_control_segment`, `weight_correction_symmetric_finset`.

## Explicit hypotheses and written-only limits

No custom `axiom` is declared. Five external mathematical statements enter as explicit `Prop` parameters:

1. `KassabovGridShiftKazhdan` (`PermExpandersAlternating.lean`): Kassabov (Annals of Mathematics, 2007, Theorem 3.1) Kazhdan constant for the six grid-shift subgroups on `Fin 6 → Fin k`.
2. `MarotiPrimitiveClassification` (`PermExpandersWreath.lean`): Maróti (J. Algebra, 2002, Theorem 1.1) classification of large primitive permutation groups.
3. `GoldenThompsonIneq` (`PermExpandersMatrixRound.lean`): Golden–Thompson trace inequality for real Hermitian matrices (used in `matrix_rounding_estimate` and `perm_group_prescribed_bias_set`).
4. `FeitThompsonOddOrder` (`PermExpandersSignCorrect.lean`): Feit–Thompson Odd Order Theorem (used for polynomial subgroup bound `D = 2 L⁴`; `exists_large_order_or_medium_subgroup` gives an unconditional alternative).
5. `PrescribedWalkScaffold` (`PermExpandersMain.lean`): combinatorial register-and-layer walk scaffold from [jalan-moshkovitz-abelian-bias](../jalan-moshkovitz-abelian-bias/) (`registers.md`, `layers.md`, `amplification.md`).

Two aspects of the written package remain unformalized:

- Deterministic polynomial-time algorithms in the Kantor–Luks permutation-group model.
- Explicit variable-$`\epsilon`$ dependence ($`O(n\epsilon^{-2-o(1)})`$ for multisets / odd-order sets and $`O(n\epsilon^{-4-o(1)})`$ for general symmetric sets).

## Module layout

- **Core, spectral & wreath algebra:** [`PermExpandersAccounting.lean`](../../lean/Conjectures/PermExpandersAccounting.lean), [`PermExpandersGroupTools.lean`](../../lean/Conjectures/PermExpandersGroupTools.lean), [`PermExpandersSpectral.lean`](../../lean/Conjectures/PermExpandersSpectral.lean), [`PermExpandersWreath.lean`](../../lean/Conjectures/PermExpandersWreath.lean).
- **Tools, abelian bias & synchronization:** [`PermExpandersAbelian.lean`](../../lean/Conjectures/PermExpandersAbelian.lean), [`PermExpandersToolsSq.lean`](../../lean/Conjectures/PermExpandersToolsSq.lean), [`PermExpandersToolsTree.lean`](../../lean/Conjectures/PermExpandersToolsTree.lean), [`PermExpandersTools.lean`](../../lean/Conjectures/PermExpandersTools.lean), [`PermExpandersSync.lean`](../../lean/Conjectures/PermExpandersSync.lean).
- **Alternating factors & primitive blocks:** [`PermExpandersAltFactor.lean`](../../lean/Conjectures/PermExpandersAltFactor.lean), [`PermExpandersAlternating.lean`](../../lean/Conjectures/PermExpandersAlternating.lean), [`PermExpandersBlocks.lean`](../../lean/Conjectures/PermExpandersBlocks.lean), [`PermExpandersPrimitive.lean`](../../lean/Conjectures/PermExpandersPrimitive.lean).
- **Walks, collisions, matrix rounding & sign correction:** [`PermExpandersWalkOp.lean`](../../lean/Conjectures/PermExpandersWalkOp.lean), [`PermExpandersCollision.lean`](../../lean/Conjectures/PermExpandersCollision.lean), [`PermExpandersMatrixRound.lean`](../../lean/Conjectures/PermExpandersMatrixRound.lean), [`PermExpandersSignCorrect.lean`](../../lean/Conjectures/PermExpandersSignCorrect.lean).
- **Root assembly:** [`PermExpandersMain.lean`](../../lean/Conjectures/PermExpandersMain.lean).
