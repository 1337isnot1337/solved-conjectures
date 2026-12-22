# Lean formalization of the seven-cycle density curve and exact odd-cycle thresholds

Twenty-nine Lean modules under [`lean/Conjectures/RainbowSevenCycle.lean`](../../lean/Conjectures/RainbowSevenCycle.lean) formalize all five questions of Plasma AI and the exact odd-cycle threshold and extremal characterization in [`results/rainbow-seven-cycle/`](README.md). Every theorem is proved unconditionally with only the standard axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no custom axioms, and no `SimpleGraph.Regularity` import).

In Lean, `RainbowSevenCycle.maxCompatible G ℓ` is $`k_\ell(G)`$ (the maximum size of a pairwise common-simple-$`\ell`$-cycle edge family), `minRainbowColors G ℓ` is $`\chi_\ell(G)`$, `M7 n E` and `chiS7 n E` are the exact-edge minima for $`C_7`$, `minMaxCompatibleGe n E ℓ` and `minRainbowPaletteGe n E ℓ` are the minima over graphs with at least $`E`$ edges, `twoCliqueEditDist G` is $`D(G)`$, and `IsExtremalTwoBlockGraph G p q E` characterizes the balanced two-clique cut-vertex graphs with $`E`$ edges.

## Main theorems

### Question 5: spectral walk-to-cycle cleaning without regularity (`CLEANING.md`)

`RainbowSevenCycle.scarce_walks_lemma` and `RainbowSevenCycle.walk_to_cycle_cleaning` prove the regularity-free cleaning theorem using spectral coordinates, Prokhorov compactness, an $`L^2`$ kernel and dyadic martingale convergence (`RainbowSevenCycleSpectralLimit.lean`, `RainbowSevenCycleCleaning.lean`). No module imports `Mathlib.Combinatorics.SimpleGraph.Regularity.*`.

**Lean excerpt**

```lean
theorem scarce_walks_lemma (r : ℕ) (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (n₀ : ℕ), 0 < η ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n))
      (W : Finset (Fin (r + 1) → Fin n)),
      (∀ w ∈ W, IsWalkOfLen G r w ∧
        (walkCount G r (w 0) (w (Fin.last r)) : ℝ) ≤ η * (n : ℝ) ^ (r - 1)) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂)) →
      (W.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem walk_to_cycle_cleaning : WalkToCycleCleaningProp
```

### Question 1: sharp seven-cycle density curve above $`1/4`$ (`WALKS.md`)

`RainbowSevenCycle.exists_large_joint_clique` and `anticomplete_defect_lemma` prove Plasma AI’s Theorem 2.1 and Lemma 2.2 unconditionally (`RainbowSevenCycleJointClique.lean`). `weighted_walk_theorem` and `core_inequality` prove the weighted walk bound via discrete geometric clocks and scaling induction (`RainbowSevenCycleWalkClocks.lean`, `RainbowSevenCycleWalkCore.lean`). `sharp_seven_cycle_density_curve` matches this with the five-clique upper construction `fiveClique_density_upper` (`RainbowSevenCycleFiveClique.lean`, `RainbowSevenCycleDensity.lean`).

**Lean excerpt**

```lean
theorem sharp_seven_cycle_density_curve {q s : ℝ}
    (hq_lo : 1 / 4 < q) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hq : q = densityCurve s) :
    Tendsto (fun n : ℕ => (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (q - s ^ 3)) ∧
    Tendsto (fun n : ℕ => (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (q - s ^ 3))
```

### Questions 2–4: threshold linear stability and consequences (`PROOF.md`)

`unified_linear_stability` proves $`k_\ell(G)\ge n^2/8+cD(G)-Cn`$ uniformly for all odd $`7\le\ell\le c_0 n`$ at $`e(G)=\lfloor n^2/4\rfloor+1`$. Its specializations give `threshold_linear_stability` (`PROOF.md` Main Theorem), `threshold_qualitative_stability` (Question 2), `threshold_above_compatible_family` (Question 3) and `threshold_palette_linear_error` (Question 4).

**Lean excerpt**

```lean
theorem threshold_linear_stability :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (n : ℝ) ^ 2 / 8 + c * (twoCliqueEditDist G : ℝ) - C * (n : ℝ) ≤
          (maxCompatible G 7 : ℝ)

theorem threshold_palette_linear_error :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (n : ℕ), 4 ≤ n →
        |(chiS7 n (n ^ 2 / 4 + 1) : ℝ) - (n : ℝ) ^ 2 / 8| ≤ C * (n : ℝ)
```

### Exact odd-cycle threshold and extremal characterization (`EXACT.md`)

`exact_odd_cycle_threshold` establishes both exact minima $`E-\binom{q+1}{2}`$ and characterizes every optimizer via `IsExtremalTwoBlockGraph G p q E` for all sufficiently large $`n`$, odd $`7\le\ell\le cn`$, and $`1\le j\le cn`$. `exact_one_extra_edge_threshold` and `exact_seven_cycle_one_extra_edge` derive the closed form at $`E=\lfloor n^2/4\rfloor+1`$ for both exact-edge (`M7`, `chiS7`) and at-least-edge formulations.

**Lean excerpt**

```lean
theorem exact_odd_cycle_threshold :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (n ℓ j : ℕ), n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c * (n : ℝ) →
        1 ≤ j → (j : ℝ) ≤ c * (n : ℝ) →
        let E := n ^ 2 / 4 + j
        ∀ p q : ℕ, p + q = n - 1 → q ≤ p → E ≤ twoBlockCapacity p q →
          (∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → p ≤ p') →
          minMaxCompatibleGe n E ℓ = E - (q + 1).choose 2 ∧
          minRainbowPaletteGe n E ℓ = E - (q + 1).choose 2 ∧
          (∀ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card →
            (maxCompatible G ℓ = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E)) ∧
          (∀ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card →
            (minRainbowColors G ℓ = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E))
```

## Module layout

- **Core, density & constructions:** [`RainbowSevenCycleDefs.lean`](../../lean/Conjectures/RainbowSevenCycleDefs.lean), [`RainbowSevenCycleCombinatorics.lean`](../../lean/Conjectures/RainbowSevenCycleCombinatorics.lean), [`RainbowSevenCycleJointClique.lean`](../../lean/Conjectures/RainbowSevenCycleJointClique.lean), [`RainbowSevenCycleCutVertex.lean`](../../lean/Conjectures/RainbowSevenCycleCutVertex.lean), [`RainbowSevenCycleFiveClique.lean`](../../lean/Conjectures/RainbowSevenCycleFiveClique.lean), [`RainbowSevenCycleWalkClocks.lean`](../../lean/Conjectures/RainbowSevenCycleWalkClocks.lean), [`RainbowSevenCycleWalkCore.lean`](../../lean/Conjectures/RainbowSevenCycleWalkCore.lean), [`RainbowSevenCycleDensity.lean`](../../lean/Conjectures/RainbowSevenCycleDensity.lean).
- **Spectral cleaning (Q5):** [`RainbowSevenCycleSpectralLimit.lean`](../../lean/Conjectures/RainbowSevenCycleSpectralLimit.lean), [`RainbowSevenCycleCleaning.lean`](../../lean/Conjectures/RainbowSevenCycleCleaning.lean).
- **Unified stability (Q2–Q4 & `EXACT.md` §2):** [`RainbowSevenCycleStabHelpers.lean`](../../lean/Conjectures/RainbowSevenCycleStabHelpers.lean), [`RainbowSevenCycleStabBipFam.lean`](../../lean/Conjectures/RainbowSevenCycleStabBipFam.lean), [`RainbowSevenCycleBipartite.lean`](../../lean/Conjectures/RainbowSevenCycleBipartite.lean), [`RainbowSevenCycleStabVar.lean`](../../lean/Conjectures/RainbowSevenCycleStabVar.lean), [`RainbowSevenCycleQualStab.lean`](../../lean/Conjectures/RainbowSevenCycleQualStab.lean), [`RainbowSevenCycleStabCorePaths.lean`](../../lean/Conjectures/RainbowSevenCycleStabCorePaths.lean), [`RainbowSevenCycleStabPaths.lean`](../../lean/Conjectures/RainbowSevenCycleStabPaths.lean), [`RainbowSevenCycleStabCharge.lean`](../../lean/Conjectures/RainbowSevenCycleStabCharge.lean), [`RainbowSevenCycleStabCore.lean`](../../lean/Conjectures/RainbowSevenCycleStabCore.lean), [`RainbowSevenCycleLinearStab.lean`](../../lean/Conjectures/RainbowSevenCycleLinearStab.lean).
- **Exact threshold & extremal classification (`EXACT.md`):** [`RainbowSevenCycleExactHelpers.lean`](../../lean/Conjectures/RainbowSevenCycleExactHelpers.lean), [`RainbowSevenCycleExactSetup.lean`](../../lean/Conjectures/RainbowSevenCycleExactSetup.lean), [`RainbowSevenCycleExactLabel.lean`](../../lean/Conjectures/RainbowSevenCycleExactLabel.lean), [`RainbowSevenCycleExactRemoval.lean`](../../lean/Conjectures/RainbowSevenCycleExactRemoval.lean), [`RainbowSevenCycleExactBoundAux.lean`](../../lean/Conjectures/RainbowSevenCycleExactBoundAux.lean), [`RainbowSevenCycleExactBoundParts.lean`](../../lean/Conjectures/RainbowSevenCycleExactBoundParts.lean), [`RainbowSevenCycleExactBound.lean`](../../lean/Conjectures/RainbowSevenCycleExactBound.lean), [`RainbowSevenCycleExactCrossing.lean`](../../lean/Conjectures/RainbowSevenCycleExactCrossing.lean).
- **Root assembly:** [`RainbowSevenCycle.lean`](../../lean/Conjectures/RainbowSevenCycle.lean).

## Coverage

Complete and unconditional across all 29 modules (335 audited public declarations, standard axioms only, zero `SimpleGraph.Regularity` imports, zero external hypotheses left undischarged).
