import Conjectures.RainbowSevenCycleCleaning
import Conjectures.RainbowSevenCycleDensity
import Conjectures.RainbowSevenCycleLinearStab
import Conjectures.RainbowSevenCycleExactCrossing

/-!
# The Seven-Cycle Case of the Maximal Anti-Ramsey Conjecture (Questions 1–5 & Exact Threshold)

Unconditional, zero-sorry, zero-custom-axiom formalization of all results in
`results/rainbow-seven-cycle/`:

1. **Question 5 (`CLEANING.md`) — Cleaning without Szemerédi's regularity lemma**:
   - `scarce_walks_lemma`: spectral coordinates + Prokhorov compactness + `L²` kernel +
     dyadic martingale convergence (zero `SimpleGraph.Regularity` imports).
   - `walk_to_cycle_cleaning`: maximal edge-disjoint scarce-walk deletion converts closed
     7-walks in the cleaned subgraph into simple 7-cycles in `G`.

2. **Question 1 (`WALKS.md`) — Sharp density curve above `1/4`**:
   - `weighted_walk_theorem`: unconditional weighted walk bound `Q - T` via Plasma AI
     Theorem 2.1 (proved unconditionally in `RainbowSevenCycleJointClique`), discrete
     geometric clocks (`RainbowSevenCycleWalkClocks`), and scaling induction
     (`RainbowSevenCycleWalkCore`).
   - `exists_unique_density_param`: unique `s ∈ (0, 1/2)` with `q = 1/2 - 3s² + 4s³`.
   - `sharp_seven_cycle_density_curve`: both `M(n, ⌊q n²⌋) / n²` and
     `χ_S(n, ⌊q n²⌋, C_7) / n²` converge to `q - s³` for every `1/4 < q < 1/2`.

3. **Questions 2, 3, 4 (`PROOF.md`) — Threshold linear stability and consequences**:
   - `unified_linear_stability`: `k_ℓ(G) ≥ n²/8 + c D(G) - C n` for all odd `7 ≤ ℓ ≤ c₀ n`
     and `e(G) = ⌊n²/4⌋ + 1`.
   - `threshold_linear_stability`: `k_7(G) ≥ n²/8 + c D(G) - C n` (`PROOF.md` Main Theorem).
   - `threshold_qualitative_stability`: near-extremal rainbow `C_7` graphs are `o(n²)`-close
     to two balanced cliques (Question 2).
   - `threshold_above_compatible_family`: `k_7(G) ≥ n²/8 - C n` for all `e(G) > ⌊n²/4⌋`
     (Question 3).
   - `threshold_palette_linear_error`: `|χ_S(n, ⌊n²/4⌋ + 1, C_7) - n²/8| ≤ C n` (Question 4).

4. **Exact odd-cycle threshold and extremal classification (`EXACT.md`)**:
   - `exact_odd_cycle_threshold`: for all odd `7 ≤ ℓ ≤ c n`, `1 ≤ j ≤ c n`,
     `E = ⌊n²/4⌋ + j`, `M_ℓ(n, ≥ E) = χ_S(n, ≥ E, C_ℓ) = E - choose (q + 1) 2`,
     and equality holds for both `k_ℓ(G)` and `χ_ℓ(G)` iff `IsExtremalTwoBlockGraph G p q E`.
   - `exact_one_extra_edge_threshold`: closed form `choose (m + 2) 2 - 1` (`n = 2m`) and
     `choose (m + 2) 2` (`n = 2m + 1`) for `E = ⌊n²/4⌋ + 1`.
   - `exact_seven_cycle_one_extra_edge`: exact equality for both `M7 n (⌊n²/4⌋ + 1)` and
     `chiS7 n (⌊n²/4⌋ + 1)` as well as `minMaxCompatibleGe` and `minRainbowPaletteGe`.
-/

namespace RainbowSevenCycle

open Filter Topology
open scoped Classical

/-! ## 1. Question 1 (`WALKS.md`): Sharp Seven-Cycle Density Curve -/

/-- **Question 1 (`WALKS.md` Main Theorem, unconditional)**:
For every `1/4 < q < 1/2` and the unique `s ∈ (0, 1/2)` with `q = 1/2 - 3s² + 4s³`,
both `M(n, ⌊q n²⌋) / n²` and `χ_S(n, ⌊q n²⌋, C_7) / n²` converge to `q - s³` as `n → ∞`. -/
theorem sharp_seven_cycle_density_curve {q s : ℝ}
    (hq_lo : 1 / 4 < q) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hq : q = densityCurve s) :
    Tendsto (fun n : ℕ => (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (q - s ^ 3)) ∧
    Tendsto (fun n : ℕ => (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (q - s ^ 3)) :=
  sharp_seven_cycle_density_curve_of_cleaning walk_to_cycle_cleaning hq_lo hs0 hs1 hq

/-! ## 2. Questions 2–4 (`PROOF.md`): Linear Stability and Threshold Consequences -/

/-- **Unified Linear Stability (`PROOF.md` + `EXACT.md` §2, unconditional)**:
there exist `c₀, c, C > 0` such that for all `n`, all odd `7 ≤ ℓ ≤ c₀ n`, and every
`n`-vertex graph `G` with `⌊n²/4⌋ + 1` edges, `n²/8 + c D(G) - C n ≤ k_ℓ(G)`. -/
theorem unified_linear_stability : UnifiedLinearStabilityProp :=
  unified_linear_stability_of_cleaning walk_to_cycle_cleaning

/-- **`PROOF.md` Main Theorem (Threshold Linear Stability for `C_7`, unconditional)**:
there exist `c, C > 0` such that every `n`-vertex graph `G` with `⌊n²/4⌋ + 1` edges
satisfies `n²/8 + c D(G) - C n ≤ k_7(G)`. -/
theorem threshold_linear_stability :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (n : ℝ) ^ 2 / 8 + c * (twoCliqueEditDist G : ℝ) - C * (n : ℝ) ≤
          (maxCompatible G 7 : ℝ) :=
  threshold_linear_stability_of_cleaning walk_to_cycle_cleaning

/-- **Question 2 (`PROOF.md` §6, unconditional)**:
any `n`-vertex graph with `⌊n²/4⌋ + 1` edges and `χ_7(G) ≤ (1/8 + δ) n²` is within
`ε n²` edge edits of two vertex-disjoint cliques of sizes `n/2 ± ε n`. -/
theorem threshold_qualitative_stability :
    ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (minRainbowColors G 7 : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2 →
        ∃ A : Finset (Fin n),
          (editDistToTwoCliques G A : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
          |(A.card : ℝ) - (n : ℝ) / 2| ≤ ε * (n : ℝ) :=
  threshold_qualitative_stability_of_cleaning walk_to_cycle_cleaning

/-- **Question 3 (`PROOF.md` §6, unconditional)**:
every `n`-vertex graph with strictly more than `⌊n²/4⌋` edges satisfies
`k_7(G) ≥ n²/8 - C n`. -/
theorem threshold_above_compatible_family :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        n ^ 2 / 4 < G.edgeFinset.card →
        (n : ℝ) ^ 2 / 8 - C * (n : ℝ) ≤ (maxCompatible G 7 : ℝ) :=
  threshold_above_compatible_family_of_cleaning walk_to_cycle_cleaning

/-- **Question 4 (`PROOF.md` §6, unconditional)**:
`χ_S(n, ⌊n²/4⌋ + 1, C_7) = n²/8 + O(n)` for all `n ≥ 4`. -/
theorem threshold_palette_linear_error :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (n : ℕ), 4 ≤ n →
        |(chiS7 n (n ^ 2 / 4 + 1) : ℝ) - (n : ℝ) ^ 2 / 8| ≤ C * (n : ℝ) :=
  threshold_palette_linear_error_of_cleaning walk_to_cycle_cleaning

/-! ## 3. Exact Odd-Cycle Threshold and Extremal Classification (`EXACT.md`) -/

/-- **`EXACT.md` Main Theorem (unconditional)**:
for all `n ≥ n₀`, odd `7 ≤ ℓ ≤ c n`, `1 ≤ j ≤ c n`, `E = ⌊n²/4⌋ + j`, and the minimal
`p ≥ q` with `p + q = n - 1` and `twoBlockCapacity p q ≥ E`:
1. `minMaxCompatibleGe n E ℓ = E - (q + 1).choose 2`,
2. `minRainbowPaletteGe n E ℓ = E - (q + 1).choose 2`,
3. for every `G` with `e(G) ≥ E`, `k_ℓ(G) = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E`,
4. for every `G` with `e(G) ≥ E`, `χ_ℓ(G) = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E`. -/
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
            (minRainbowColors G ℓ = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E)) :=
  exact_odd_cycle_threshold_of_stability unified_linear_stability

/-- **`EXACT.md` One-Extra-Edge Corollary (`j = 1`, unconditional)**:
for all `n ≥ n₀` and odd `7 ≤ ℓ ≤ c n`, at `E = ⌊n²/4⌋ + 1`:
`minMaxCompatibleGe n E ℓ = minRainbowPaletteGe n E ℓ = choose (n/2 + 2) 2 - 1` (if `n` even)
or `choose (n/2 + 2) 2` (if `n` odd). -/
theorem exact_one_extra_edge_threshold :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (n ℓ : ℕ), n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c * (n : ℝ) →
        let E := n ^ 2 / 4 + 1
        let target := if Even n then (n / 2 + 2).choose 2 - 1 else (n / 2 + 2).choose 2
        minMaxCompatibleGe n E ℓ = target ∧ minRainbowPaletteGe n E ℓ = target :=
  exact_one_extra_edge_threshold_of_stability unified_linear_stability

/-- **Exact `C_7` threshold for both exact-edge (`M7`, `chiS7`) and at-least-edge
(`minMaxCompatibleGe`, `minRainbowPaletteGe`) formulations at `E = ⌊n²/4⌋ + 1` (`EXACT.md`)**. -/
theorem exact_seven_cycle_one_extra_edge :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let E := n ^ 2 / 4 + 1
      let target := if Even n then (n / 2 + 2).choose 2 - 1 else (n / 2 + 2).choose 2
      M7 n E = target ∧ chiS7 n E = target ∧
      minMaxCompatibleGe n E 7 = target ∧ minRainbowPaletteGe n E 7 = target := by
  obtain ⟨c, n₀, hc, hmain⟩ := exact_odd_cycle_threshold
  refine ⟨max n₀ (max (Nat.ceil (7 / c) + 1) 10), ?_⟩
  intro n hn E target
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn10 : 10 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnc : Nat.ceil (7 / c) + 1 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h7c : (7 : ℝ) ≤ c * (n : ℝ) := by
    have h1 : 7 / c ≤ (Nat.ceil (7 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (7 / c) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (7 / c) ≤ n)
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (le_of_lt hc)
    have hsimp : c * (7 / c) = 7 := mul_div_cancel₀ 7 (ne_of_gt hc)
    linarith
  have h1c : (1 : ℝ) ≤ c * (n : ℝ) := by linarith
  -- Obtain the minimal `(p, q)` for `j = 1` and deduce the exact-edge equality from the extremal witness
  have hfrom_pq : ∀ (p q : ℕ), p + q = n - 1 → q ≤ p → E ≤ twoBlockCapacity p q →
      (∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → p ≤ p') →
      E - (q + 1).choose 2 = target →
      M7 n E = target ∧ chiS7 n E = target ∧
      minMaxCompatibleGe n E 7 = target ∧ minRainbowPaletteGe n E 7 = target := by
    intro p q hpq hqp hcap hmin hteq
    have hres := hmain n 7 1 hn0 le_rfl ⟨3, rfl⟩ (by simpa using h7c) le_rfl (by simpa using h1c) p q hpq hqp hcap hmin
    rw [hteq] at hres
    have hne_ge : {k : ℕ | ∃ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card ∧ maxCompatible G 7 = k}.Nonempty := by
      have hcard : ∀ G : SimpleGraph (Fin n), (∀ u v : Fin n, u ≠ v → G.Adj u v) →
          G.edgeFinset.card = n.choose 2 := fun G hG => by
        rw [← inducedEdgeFinset_univ G, card_inducedEdgeFinset_clique (fun u _ v _ h => hG u v h)]
        simp
      have hsub : E ≤ n.choose 2 := by
        have h2ch : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          rcases Nat.even_mul_pred_self n with ⟨r, hr⟩
          omega
        have hdiv : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le _ _
        have hquad : n ^ 2 + 4 ≤ 2 * (n * (n - 1)) := by
          obtain ⟨k, hk⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
          have hsub1 : n - 1 = k + 9 := by omega
          rw [hsub1, hk]; nlinarith
        dsimp only [E]; omega
      exact ⟨maxCompatible (⊤ : SimpleGraph (Fin n)) 7, ⊤,
        by rw [hcard ⊤ (fun _ _ h => h)]; exact hsub, rfl⟩
    obtain ⟨G₀, hG₀E, hG₀k⟩ := Nat.sInf_mem hne_ge
    change maxCompatible G₀ 7 = minMaxCompatibleGe n E 7 at hG₀k
    have hG₀k_eq : maxCompatible G₀ 7 = target := hG₀k.trans hres.1
    have hG₀_ext : IsExtremalTwoBlockGraph G₀ p q E := (hres.2.2.1 G₀ hG₀E).mp hG₀k_eq
    have hG₀_card : G₀.edgeFinset.card = E := hG₀_ext.1
    have hG₀_chi : minRainbowColors G₀ 7 = target := (hres.2.2.2 G₀ hG₀E).mpr hG₀_ext
    have hM7_le : M7 n E ≤ target := Nat.sInf_le ⟨G₀, hG₀_card, hG₀k_eq⟩
    have hchi7_le : chiS7 n E ≤ target := Nat.sInf_le ⟨G₀, hG₀_card, hG₀_chi⟩
    have hM7_ge : target ≤ M7 n E := by
      have hne_eq : {k : ℕ | ∃ G : SimpleGraph (Fin n),
          G.edgeFinset.card = E ∧ maxCompatible G 7 = k}.Nonempty :=
        ⟨target, G₀, hG₀_card, hG₀k_eq⟩
      obtain ⟨G₁, hG₁card, hG₁k⟩ := Nat.sInf_mem hne_eq
      change maxCompatible G₁ 7 = M7 n E at hG₁k
      rw [← hres.1, ← hG₁k]
      exact Nat.sInf_le ⟨G₁, le_of_eq hG₁card.symm, rfl⟩
    have hchi7_ge : target ≤ chiS7 n E := by
      have hne_eq : {k : ℕ | ∃ G : SimpleGraph (Fin n),
          G.edgeFinset.card = E ∧ minRainbowColors G 7 = k}.Nonempty :=
        ⟨target, G₀, hG₀_card, hG₀_chi⟩
      obtain ⟨G₁, hG₁card, hG₁chi⟩ := Nat.sInf_mem hne_eq
      change minRainbowColors G₁ 7 = chiS7 n E at hG₁chi
      rw [← hres.2.1, ← hG₁chi]
      exact Nat.sInf_le ⟨G₁, le_of_eq hG₁card.symm, rfl⟩
    exact ⟨le_antisymm hM7_le hM7_ge, le_antisymm hchi7_le hchi7_ge, hres.1, hres.2.1⟩
  by_cases hev : Even n
  · rcases hev with ⟨m, hm⟩
    have hdiv : n ^ 2 / 4 = m * m := by
      have : n ^ 2 = 4 * (m * m) := by subst hm; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have hcap1 : E ≤ twoBlockCapacity (m + 1) (m - 2) := by
      have hc1 := exact_capacity_even m 1 (by omega)
      have hq : m - 1 - 1 = m - 2 := by omega
      rw [hq] at hc1; dsimp only [E]; rw [hdiv, hc1]; omega
    have hmin : ∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → m + 1 ≤ p' := by
      intro p' q' hpq' hqp' hcap'
      by_contra hlt
      have hp' : p' = m := by omega
      have hq' : q' = m - 1 := by omega
      have hc0 := exact_capacity_even m 0 (by omega)
      simp only [add_zero, Nat.sub_zero] at hc0
      rw [hp', hq', hc0] at hcap'; dsimp only [E] at hcap'; rw [hdiv] at hcap'; omega
    refine hfrom_pq (m + 1) (m - 2) (by omega) (by omega) hcap1 hmin ?_
    have hev' : Even n := ⟨m, hm⟩
    dsimp only [target, E]; simp only [hev', ↓reduceIte]
    have hhalf : n / 2 = m := by omega
    have hq : m - 2 + 1 = m - 1 := by omega
    have hn_eq : n = 2 * m := by omega
    rw [hhalf, hq, hn_eq]
    exact exact_one_extra_edge_even m (by omega)
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨m, hm⟩
    have hdiv : n ^ 2 / 4 = m * (m + 1) := by
      have : n ^ 2 = 4 * (m * (m + 1)) + 1 := by subst hm; ring
      rw [this]; omega
    have hcap1 : E ≤ twoBlockCapacity (m + 1) (m - 1) := by
      have hc1 := exact_capacity_odd m 1 (by omega)
      dsimp only [E]; rw [hdiv, hc1]
    have hmin : ∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → m + 1 ≤ p' := by
      intro p' q' hpq' hqp' hcap'
      by_contra hlt
      have hp' : p' = m := by omega
      have hq' : q' = m := by omega
      have hc0 := exact_capacity_odd m 0 (by omega)
      simp only [add_zero, Nat.sub_zero] at hc0
      rw [hp', hq', hc0] at hcap'; dsimp only [E] at hcap'; rw [hdiv] at hcap'; omega
    refine hfrom_pq (m + 1) (m - 1) (by omega) (by omega) hcap1 hmin ?_
    dsimp only [target, E]; simp only [hev, ↓reduceIte]
    have hhalf : n / 2 = m := by omega
    have hq : m - 1 + 1 = m := by omega
    rw [hhalf, hq, hm]
    exact exact_one_extra_edge_odd m (by omega)

end RainbowSevenCycle
