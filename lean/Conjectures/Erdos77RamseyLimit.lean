import Conjectures.Erdos77RamseyLimit.Opposite

/-!
# Diagonal Ramsey growth, balanced colourings and stability

Formalization of the written results on Erdős problem 77.  Graphs are finite and simple, and `lg`
is the base-two logarithm.  The existence of the limit of `R(k,k)^{1/k}` is open; it is neither
proved nor assumed here.

* `Covers`, `Ramsey`, `Growth`: cover numbers, Ramsey numbers and the two thresholds `r` and `q`,
  with the binomial upper bound and the random-graph lower bound.
* `Statistics`: the common estimate (`common_estimate`), the tail estimate (`tail_estimate`) and
  the endpoint identities (`cochromatic_endpoints`, `product_endpoints`).
* `Area`, `Series`: the area identity (`area_identity`) and the series test (`series_test`).
* `Balance`: the three equivalent conditions (`comparison_tfae`), the obstruction on intervals
  (`interval_obstruction`) and the transfer of the existence questions (`existence_equivalence`).
* `Weights`: the limits `M_p`, their convexity (`log_Mp_convex`) and the growth bound
  (`growth_bound`).
* `Stability`: the deletion theorem (`deletion_stability`).
* `Diagonal`: graphs attaining the upper diagonal exponent (`diagonal_tfae`, `simultaneous`,
  `imbalance_ge`, `exponents_agree_iff`, `deletion_needed`).
* `Derivative`: the variational formula (`logM_isGreatest`), the one-sided derivatives at zero
  (`corner`, `right_slope_ge`, `not_differentiable`), the separation of near-maximizers
  (`imbalance_liminf`) and a sufficient condition for the limit (`limit_of_flat`).
* `Opposite`: two opposite near-maximizers on whole intervals of orders (`opposite_choices`).
-/

namespace Erdos77RamseyLimit
open Finset Filter Topology

/-- The preliminary extraction at the tolerance `1 / log n` of the written proof.  For a fixed
positive lower bound on `b_p`, the remainder has at least `n / (K (log n) ^ 2)` vertices. -/
theorem extraction_log {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (p : ℝ), θ ≤ (1 + p) / 2 → θ ≤ (1 - p) / 2 →
      c ≤ bp G p → ∃ H : Finset (Fin n), n / (K * lg n ^ 2) ≤ H.card ∧
        ((G.induce (H : Set (Fin n))).indepNum : ℝ) ≤ (1 + 1 / lg n) * xG G ∧
        (chi G : ℝ) ≤ chi (G.induce (H : Set (Fin n)))
          + (n - H.card) / ((1 + 1 / lg n) * xG G) := by
  obtain ⟨κ, K, hκ, hκK, hs⟩ := scale hθ hc
  have hK : 0 < K := hκ.trans_le hκK
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [hs, eventually_ge_atTop 2] with n h hn G p h1 h2 hb
  have := fin_nonempty (show 1 ≤ n by omega)
  have hl : 1 ≤ lg n := by
    have := lg_mono (x := 2) (y := n) (by norm_num) (by exact_mod_cast hn)
    rwa [lg_two] at this
  have hl0 : 0 < lg n := by linarith
  have hx : 0 < xG G := by linarith [one_le_x G]
  have hxK : xG G ≤ K * lg n := (div_le_iff₀ hl0).1 (h G p h1 h2 hb).1.2
  have hε : 0 < 1 / lg n := by positivity
  obtain ⟨H, hH1, hH2⟩ := chi_extract G hε
  have hcard := chi_extract_card G hε hH2
  rw [Fintype.card_fin] at hcard hH2
  refine ⟨H, le_trans ?_ hcard, hH1, hH2⟩
  have e : 1 / lg n / (1 + 1 / lg n) * (n / xG G) = n / ((lg n + 1) * xG G) := by field_simp
  rw [e]
  have h3 : (lg n + 1) * xG G ≤ 2 * K * lg n ^ 2 := by
    calc (lg n + 1) * xG G ≤ (2 * lg n) * (K * lg n) := by gcongr; linarith
      _ = 2 * K * lg n ^ 2 := by ring
  gcongr

/-- The five-cycle and the binomial bound give the classical value `R(3,3) = 6`. -/
theorem R_three_three : R 3 3 = 6 := by
  refine le_antisymm (R_le_choose 2 2) ?_
  refine Nat.succ_le_of_lt ((lt_R_iff 5 2 2).2
    ⟨SimpleGraph.fromRel fun i j : Fin 5 => j = i + 1, ?_, ?_⟩)
  · by_contra hlt
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum
      (G := SimpleGraph.fromRel fun i j : Fin 5 => j = i + 1)
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show 3 ≤ s.card by rw [hs.card_eq]; omega)
    have h1 : ∀ t : Finset (Fin 5), t.card = 3 →
        ¬ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → (b = a + 1 ∨ a = b + 1) := by decide
    refine h1 t hc fun a ha b hb hab => ?_
    exact ((SimpleGraph.fromRel_adj _ _ _).1 (hs.isClique (ht ha) (ht hb) hab)).2
  · by_contra hlt
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum
      (G := SimpleGraph.fromRel fun i j : Fin 5 => j = i + 1)
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show 3 ≤ s.card by rw [hs.card_eq]; omega)
    have h1 : ∀ t : Finset (Fin 5), t.card = 3 →
        ¬ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1) := by decide
    refine h1 t hc fun a ha b hb hab hor => ?_
    exact hs.isIndepSet (ht ha) (ht hb) hab ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, hor⟩)

end Erdos77RamseyLimit
