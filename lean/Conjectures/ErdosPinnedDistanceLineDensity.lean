import Conjectures.ErdosPinnedDistanceIncidencePlane

/-! The finite incidence error and the asymptotic line-density gain in Appendix A. -/

namespace ErdosPinnedDistances
open Filter
noncomputable section

/-- Choosing the grid width at the nineteenth root converts the integer-width
estimate into the error term of Appendix A. -/
private theorem exists_incidence_width (n : ℕ) (hn : 0 < n) :
    ∃ b : ℕ, 0 < b ∧ b ^ 19 ≤ n ∧ ∀ E : ℝ, (b : ℝ) * E ^ 2 ≤ 1060 * (n : ℝ) ^ 4 →
      E ≤ 47 * (n : ℝ) ^ (2 - 1 / 38 : ℝ) := by
  let x : ℝ := n
  let w := x ^ (1 / 19 : ℝ)
  let b := ⌊w⌋₊
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hxpos : 0 < x := by linarith
  have hw : 1 ≤ w := Real.one_le_rpow hx (by norm_num)
  have hb : 0 < b := Nat.floor_pos.mpr hw
  have root : w ^ 19 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have hbn : (b : ℝ) ^ 19 ≤ (n : ℝ) := calc
    _ ≤ w ^ 19 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith : 0 ≤ w)) 19
    _ = (n : ℝ) := root
  refine ⟨b, hb, by exact_mod_cast hbn, ?_⟩
  intro E hE
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hw' : w ≤ 2 * (b : ℝ) := by linarith [Nat.lt_floor_add_one w]
  let y := x ^ (2 - 1 / 38 : ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hxpos _
  have ident : w * y ^ 2 = x ^ 4 := by
    dsimp [w, y]
    rw [← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
    norm_num
  change (b : ℝ) * E ^ 2 ≤ 1060 * x ^ 4 at hE
  change E ≤ 47 * y
  by_contra! hlarge
  have hsq : (47 * y) ^ 2 < E ^ 2 := by gcongr
  have hscaled := mul_lt_mul_of_pos_left hsq (by linarith : 0 < w)
  have hupper := mul_le_mul_of_nonneg_right hw' (sq_nonneg E)
  nlinarith only [hscaled, hupper, hE, ident, mul_pos (by linarith : 0 < w) (sq_pos_of_pos hy)]

/-- Uniform finite error for the ordered mixed incidences on any planar line,
with the exponent stated in Appendix A. -/
theorem mixedLine_power_saving_rpow (P : Finset Plane) (o : Plane) {v : Plane}
    (hv : v ≠ 0) (hn : 0 < P.card) :
    mixedLineIncidences P (carrierSites P o v) ≤ 47 * (P.card : ℝ) ^ (2 - 1 / 38 : ℝ) := by
  obtain ⟨b, hb, hbn, bound⟩ := exists_incidence_width _ hn
  exact bound _ (mixedLine_power_saving P o hv hb hbn)

/-- The finite line contribution to the global pinned-distance count, with
all lower-order terms retained. -/
theorem collinear_pinned_count_lower_bound {P T : Finset Plane} (hP : NoFourCocircular P)
    (hTP : T ⊆ P) (hT : Collinear ℝ (T : Set Plane)) (hn : 0 < P.card) :
    2 * pairMass P + pairMass T - 47 * (P.card : ℝ) ^ (2 - 1 / 38 : ℝ) ≤ 6 * totalCount P := by
  obtain ⟨b, hb, hbn, bound⟩ := exists_incidence_width _ hn
  obtain ⟨E, _, hE, hcharge⟩ := collinear_slack_power_saving hP hTP hT hb hbn
  linarith [bound E hE]

/-- For a line containing a fraction α of the sites, every gain strictly below
α²/6 over one third holds uniformly for the average and some pin. -/
theorem collinear_density_gain {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      ∀ T ⊆ P, Collinear ℝ (T : Set Plane) → α * P.card ≤ T.card →
        (1 / 3 + α ^ 2 / 6 - ε) * (P.card : ℝ) ^ 2 < totalCount P ∧
        ∃ p ∈ P, (1 / 3 + α ^ 2 / 6 - ε) * P.card < pinnedCount P p := by
  have lim := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 38 : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_lt_const (by linarith : 0 < ε / 9))
  refine ⟨max 1 N, ?_⟩
  intro P hsize hP T hTP hT hden
  let n : ℝ := P.card
  let m : ℝ := T.card
  have hn : 1 ≤ P.card := (le_max_left ..).trans hsize
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hn
  have hnpos : 0 < n := by linarith
  have hm : m ≤ n := Nat.cast_le.mpr (Finset.card_le_card hTP)
  have hsq := pow_le_pow_left₀ (mul_nonneg hα hnpos.le) hden 2
  have herr := hN P.card ((le_max_right ..).trans hsize)
  change n ^ (-(1 / 38 : ℝ)) < ε / 9 at herr
  have hid : n ^ 2 * n ^ (-(1 / 38 : ℝ)) = n ^ (2 - 1 / 38 : ℝ) := by
    rw [← Real.rpow_natCast n 2, ← Real.rpow_add hnpos]
    norm_num
  have hlin : n ≤ n ^ (2 - 1 / 38 : ℝ) := by
    nth_rw 1 [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hc := collinear_pinned_count_lower_bound hP hTP hT hn
  change 2 * (n * (n - 1)) + m * (m - 1) - 47 * n ^ (2 - 1 / 38 : ℝ) ≤ 6 * totalCount P at hc
  change (α * n) ^ 2 ≤ m ^ 2 at hsq
  have h := mul_lt_mul_of_pos_left herr (sq_pos_of_pos hnpos)
  rw [hid] at h
  have avg : (1 / 3 + α ^ 2 / 6 - ε) * n ^ 2 < totalCount P := by
    nlinarith only [h, hlin, hm, hsq, hc, mul_pos hε (sq_pos_of_pos hnpos)]
  exact ⟨avg, large_pin_of_mean avg⟩

end
end ErdosPinnedDistances
