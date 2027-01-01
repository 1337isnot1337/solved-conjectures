import Conjectures.PartialCubeProfiles.Newt
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # The potential representation and the decay of the minimiser -/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma ker0_smul {s : ℝ} (hs : 0 ≤ s) (x : Eu d) : ker0 (s • x) = (s ^ 2) ^ (1 - (d : ℝ) / 2) * ker0 x := by
  rw [ker0, ker0, norm_smul, Real.norm_of_nonneg hs, mul_pow, Real.mul_rpow (by positivity) (by positivity)]

lemma ker0_pos {x : Eu d} (hx : x ≠ 0) : 0 < ker0 x := by unfold ker0; positivity

lemma ker0_anti (hd : 3 ≤ d) {x y : Eu d} (hx : x ≠ 0) (h : ‖x‖ ≤ ‖y‖) : ker0 y ≤ ker0 x := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have := norm_pos_iff.2 hx
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h 2) (by linarith)

lemma scale_one (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) : s ^ (d - 2) * (s ^ 2) ^ (1 - (d : ℝ) / 2) = 1 := by
  rw [← Real.rpow_natCast s (d - 2), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_add hs, Nat.cast_sub (by omega)]
  rw [show ((d : ℝ) - ((2 : ℕ) : ℝ)) + ((2 : ℕ) : ℝ) * (1 - (d : ℝ) / 2) = 0 by push_cast; ring, Real.rpow_zero]

lemma kers_le (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (x : Eu d) : kers s x ≤ ker0 x := by
  calc kers s x ≤ s ^ (d - 2) * ker0 (s • x) := mul_le_mul_of_nonneg_left (ker1_le _) (by positivity)
    _ = ker0 x := by rw [ker0_smul hs.le, ← mul_assoc, scale_one hd hs, one_mul]

lemma ptm_bdd : ∃ M, 0 ≤ M ∧ ∀ x : Eu d, |ptm x| ≤ M := bdd_of_supp ptm_cont ptm_supp

/-- The rescaled point mass is bounded by a multiple of the indicator of a ball. -/
lemma ptm_ball {M : ℝ} (hM : ∀ x : Eu d, |ptm x| ≤ M) {s : ℝ} (hs : 0 < s) (x y : Eu d) :
    |s ^ d * ptm (s • (x - y))| ≤ (closedBall x (1 / s)).indicator (fun _ => s ^ d * M) y := by
  by_cases h : y ∈ closedBall x (1 / s)
  · rw [indicator_of_mem h, abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · rw [indicator_of_notMem h]
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le, div_lt_iff₀' hs] at h
    rw [ptm_zero (by rwa [norm_smul, Real.norm_of_nonneg hs.le]), mul_zero, abs_zero]

/-- The total mass of the smoothed point mass. -/
noncomputable def ptI (d : ℕ) : ℝ := ∫ x : Eu d, ptm x

variable [NeZero d]

omit [NeZero d] in
lemma ptm_scale {s : ℝ} (hs : 0 < s) (x : Eu d) : ∫ y, s ^ d * ptm (s • (x - y)) = ptI d := by
  rw [integral_const_mul, integral_sub_left_eq_self (fun y => ptm (s • y)) volume x, Measure.integral_comp_smul]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ptI]
  rw [abs_of_pos (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

omit [NeZero d] in
lemma vol_cb (x : Eu d) {r : ℝ} (hr : 0 ≤ r) : volume.real (closedBall x r) = r ^ d * volume.real (ball (0 : Eu d) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall _ _ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Measure.real]

omit [NeZero d] in
/-- The large scale term vanishes. -/
lemma far_term (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Prof h D ∞) (x : Eu d) :
    Tendsto (fun n : ℕ => ∫ y, h y * ((((n : ℝ) + 1)⁻¹ ^ 2) ^ d * ptm (((n : ℝ) + 1)⁻¹ ^ 2 • (x - y)))) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := ptm_bdd (d := d)
  set V := volume.real (ball (0 : Eu d) 1)
  set A := gA d D
  have hA : 0 ≤ A := gA_nonneg D
  have hl : Tendsto (fun n : ℕ => M * (4 * A + V) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using this.const_mul (M * (4 * A + V))
  refine squeeze_zero_norm (fun n => ?_) hl
  set e := ((n : ℝ) + 1)⁻¹
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set t := e ^ 2
  have ht : 0 < t := by positivity
  set B := closedBall x (1 / t)
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have hsub : B ⊆ ball x (2 / t) := closedBall_subset_ball (by gcongr; norm_num)
  obtain ⟨i1, i2⟩ := H.hom.ball hd x (show 0 < 2 / t by positivity)
  have i3 : IntegrableOn (fun y => h y ^ 2) B := i1.mono_set hsub
  have i4 : ∫ y in B, h y ^ 2 ≤ A * (2 / t) ^ 2 := (setIntegral_mono_set i1 (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE).trans i2
  have hv : volume B < ∞ := measure_closedBall_lt_top
  have i5 : IntegrableOn (fun _ : Eu d => (1 : ℝ)) B := integrableOn_const hv.ne
  -- `h ≤ (e⁻¹ h² + e) / ...`
  have hpt : ∀ y, ‖h y * (t ^ d * ptm (t • (x - y)))‖ ≤ B.indicator (fun y => t ^ d * M * (e⁻¹ * h y ^ 2 + e * 1)) y := fun y => by
    have h1 := ptm_ball hM ht x y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.nonneg y)]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy] at h1 ⊢
      refine (mul_le_mul_of_nonneg_left h1 (H.nonneg y)).trans ?_
      have h2 : h y ≤ e⁻¹ * h y ^ 2 + e * 1 := by
        have h3 : e⁻¹ * h y ^ 2 + e - h y = e⁻¹ * ((h y - e / 2) ^ 2 + 3 / 4 * e ^ 2) := by field_simp; ring
        have : 0 ≤ e⁻¹ * ((h y - e / 2) ^ 2 + 3 / 4 * e ^ 2) := by positivity
        linarith
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · rw [indicator_of_notMem hy] at h1 ⊢
      rw [abs_nonpos_iff.1 h1]; simp
  have i6 : IntegrableOn (fun y => e⁻¹ * h y ^ 2 + e * 1) B := (i3.const_mul _).add (i5.const_mul _)
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hBm).2 (i6.const_mul _)) (ae_of_all _ hpt)).trans ?_
  rw [integral_indicator hBm, integral_const_mul, integral_add (i3.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul, setIntegral_const, vol_cb x (by positivity), smul_eq_mul, mul_one]
  -- arithmetic of the scales
  have e1 : t ^ d * (1 / t) ^ d = 1 := by rw [← mul_pow, mul_one_div_cancel ht.ne', one_pow]
  have e2 : t ^ d * (1 / t) ^ 2 ≤ e ^ 2 := by
    have : t ^ d = t ^ (d - 2) * t ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc, ← mul_pow, mul_one_div_cancel ht.ne', one_pow, mul_one]
    have ht1 : t ≤ 1 := pow_le_one₀ he.le he1
    calc t ^ (d - 2) ≤ t ^ 1 := pow_le_pow_of_le_one ht.le ht1 (by omega)
      _ = e ^ 2 := pow_one _
  have e3 : t ^ d * (e⁻¹ * (A * (2 / t) ^ 2)) ≤ 4 * A * e := by
    have : t ^ d * (e⁻¹ * (A * (2 / t) ^ 2)) = 4 * A * e⁻¹ * (t ^ d * (1 / t) ^ 2) := by ring
    rw [this]
    calc _ ≤ 4 * A * e⁻¹ * e ^ 2 := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 4 * A * e := by field_simp
  have e4 : t ^ d * (e * ((1 / t) ^ d * V)) = V * e := by
    have : t ^ d * (e * ((1 / t) ^ d * V)) = (t ^ d * (1 / t) ^ d) * (V * e) := by ring
    rw [this, e1, one_mul]
  have e5 : t ^ d * (e⁻¹ * ∫ y in B, h y ^ 2) ≤ t ^ d * (e⁻¹ * (A * (2 / t) ^ 2)) := by gcongr
  calc t ^ d * M * (e⁻¹ * (∫ y in B, h y ^ 2) + e * ((1 / t) ^ d * V)) = M * (t ^ d * (e⁻¹ * ∫ y in B, h y ^ 2) + t ^ d * (e * ((1 / t) ^ d * V))) := by ring
    _ ≤ M * (4 * A * e + V * e) := by rw [e4]; exact mul_le_mul_of_nonneg_left (by linarith) hM0
    _ = M * (4 * A + V) * e := by ring

omit [NeZero d] in
/-- The small scale term converges at almost every point. -/
lemma near_term {h : Eu d → ℝ} (hl : LocallyIntegrable h) :
    ∀ᵐ x, Tendsto (fun n : ℕ => ∫ y, h y * (((n : ℝ) + 1) ^ d * ptm (((n : ℝ) + 1) • (x - y)))) atTop (𝓝 (ptI d * h x)) := by
  obtain ⟨M, hM0, hM⟩ := ptm_bdd (d := d)
  set V := volume.real (ball (0 : Eu d) 1)
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure (Eu d))) hl 1] with x hx
  have h1 := hx (fun _ : ℕ => x) _ hδ (Eventually.of_forall fun n => mem_closedBall_self (by positivity))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using h1.const_mul (M * V))
  set s := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  set B := closedBall x (1 / s)
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have c1 : Continuous fun y : Eu d => s ^ d * ptm (s • (x - y)) := continuous_const.mul (ptm_cont.comp (by fun_prop))
  have c2 : HasCompactSupport fun y : Eu d => s ^ d * ptm (s • (x - y)) := by
    refine HasCompactSupport.intro (isCompact_closedBall x (1 / s)) fun y hy => ?_
    have := ptm_ball hM hs x y
    rw [indicator_of_notMem hy] at this; exact abs_nonpos_iff.1 this
  have i1 : Integrable fun y => h y * (s ^ d * ptm (s • (x - y))) :=
    (hl.integrable_smul_left_of_hasCompactSupport c1 c2).congr (ae_of_all _ fun y => by simp [mul_comm])
  have i2 : Integrable fun y => h x * (s ^ d * ptm (s • (x - y))) := (c1.integrable_of_hasCompactSupport c2).const_mul _
  have i3 : IntegrableOn (fun y => ‖h y - h x‖) B :=
    ((hl.integrableOn_isCompact (isCompact_closedBall x _)).sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  rw [← ptm_scale hs x, mul_comm _ (h x), ← integral_const_mul, ← integral_sub i1 i2]
  have hpt : ∀ y, ‖h y * (s ^ d * ptm (s • (x - y))) - h x * (s ^ d * ptm (s • (x - y)))‖ ≤ B.indicator (fun y => s ^ d * M * ‖h y - h x‖) y := fun y => by
    have h1 := ptm_ball hM hs x y
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (s ^ d * _)]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy] at h1 ⊢
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [indicator_of_notMem hy] at h1 ⊢
      rw [abs_nonpos_iff.1 h1]; simp
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hBm).2 (i3.const_mul _)) (ae_of_all _ hpt)).trans (le_of_eq ?_)
  rw [integral_indicator hBm, integral_const_mul, setAverage_eq, vol_cb x (by positivity), smul_eq_mul]
  have hV : V ≠ 0 := (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).ne'
  have e : s ^ d * M = M * V * ((1 / s) ^ d * V)⁻¹ := by rw [one_div, inv_pow]; field_simp
  rw [e, mul_assoc]; simp only [B, V, one_div, Real.norm_eq_abs]

end PartialCubeProfiles
