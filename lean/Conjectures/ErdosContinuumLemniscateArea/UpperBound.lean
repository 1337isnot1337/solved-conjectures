import Conjectures.ErdosContinuumLemniscateArea.Discretize
import Conjectures.ErdosContinuumLemniscateArea.Segment
import Conjectures.ErdosContinuumLemniscateArea.SegmentPotential

/-!
# The quadratic upper bound for the area on a segment

For `0 < c < 1` there is a monic polynomial of positive degree with all zeros in the segment
`[-2 (1 - c), 2 (1 - c)]`, which has capacity `1 - c`, and with `|{|P| ≤ 1}| ≤ 16 π c ^ 2`.
-/

open MeasureTheory Set Metric Filter Topology

namespace ErdosContinuumLemniscateArea

noncomputable section

lemma two_mul_le_log {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := t) (by rwa [abs_of_nonneg h0])
  have h2 := sum_le_hasSum {0} (fun k _ => by positivity) h
  simpa using h2

/-- The entropy inequality that makes the constant in the potential positive. -/
lemma sq_le_entropy {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    t ^ 2 ≤ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := by
  set f : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2 with hf
  have hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f (Real.log (1 + x) - Real.log (1 - x) - 2 * x) x := by
    intro x hx
    have p1 : 1 + x ≠ 0 := by linarith [hx.1]
    have p2 : 1 - x ≠ 0 := by linarith [hx.2]
    have a1 := (hasDerivAt_id x).const_add 1
    have a2 := (hasDerivAt_id x).const_sub 1
    refine (((a1.mul (a1.log p1)).add (a2.mul (a2.log p2))).sub
      ((hasDerivAt_id x).pow 2)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hmono : MonotoneOn f (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    linarith [two_mul_le_log hx'.1 hx'.2]
  have := hmono (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, one_pos⟩) ⟨h0, h1⟩ h0
  simp only [hf, add_zero, sub_zero, Real.log_one] at this
  linarith

/-- **The upper bound on a segment.** -/
theorem area_upper_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ, (∀ i, z i ∈ realSegment (1 - c)) ∧
      volume {w | ‖∏ i, (w - z i)‖ ≤ 1} ≤ ENNReal.ofReal (16 * Real.pi * c ^ 2) := by
  have hπ := Real.pi_pos
  by_cases hc4 : 1 / 4 ≤ c
  · refine ⟨1, one_pos, fun _ => 0, fun _ => ⟨0, ⟨by linarith, by linarith⟩, by simp⟩, ?_⟩
    have h1 : {w : ℂ | ‖∏ _i : Fin 1, (w - 0)‖ ≤ 1} = closedBall 0 1 := by ext w; simp
    rw [h1, volume_closedBall_ofReal _ zero_le_one]
    have h2 : 1 / 16 ≤ c ^ 2 := by nlinarith
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  push Not at hc4
  -- the parameters
  set m := √(c / (1 - c)) with hm
  have hq : 0 < c / (1 - c) := div_pos hc (by linarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 hq
  have hm2 : m ^ 2 = c / (1 - c) := Real.sq_sqrt hq.le
  have hc0 : (1 : ℝ) - c ≠ 0 := by linarith
  have hmc : m ^ 2 * (1 - c) = c := by rw [hm2]; field_simp
  have hm1 : m < 1 := by
    have : m ^ 2 < 1 := by rw [hm2, div_lt_one (by linarith)]; linarith
    nlinarith
  set r := (1 - m) / (1 + m) with hr
  have h1m : 0 < 1 - m := by linarith
  have h1p : 0 < 1 + m := by linarith
  have hr0 : 0 < r := div_pos h1m h1p
  have hr1 : r < 1 := by rw [hr, div_lt_one h1p]; linarith
  have hmr : m = (1 - r) / (1 + r) := by rw [hr]; field_simp; ring
  set b := 1 - 2 * c with hb
  have hb0 : 0 < b := by linarith
  have hb' : b = (1 - c) * ((1 - m) * (1 + m)) := by linear_combination hmc
  have ha : b * (r + r⁻¹) = 2 := by
    rw [hb', hr, inv_div]; field_simp; linear_combination 2 * hmc
  have hrad : b * m * (r⁻¹ - r) = 4 * c := by
    rw [hb', hr, inv_div]; field_simp; linear_combination 4 * hmc
  have hβ : 0 < Real.log b - m * Real.log r := by
    have h1 : Real.log b = Real.log (1 - c) + (Real.log (1 - m) + Real.log (1 + m)) := by
      rw [hb', Real.log_mul hc0 (by positivity), Real.log_mul h1m.ne' h1p.ne']
    have h2 : Real.log r = Real.log (1 - m) - Real.log (1 + m) := Real.log_div h1m.ne' h1p.ne'
    have h3 := sq_le_entropy hm0.le hm1
    have h4 : -m ^ 2 < Real.log (1 - c) := by
      have h5 := Real.log_lt_sub_one_of_pos (inv_pos.2 (show 0 < 1 - c by linarith))
        (fun h => by rw [inv_eq_iff_eq_inv, inv_one] at h; linarith)
      rw [Real.log_inv] at h5
      have h6 : (1 - c)⁻¹ - 1 = m ^ 2 := by rw [hm2]; field_simp; ring
      linarith
    rw [h1, h2]
    linarith
  set ρ := 4 * c / Real.cosh ((Real.log b - m * Real.log r) / m) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (Real.cosh_pos _).le
  have hρc : ρ < 4 * c :=
    div_lt_self (by positivity) (Real.one_lt_cosh.2 (div_pos hβ hm0).ne')
  -- the approximation
  set S : Set ℂ := Complex.ofReal '' Icc (-(2 * b)) 2 with hS
  obtain ⟨n, hn, x, hx, hvol⟩ := exists_prod_small_area (h := fun θ => 1 - m * kern r θ)
    (X := fun θ => ((2 * b * Real.cos θ : ℝ) : ℂ)) (m := m) (a := ((b * (r + r⁻¹) : ℝ) : ℂ)) (S := S)
    (R := 2) (ρ := ρ) (B := ENNReal.ofReal (16 * Real.pi * c ^ 2))
    (continuous_const.sub (continuous_const.mul (continuous_kern hr0 hr1)))
    (fun θ => sub_nonneg.2 (mul_kern_le hr0 hr1 hmr θ))
    (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)) hm0.le
    (fun θ => ⟨_, ⟨by nlinarith [Real.neg_one_le_cos θ], by
      nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]⟩, rfl⟩)
    ⟨_, ⟨by rw [ha]; linarith, ha.le⟩, rfl⟩
    (by rintro _ ⟨s, -, rfl⟩; exact Complex.ofReal_im s)
    (by
      rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h2⟩)
    (fun z hz hzρ => by
      by_contra hcon
      have h1 := segPot_confine hb0 hr0 hr1 hm0 hm1.le hβ.le hz (not_lt.1 hcon)
      rw [hrad] at h1
      exact absurd hzρ (not_lt.2 h1))
    (by
      rw [volume_closedBall_ofReal _ hρ0]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have : ρ ^ 2 < (4 * c) ^ 2 := pow_lt_pow_left₀ hρc hρ0 two_ne_zero
      nlinarith)
  -- translation into the centred segment
  refine ⟨n, hn, fun i => x i - ((2 * c : ℝ) : ℂ), fun i => ?_, ?_⟩
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hx i
    refine ⟨s - 2 * c, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [← h3]; push_cast; rfl
  · have h1 : {w | ‖∏ i, (w - (x i - ((2 * c : ℝ) : ℂ)))‖ ≤ 1} =
        (fun w => w + ((2 * c : ℝ) : ℂ)) ⁻¹' {w | ‖∏ i, (w - x i)‖ ≤ 1} := by
      ext w
      have : ∀ i, w - (x i - ((2 * c : ℝ) : ℂ)) = w + ((2 * c : ℝ) : ℂ) - x i := fun i => by ring
      simp only [this, mem_ofPred_eq, mem_preimage]
    rw [h1, measure_preimage_add_right]
    exact hvol.le

end

end ErdosContinuumLemniscateArea
