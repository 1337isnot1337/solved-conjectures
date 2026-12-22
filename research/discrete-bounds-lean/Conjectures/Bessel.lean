import Conjectures.BukhIndependentDistancesExt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bukh independent distances: elementary Bessel estimates

Defines the order-zero Bessel function `J₀(t) = (1 / 2π) ∫_0^{2π} cos(t cos θ) dθ` and proves
the elementary bounds used in `planar.md`, `PROOF.md`, and `three.md`:
* `J0_zero : J0 0 = 1`
* `abs_J0_le_one : |J0 t| ≤ 1`
* `J0_nonneg_of_le_one : 0 ≤ t → t ≤ 1 → 0 ≤ J0 t`
* `abs_one_sub_J0_le : |1 - J0 t| ≤ t ^ 2 / 4`
* `abs_J0_le_three_div_sqrt : 1 ≤ t → |J0 t| ≤ 3 / Real.sqrt t`
* `sum_negPart_J0_le_six`: for lacunary distances `d_{j+1} ≥ 4 d_j > 0`, `∑ max 0 (-J0 (d_j * r)) ≤ 6`.
-/

namespace BukhIndependentDistances

open MeasureTheory Set Finset

/-- Order-zero Bessel function as a circle average. -/
noncomputable def J0 (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ)

lemma J0_zero : J0 0 = 1 := by
  unfold J0
  simp [intervalIntegral.integral_const]
  field_simp [Real.pi_pos.ne']

lemma continuous_cos_mul_cos (t : ℝ) : Continuous (fun θ : ℝ => Real.cos (t * Real.cos θ)) :=
  Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)

private lemma abs_circle {a b : ℝ} (t : ℝ) :
    |∫ θ in a..b, Real.cos (t * Real.cos θ)| ≤ 1 * |b - a| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ _
  simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t * Real.cos θ)

lemma abs_J0_le_one (t : ℝ) : |J0 t| ≤ 1 := by
  unfold J0
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi)]
  have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ)| ≤ 1 * |2 * Real.pi - 0| :=
    abs_circle t
  rw [one_mul, sub_zero, abs_of_pos hpi] at hle
  calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ)|
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hpi.le)
    _ = 1 := by field_simp

lemma J0_nonneg_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ J0 t := by
  unfold J0
  have hpi : 0 < 2 * Real.pi := by positivity
  apply mul_nonneg (one_div_nonneg.mpr hpi.le)
  apply intervalIntegral.integral_nonneg hpi.le
  intro θ _
  apply Real.cos_nonneg_of_mem_Icc
  have hc := Real.abs_cos_le_one θ
  have habs : |t * Real.cos θ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith [abs_nonneg (Real.cos θ)]
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

/-- Elementary inequality `1 - cos u ≤ u^2 / 2` for all `u : ℝ`. -/
lemma one_sub_cos_le_sq_div_two (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

/-- Circle average of `cos^2 θ` is `1/2`. -/
lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
  ring

/-- Quadratic bound `|1 - J₀(t)| ≤ t^2 / 4` (used in `three.md` Section 3). -/
lemma abs_one_sub_J0_le (t : ℝ) : |1 - J0 t| ≤ t ^ 2 / 4 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hnonneg : 0 ≤ 1 - J0 t := by
    have := (abs_le.mp (abs_J0_le_one t)).2
    linarith
  rw [abs_of_nonneg hnonneg]
  have heq : 1 - J0 t =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (t * Real.cos θ)) := by
    unfold J0
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_cos_mul_cos t).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_sub]
    field_simp
  rw [heq]
  have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (t * Real.cos θ)) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (t ^ 2 / 2) * Real.cos θ ^ 2 := by
    apply intervalIntegral.integral_mono_on hpi.le
    · exact intervalIntegrable_const.sub ((continuous_cos_mul_cos t).intervalIntegrable _ _)
    · exact (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    · intro θ _
      calc 1 - Real.cos (t * Real.cos θ)
          ≤ (t * Real.cos θ) ^ 2 / 2 := one_sub_cos_le_sq_div_two _
        _ = (t ^ 2 / 2) * Real.cos θ ^ 2 := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_sq_two_pi] at hle
  calc (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (t * Real.cos θ))
      ≤ (1 / (2 * Real.pi)) * ((t ^ 2 / 2) * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hpi.le)
    _ = t ^ 2 / 4 := by field_simp; ring

/-- Symmetry reduction of `J0` to `[0, π]`. -/
lemma J0_eq_pi_avg (t : ℝ) :
    J0 t = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) := by
  unfold J0
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
    ((continuous_cos_mul_cos t).intervalIntegrable _ _)
    ((continuous_cos_mul_cos t).intervalIntegrable _ _)).symm
  rw [hsplit]
  have hsym : ∫ θ in Real.pi..(2 * Real.pi), Real.cos (t * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun θ => Real.cos (t * Real.cos θ)) (a := (0 : ℝ)) (b := Real.pi) (2 * Real.pi)
    have hEq : (fun θ => Real.cos (t * Real.cos (2 * Real.pi - θ))) =
        (fun θ => Real.cos (t * Real.cos θ)) := by
      funext θ; rw [Real.cos_two_pi_sub]
    rw [hEq] at hsub
    have h1 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have h2 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [h1, h2] at hsub
    exact hsub.symm
  rw [hsym]
  ring

private lemma middle_integral {t δ : ℝ} (htpos : 0 < t) (hδ_pos : 0 < δ)
    (hδ_lt_half_pi : δ < Real.pi / 2) :
    |∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ)| ≤ 4 / (t * Real.sin δ) := by
  have hcont := continuous_cos_mul_cos t
  have hδ_le_sub : δ ≤ Real.pi - δ := by linarith
  have hsin_pos : ∀ θ ∈ uIcc δ (Real.pi - δ), 0 < Real.sin θ := by
    intro θ hθ
    rw [uIcc_of_le hδ_le_sub] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδ_pos hθ.1) (lt_of_le_of_lt hθ.2 (by linarith))
  let u : ℝ → ℝ := fun θ => -(1 / (t * Real.sin θ))
  let u' : ℝ → ℝ := fun θ => Real.cos θ / (t * Real.sin θ ^ 2)
  let v : ℝ → ℝ := fun θ => Real.sin (t * Real.cos θ)
  let v' : ℝ → ℝ := fun θ => -(t * Real.sin θ) * Real.cos (t * Real.cos θ)
  have hu : ∀ θ ∈ uIcc δ (Real.pi - δ), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
    have hts : t * Real.sin θ ≠ 0 := mul_ne_zero htpos.ne' hs
    have h1 : HasDerivAt (fun x => t * Real.sin x) (t * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul t
    have h2 := (h1.inv hts).neg
    convert h2 using 1
    · funext x; simp [u]
    · simp only [u']; field_simp [hs, htpos.ne']
  have hv : ∀ θ ∈ uIcc δ (Real.pi - δ), HasDerivAt v (v' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => t * Real.cos x) (t * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul t
    convert (Real.hasDerivAt_sin (t * Real.cos θ)).comp θ h1 using 1
    · rfl
    · simp only [v']; ring
  have hu'_cont : ContinuousOn u' (uIcc δ (Real.pi - δ)) := by
    apply ContinuousOn.div Real.continuous_cos.continuousOn
    · exact (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn
    · intro θ hθ; exact mul_ne_zero htpos.ne' (pow_ne_zero 2 (hsin_pos θ hθ).ne')
  have hv'_cont : ContinuousOn v' (uIcc δ (Real.pi - δ)) :=
    ((continuous_const.mul Real.continuous_sin).neg.mul hcont).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
  have hprod : Set.EqOn (fun θ => u θ * v' θ) (fun θ => Real.cos (t * Real.cos θ))
      (uIcc δ (Real.pi - δ)) := by
    intro θ hθ
    have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
    simp only [u, v']
    field_simp [hs, htpos.ne']
  rw [intervalIntegral.integral_congr hprod] at hibp
  rw [hibp]
  have hsin_sym : Real.sin (Real.pi - δ) = Real.sin δ := Real.sin_pi_sub δ
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
  have hbdry : |u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ| ≤ 2 / (t * Real.sin δ) := by
    have h1 : |u (Real.pi - δ) * v (Real.pi - δ)| ≤ 1 / (t * Real.sin δ) := by
      simp only [u, v, hsin_sym, abs_mul, abs_neg]
      rw [abs_of_pos (one_div_pos.mpr (mul_pos htpos hsin_δ_pos))]
      calc (1 / (t * Real.sin δ)) * |Real.sin (t * Real.cos (Real.pi - δ))|
          ≤ (1 / (t * Real.sin δ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 1 / (t * Real.sin δ) := mul_one _
    have h2 : |u δ * v δ| ≤ 1 / (t * Real.sin δ) := by
      simp only [u, v, abs_mul, abs_neg]
      rw [abs_of_pos (one_div_pos.mpr (mul_pos htpos hsin_δ_pos))]
      calc (1 / (t * Real.sin δ)) * |Real.sin (t * Real.cos δ)|
          ≤ (1 / (t * Real.sin δ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 1 / (t * Real.sin δ) := mul_one _
    calc |u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ|
        ≤ |u (Real.pi - δ) * v (Real.pi - δ)| + |u δ * v δ| := abs_sub _ _
      _ ≤ 1 / (t * Real.sin δ) + 1 / (t * Real.sin δ) := add_le_add h1 h2
      _ = 2 / (t * Real.sin δ) := by ring
  -- Bound `|∫_δ^{π-δ} u' v| ≤ ∫_δ^{π-δ} |cos θ| / (t sin^2 θ) ≤ 2 / (t sin δ)`
  have hint_bound : |∫ θ in δ..(Real.pi - δ), u' θ * v θ| ≤ 2 / (t * Real.sin δ) := by
    have habs_int : |∫ θ in δ..(Real.pi - δ), u' θ * v θ| ≤
        ∫ θ in δ..(Real.pi - δ), |u' θ| := by
      calc |∫ θ in δ..(Real.pi - δ), u' θ * v θ|
          ≤ ∫ θ in δ..(Real.pi - δ), |u' θ * v θ| :=
            intervalIntegral.abs_integral_le_integral_abs hδ_le_sub
        _ ≤ ∫ θ in δ..(Real.pi - δ), |u' θ| := by
            apply intervalIntegral.integral_mono_on hδ_le_sub
            · exact (hu'_cont.mul (Real.continuous_sin.comp
                (continuous_const.mul Real.continuous_cos)).continuousOn).abs.intervalIntegrable
            · exact hu'_cont.abs.intervalIntegrable
            · intro θ _
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    -- Split at π/2: on [δ, π/2], cos ≥ 0 so |u'| = d/dθ(-1/(t sin θ)); on [π/2, π-δ], cos ≤ 0
    have h1 : δ ≤ Real.pi / 2 := hδ_lt_half_pi.le
    have h2 : Real.pi / 2 ≤ Real.pi - δ := by linarith
    have hsub : Real.pi / 2 ∈ uIcc δ (Real.pi - δ) := by
      rw [uIcc_of_le hδ_le_sub]
      exact ⟨h1, h2⟩
    have habs_split := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := δ) (b := Real.pi / 2) (c := Real.pi - δ)
      ((hu'_cont.mono (uIcc_subset_uIcc_left hsub)).abs.intervalIntegrable)
      ((hu'_cont.mono (uIcc_subset_uIcc_right hsub)).abs.intervalIntegrable)).symm
    have hintL : ∫ θ in δ..(Real.pi / 2), |u' θ| = 1 / (t * Real.sin δ) - 1 / t := by
      have heqL : Set.EqOn (fun θ => |u' θ|) u' (uIcc δ (Real.pi / 2)) := by
        intro θ hθ
        rw [uIcc_of_le h1] at hθ
        have hc : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        exact abs_of_nonneg (div_nonneg hc (by positivity))
      rw [intervalIntegral.integral_congr heqL]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ => hu θ (uIcc_subset_uIcc_left hsub hθ))
        ((hu'_cont.mono (uIcc_subset_uIcc_left hsub)).intervalIntegrable)
      rw [hftc]
      simp only [u, Real.sin_pi_div_two, mul_one]
      ring
    have hintR : ∫ θ in (Real.pi / 2)..(Real.pi - δ), |u' θ| = 1 / (t * Real.sin δ) - 1 / t := by
      have heqR : Set.EqOn (fun θ => |u' θ|) (fun θ => -u' θ) (uIcc (Real.pi / 2) (Real.pi - δ)) := by
        intro θ hθ
        rw [uIcc_of_le h2] at hθ
        have hc : Real.cos θ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
        exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc (by positivity))
      rw [intervalIntegral.integral_congr heqR, intervalIntegral.integral_neg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ => hu θ (uIcc_subset_uIcc_right hsub hθ))
        ((hu'_cont.mono (uIcc_subset_uIcc_right hsub)).intervalIntegrable)
      rw [hftc]
      simp only [u, Real.sin_pi_div_two, hsin_sym, mul_one]
      ring
    have ht_inv_nonneg : 0 ≤ 1 / t := by positivity
    calc |∫ θ in δ..(Real.pi - δ), u' θ * v θ|
        ≤ ∫ θ in δ..(Real.pi - δ), |u' θ| := habs_int
      _ = (1 / (t * Real.sin δ) - 1 / t) + (1 / (t * Real.sin δ) - 1 / t) := by
          rw [habs_split, hintL, hintR]
      _ ≤ 2 / (t * Real.sin δ) := by
          rw [show 2 / (t * Real.sin δ) = 1 / (t * Real.sin δ) + 1 / (t * Real.sin δ) by ring]
          exact add_le_add (sub_le_self _ ht_inv_nonneg) (sub_le_self _ ht_inv_nonneg)
  calc |u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ - ∫ θ in δ..(Real.pi - δ), u' θ * v θ|
      ≤ |u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ| +
          |∫ θ in δ..(Real.pi - δ), u' θ * v θ| := abs_sub _ _
    _ ≤ 2 / (t * Real.sin δ) + 2 / (t * Real.sin δ) := add_le_add hbdry hint_bound
    _ = 4 / (t * Real.sin δ) := by ring

/-- Decay bound `|J₀(t)| ≤ 3 / √t` for `t ≥ 1` (`PROOF.md` Section 4). -/
lemma abs_J0_le_three_div_sqrt {t : ℝ} (ht : 1 ≤ t) : |J0 t| ≤ 3 / Real.sqrt t := by
  have htpos : 0 < t := by linarith
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hsq_ge : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  set δ : ℝ := (Real.sqrt t)⁻¹ with hδ_def
  have hδ_pos : 0 < δ := inv_pos.mpr hsq_pos
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge
  have hδ_lt_half_pi : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hδ_le_sub : δ ≤ Real.pi - δ := by linarith [Real.pi_gt_three]
  rw [J0_eq_pi_avg]
  have hcont := continuous_cos_mul_cos t
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := δ) (c := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := δ) (b := Real.pi - δ) (c := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  -- End intervals each bounded by δ
  have hend1 : |∫ θ in (0 : ℝ)..δ, Real.cos (t * Real.cos θ)| ≤ δ := by
    simpa [abs_of_pos hδ_pos] using abs_circle (a := 0) (b := δ) t
  have hend2 : |∫ θ in (Real.pi - δ)..Real.pi, Real.cos (t * Real.cos θ)| ≤ δ := by
    simpa [show Real.pi - (Real.pi - δ) = δ by ring, abs_of_pos hδ_pos]
      using abs_circle (a := Real.pi - δ) (b := Real.pi) t
  -- Middle interval `[δ, π - δ]` via integration by parts:
  -- `cos(t cos θ) = (-1 / (t sin θ)) * d/dθ [sin(t cos θ)]`
  have hmid := middle_integral htpos hδ_pos hδ_lt_half_pi
  -- Jordan's inequality: `sin δ ≥ 2 * δ / π` for `0 ≤ δ ≤ π / 2`
  have hjordan : 2 * δ / Real.pi ≤ Real.sin δ :=
    by simpa only [div_mul_eq_mul_div] using Real.mul_le_sin hδ_pos.le hδ_lt_half_pi.le
  have hmid2 : 4 / (t * Real.sin δ) ≤ 2 * Real.pi / Real.sqrt t := by
    have h1 : 2 * δ / Real.pi * t ≤ t * Real.sin δ := by nlinarith
    have h2 : 0 < 2 * δ / Real.pi * t := by positivity
    have h3 : 4 / (t * Real.sin δ) ≤ 4 / (2 * δ / Real.pi * t) :=
      div_le_div_of_nonneg_left (by norm_num) h2 h1
    have h4 : 4 / (2 * δ / Real.pi * t) = 2 * Real.pi / Real.sqrt t := by
      rw [hδ_def]
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
      field_simp [hsq_pos.ne', Real.pi_pos.ne']
      nlinarith
    linarith
  -- Combine all three pieces
  have htot : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ)| ≤
      2 * δ + 2 * Real.pi / Real.sqrt t := by
    rw [hsplit1, hsplit2]
    calc |(∫ θ in (0 : ℝ)..δ, Real.cos (t * Real.cos θ)) +
            ((∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ)) +
             ∫ θ in (Real.pi - δ)..Real.pi, Real.cos (t * Real.cos θ))|
        ≤ |∫ θ in (0 : ℝ)..δ, Real.cos (t * Real.cos θ)| +
            (|∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ)| +
             |∫ θ in (Real.pi - δ)..Real.pi, Real.cos (t * Real.cos θ)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ δ + (4 / (t * Real.sin δ) + δ) := add_le_add hend1 (add_le_add hmid hend2)
      _ ≤ 2 * δ + 2 * Real.pi / Real.sqrt t := by linarith
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ)|
      ≤ (1 / Real.pi) * (2 * δ + 2 * Real.pi / Real.sqrt t) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (2 / Real.pi + 2) / Real.sqrt t := by
        rw [hδ_def]; field_simp [Real.pi_pos.ne', hsq_pos.ne']
    _ ≤ 3 / Real.sqrt t := by
        apply div_le_div_of_nonneg_right _ hsq_pos.le
        have : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        linarith

/-- Lacunary negative-part sum bound (`planar.md` Section 2 & `PROOF.md` Section 4):
if `0 < d_0 < ... < d_{k-1}` with `4 * d_j ≤ d_{j+1}`, then for every `r ≥ 0`,
`∑ j, max 0 (-J0 (d j * r)) ≤ 6`. -/
theorem sum_negPart_J0_le_six {k : ℕ} (d : Fin k → ℝ) (hdpos : ∀ j, 0 < d j)
    (hratio : ∀ (j : Fin k) (h : j.1 + 1 < k), 4 * d j ≤ d ⟨j.1 + 1, h⟩) (r : ℝ) (hr : 0 ≤ r) :
    ∑ j : Fin k, max 0 (-J0 (d j * r)) ≤ 6 := by
  -- Monotone geometric growth: for j1 ≤ j2, 4^(j2 - j1) * d j1 ≤ d j2
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [J0_zero]
  have aux := bessel_cost_bound (fun t => -max 0 (-J0 t))
    (by
      intro t h₁ h₂
      rw [max_eq_left (neg_nonpos.mpr (J0_nonneg_of_le_one h₁ h₂)), neg_zero])
    (by
      intro t h₁
      rw [neg_div]
      apply neg_le_neg
      exact max_le (by positivity) ((neg_le_abs _).trans (abs_J0_le_three_div_sqrt h₁.le)))
    d hdpos (fun i h => hratio ⟨i, Nat.lt_of_succ_lt h⟩ h) r h
  rw [Finset.sum_neg_distrib, neg_le_neg_iff] at aux
  exact aux

end BukhIndependentDistances
