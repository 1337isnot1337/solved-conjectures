import Conjectures.ErdosContinuumLemniscateArea.Global
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The lower bound for the area in normalized form

The energy inequality closes the estimate of the previous file. If the zeros of `Q` lie in a
connected compact set enclosed by a monic lemniscate, and `Q` has leading constant `exp (-n δ)`,
then `δ` is at most a constant times the square root of the area of `{|Q| ≤ 1}`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {K : Set ℂ} {m n : ℕ} {x : Fin m → ℂ} {y : Fin n → ℂ} {δ ε : ℝ}

/-- The leading constant `exp (-n δ)`. -/
def lead (n : ℕ) (δ : ℝ) : ℝ := Real.exp (-(n * δ))

lemma lead_pos : 0 < lead n δ := Real.exp_pos _

lemma log_lead (hn : 0 < n) : 1 / (n : ℝ) * Real.log ‖(lead n δ : ℂ)‖ = -δ := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.norm_real, Real.norm_of_nonneg lead_pos.le, lead, Real.log_exp]
  field_simp

lemma Encloses.integral_logp_dens (h : Encloses K x) (hn : 0 < n) (hy : ∀ j, y j ∈ K)
    (hε : 0 < ε) :
    ∫ z, logp (lead n δ) y z * dens (1 / m) ε (prodFun 1 x) z =
      (-δ + 1 / m * defect ε) * flux / 2 := by
  have h1 := integral_log_dens (c := 1) (c' := (lead n δ : ℂ)) h.pos hn one_ne_zero
    (by exact_mod_cast lead_pos.ne') hε fun j => h.small _ (hy j)
  rw [log_lead hn, norm_one, Real.log_one, mul_zero, zero_sub, sub_neg_eq_add] at h1
  exact h1

lemma Encloses.defect_div_le (h : Encloses K x) (hε : 0 < ε) :
    0 ≤ 1 / (m : ℝ) * defect ε ∧ 1 / (m : ℝ) * defect ε ≤ ε / 2 := by
  have h0 := defect_nonneg hε
  have h1 := defect_le hε
  have h2 : (1 : ℝ) / m ≤ 1 := by
    rw [div_le_one (by exact_mod_cast h.pos)]; exact_mod_cast h.pos
  have h3 : (0 : ℝ) ≤ 1 / m := by positivity
  exact ⟨mul_nonneg h3 h0, by nlinarith⟩

section

variable (h : Encloses K x) (hn : 0 < n) (hy : ∀ j, y j ∈ K) (hε : 0 < ε)
include h hn hy hε

omit hn hy in
lemma integrable_negMass : Integrable fun z =>
    max 0 (-logp (lead n δ) y z) * dens (1 / m) ε (prodFun 1 x) z :=
  have hG := smoothPot_pot (x := x) h.pos (one_ne_zero (α := ℂ)) hε (1 / m)
  integrable_mul_cont (fun a ρ => integrableOn_zero.sup (integrableOn_logp lead_pos a ρ).neg)
    hG.cont hG.supp

omit hn hy in
lemma integrable_logMass : Integrable fun z =>
    logp (lead n δ) y z * dens (1 / m) ε (prodFun 1 x) z :=
  have hG := smoothPot_pot (x := x) h.pos (one_ne_zero (α := ℂ)) hε (1 / m)
  integrable_mul_cont (integrableOn_logp lead_pos) hG.cont hG.supp

/-- The negative part carries mass comparable to `δ`. -/
lemma negMass_ge (hεδ : ε ≤ δ) : δ * flux / 4 ≤ negMass (lead n δ) y ε x := by
  have h1 := h.integral_logp_dens (δ := δ) hn hy hε
  have h2 : -negMass (lead n δ) y ε x ≤
      ∫ z, logp (lead n δ) y z * dens (1 / m) ε (prodFun 1 x) z := by
    rw [negMass, ← integral_neg]
    refine integral_mono (integrable_negMass h hε).neg (integrable_logMass h hε)
      fun z => ?_
    have h3 := le_max_right 0 (-logp (lead n δ) y z)
    have h4 : 0 ≤ dens (1 / m) ε (prodFun 1 x) z := dens_nonneg (by positivity) hε z
    simp only
    nlinarith
  have h3 := (h.defect_div_le hε).2
  have := flux_pos
  rw [h1] at h2
  nlinarith

/-- The energy inequality for the smoothed potentials. -/
lemma energy_step (hεδ : ε ≤ δ) {η : ℝ} (hη : 0 < η) (ρ : ℝ) :
    ∫ z in closedBall (0 : ℂ) ρ, ‖dpot (1 / m) ε (prodFun 1 x) z -
        dpot (1 / n) η (prodFun (lead n δ) y) z‖ ^ 2 ≤
      2 * negMass (lead n δ) y ε x + η * flux / 4 := by
  have hc : (lead n δ : ℂ) ≠ 0 := by exact_mod_cast lead_pos.ne'
  set P := prodFun 1 x
  set Q := prodFun (lead n δ : ℂ) y with hQ
  have hG : SmoothPot (pot (1 / m) ε P) (dpot (1 / m) ε P) (dens (1 / m) ε P) :=
    smoothPot_pot h.pos one_ne_zero hε _
  have hV : SmoothPot (pot (1 / n) η Q) (dpot (1 / n) η Q) (dens (1 / n) η Q) :=
    smoothPot_pot hn hc hη _
  have eG := logEnd_pot (x := x) h.pos (one_ne_zero (α := ℂ)) hε
  have eV := logEnd_pot (x := y) hn hc hη
  have hkm : (0 : ℝ) ≤ 1 / m := by positivity
  have hkn : (0 : ℝ) ≤ 1 / n := by positivity
  have int : ∀ {F w : ℂ → ℝ}, Continuous F → Continuous w → HasCompactSupport w →
      Integrable fun z => F z * w z := fun hF hw hs =>
    (hF.mul hw).integrable_of_hasCompactSupport hs.mul_left
  have i1 := int hG.smooth.continuous hV.cont hV.supp
  have i2 := int hV.smooth.continuous hG.cont hG.supp
  have hE := energy_le hG hV eG eV ρ
  have hX := integral_cross hV hG eV eG
  rw [log_lead hn, norm_one, Real.log_one, mul_zero, zero_sub] at hX
  have h1 : ∫ z, (pot (1 / m) ε P z - pot (1 / n) η Q z) * (dens (1 / n) η Q z - dens (1 / m) ε P z)
      ≤ (∫ z, pot (1 / m) ε P z * dens (1 / n) η Q z) +
        ∫ z, pot (1 / n) η Q z * dens (1 / m) ε P z := by
    rw [← integral_add i1 i2]
    refine integral_mono ((hG.smooth.continuous.sub hV.smooth.continuous).mul
      (hV.cont.sub hG.cont) |>.integrable_of_hasCompactSupport
        (hV.supp.sub hG.supp).mul_left) (i1.add i2) fun z => ?_
    have p1 := mul_nonneg (pot_nonneg (q := P) hkm hε z) (dens_nonneg (q := P) hkm hε z)
    have p2 := mul_nonneg (pot_nonneg (q := Q) hkn hη z) (dens_nonneg (q := Q) hkn hη z)
    simp only
    linarith
  have h2 : ∫ z, pot (1 / n) η Q z * dens (1 / m) ε P z ≤
      (∫ z, logp (lead n δ) y z * dens (1 / m) ε P z) + negMass (lead n δ) y ε x := by
    rw [negMass, ← integral_add (integrable_logMass h hε) (integrable_negMass h hε)]
    refine integral_mono i2 ((integrable_logMass h hε).add (integrable_negMass h hε))
      fun z => ?_
    have p1 := dens_nonneg (q := P) hkm hε z
    simp only
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ p1
    by_cases hz : 1 ≤ ‖Q z‖
    · have h3 := pot_le (k := 1 / n) (q := Q) hkn hη hz
      have h4 : logp (lead n δ) y z = 1 / n * Real.log ‖Q z‖ := rfl
      linarith [le_max_left 0 (-logp (lead n δ) y z)]
    · rw [pot_eq_zero hη (not_le.1 hz).le]
      linarith [le_max_right 0 (-logp (lead n δ) y z)]
  rw [h.integral_logp_dens hn hy hε] at h2
  have h3 := (h.defect_div_le hε).2
  have h4 : 1 / (n : ℝ) * defect η ≤ η / 2 := by
    have h5 := defect_nonneg hη
    have h6 := defect_le hη
    have h7 : (1 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
    nlinarith
  have := flux_pos
  nlinarith

/-- The energy bound for the part of the gradient that the potential of `p` does not see. -/
lemma excess_le (hεδ : ε ≤ δ) (hδ : 0 < δ) :
    ∫⁻ z, ENNReal.ofReal (excess (lead n δ) y ε x z) ^ 2 ≤
      ENNReal.ofReal (12 * negMass (lead n δ) y ε x) := by
  have hc : (lead n δ : ℂ) ≠ 0 := by exact_mod_cast lead_pos.ne'
  have hφ := flux_pos
  have hH : 0 < negMass (lead n δ) y ε x :=
    lt_of_lt_of_le (by positivity) (negMass_ge h hn hy hε hεδ)
  set H := negMass (lead n δ) y ε x
  set P := prodFun 1 x with hP
  set Q := prodFun (lead n δ : ℂ) y with hQ
  have hG : SmoothPot (pot (1 / m) ε P) (dpot (1 / m) ε P) (dens (1 / m) ε P) :=
    smoothPot_pot h.pos one_ne_zero hε _
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with he
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have hV : ∀ k, SmoothPot (pot (1 / n) (e k) Q) (dpot (1 / n) (e k) Q) (dens (1 / n) (e k) Q) :=
    fun k => smoothPot_pot hn hc (he0 k) _
  have hcont : ∀ k, Continuous fun z => (2 * ‖dpot (1 / m) ε P z - dpot (1 / n) (e k) Q z‖) ^ 2 :=
    fun k => (continuous_const.mul
      (hG.smooth'.continuous.sub (hV k).smooth'.continuous).norm).pow 2
  set f : ℕ → ℂ → ℝ≥0∞ := fun k => (closedBall (0 : ℂ) k).indicator
    fun z => ENNReal.ofReal ((2 * ‖dpot (1 / m) ε P z - dpot (1 / n) (e k) Q z‖) ^ 2) with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    (hcont k).measurable.ennreal_ofReal.indicator measurableSet_closedBall
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpt : ∀ z, ENNReal.ofReal (excess (lead n δ) y ε x z) ^ 2 ≤ liminf (fun k => f k z) atTop := by
    intro z
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hball : ∀ᶠ k : ℕ in atTop, z ∈ closedBall (0 : ℂ) k := by
      filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with k hk
      rw [mem_closedBall_zero_iff]; exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hramp : ∀ᶠ k : ℕ in atTop, lgrad (1 / n) Q z ≤ 2 * ‖dpot (1 / n) (e k) Q z‖ := by
      by_cases hz : 1 < ‖Q z‖
      · have h1 : 0 < ‖Q z‖ ^ 2 - 1 := by nlinarith
        filter_upwards [het.eventually_le_const h1] with k hk
        have h0 : Q z ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [lgrad, indicator_of_mem (show z ∈ {z | 1 < ‖Q z‖} from hz), dpot_eq h0,
          ramp_one (he0 k) (by linarith), Complex.ofReal_one, one_mul, mul_comm (2 : ℂ), ← div_div,
          norm_div _ (2 : ℂ), Complex.norm_two]
        exact (mul_div_cancel₀ _ two_ne_zero).ge
      · refine Eventually.of_forall fun k => ?_
        rw [lgrad, indicator_of_notMem (show z ∉ {z | 1 < ‖Q z‖} from hz)]
        positivity
    filter_upwards [hball, hramp] with k h1 h2
    rw [hf]; simp only
    rw [indicator_of_mem h1, ENNReal.ofReal_pow (by positivity)]
    gcongr
    refine max_le (by positivity) ?_
    have h3 := norm_sub_norm_le (dpot (1 / n) (e k) Q z) (dpot (1 / m) ε P z)
    rw [norm_sub_rev] at h3
    have h4 : lgrad (1 / n) Q z - 2 * ‖dpot (1 / m) ε P z‖ ≤
        2 * ‖dpot (1 / m) ε P z - dpot (1 / n) (e k) Q z‖ := by linarith
    exact h4
  have hint : ∀ᶠ k in atTop, ∫⁻ z, f k z ≤ ENNReal.ofReal (12 * H) := by
    have h1 : 0 < 4 * H / flux := by positivity
    filter_upwards [het.eventually_le_const h1] with k hk
    rw [hf]; simp only
    rw [lintegral_indicator measurableSet_closedBall, ← ofReal_integral_eq_lintegral_ofReal
      ((hcont k).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := energy_step h hn hy hε hεδ (he0 k) k
    rw [le_div_iff₀ hφ] at hk
    simp only [mul_pow]
    rw [integral_const_mul]
    linarith
  calc _ ≤ ∫⁻ z, liminf (fun k => f k z) atTop := lintegral_mono hpt
    _ ≤ liminf (fun k => ∫⁻ z, f k z) atTop := lintegral_liminf_le hfm
    _ ≤ _ := liminf_le_of_frequently_le' hint.frequently

end

/-- The absolute constant of the core estimate. -/
def coreConst : ℝ := 8 * globConst * (1 + 24 * globConst) / flux

lemma coreConst_pos : 0 < coreConst := by
  have := globConst_pos
  have := flux_pos
  unfold coreConst; positivity

/-- **The core estimate.** -/
theorem Encloses.core (h : Encloses K x) (hn : 0 < n) (hy : ∀ j, y j ∈ K) (hδ : 0 < δ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1 / 256)
    (hA : volume {z | ‖prodFun (lead n δ) y z‖ ≤ 1} ≤ ENNReal.ofReal (a ^ 4)) :
    δ ≤ coreConst * a ^ 2 := by
  have h1 := negMass_ge h hn hy hδ le_rfl
  have hφ := flux_pos
  have hg := globConst_pos
  have hH : 0 < negMass (lead n δ) y δ x := lt_of_lt_of_le (by positivity) h1
  have h2 := h.negMass_le hn lead_pos hy hδ ha ha1 hA (by positivity)
    (excess_le h hn hy hδ le_rfl hδ) (κ := 1 / (24 * globConst)) (by positivity)
  have h3 : globConst * (1 / (24 * globConst) * (12 * negMass (lead n δ) y δ x) +
      (1 + 1 / (1 / (24 * globConst))) * a ^ 2) =
      negMass (lead n δ) y δ x / 2 + globConst * (1 + 24 * globConst) * a ^ 2 := by
    field_simp; ring
  rw [h3] at h2
  rw [coreConst, div_mul_eq_mul_div, le_div_iff₀ hφ]
  linarith

end

end ErdosContinuumLemniscateArea
