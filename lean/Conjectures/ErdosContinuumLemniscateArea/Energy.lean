import Conjectures.ErdosContinuumLemniscateArea.Green

/-!
# The energy of the difference of two potentials

Green's identities for two smooth potentials that are `log |z| + a` at infinity, and the bound for
the integral of the squared gradient of their difference.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The function `F` with holomorphic derivative `dF` is `log |z| + a` at infinity. -/
def LogEnd (F : ℂ → ℝ) (dF : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 1 ≤ ρ₀ ∧ ∀ z : ℂ, ρ₀ ≤ ‖z‖ →
    |F z - Real.log ‖z‖ - a| ≤ C / ‖z‖ ∧ ‖dF z - 1 / (2 * z)‖ ≤ C / ‖z‖ ^ 2

lemma LogEnd.common {F₁ F₂ : ℂ → ℝ} {d₁ d₂ : ℂ → ℂ} {a₁ a₂ : ℝ} (h₁ : LogEnd F₁ d₁ a₁)
    (h₂ : LogEnd F₂ d₂ a₂) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 1 ≤ ρ₀ ∧ ∀ z : ℂ, ρ₀ ≤ ‖z‖ →
      (|F₁ z - Real.log ‖z‖ - a₁| ≤ C / ‖z‖ ∧ ‖d₁ z - 1 / (2 * z)‖ ≤ C / ‖z‖ ^ 2) ∧
      |F₂ z - Real.log ‖z‖ - a₂| ≤ C / ‖z‖ ∧ ‖d₂ z - 1 / (2 * z)‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := h₁
  obtain ⟨C₂, r₂, hC₂, hr₂, h₂⟩ := h₂
  refine ⟨C₁ + C₂, max r₁ r₂, by positivity, hr₁.trans (le_max_left _ _), fun z hz => ?_⟩
  have hz1 := h₁ z ((le_max_left _ _).trans hz)
  have hz2 := h₂ z ((le_max_right _ _).trans hz)
  refine ⟨⟨hz1.1.trans ?_, hz1.2.trans ?_⟩, hz2.1.trans ?_, hz2.2.trans ?_⟩ <;>
    · gcongr; linarith

lemma log_le_two_sqrt {t : ℝ} (ht : 1 ≤ t) : Real.log t ≤ 2 * √t := by
  have h1 : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos h1
  rw [Real.log_sqrt (by linarith)] at h2
  linarith

lemma fieldEnd_cross {F₁ F₂ : ℂ → ℝ} {d₁ d₂ : ℂ → ℂ} {a₁ a₂ : ℝ} (h₁ : LogEnd F₁ d₁ a₁)
    (h₂ : LogEnd F₂ d₂ a₂) :
    FieldEnd (fun z => F₁ z * conj (d₂ z) - F₂ z * conj (d₁ z)) (a₁ - a₂) := by
  obtain ⟨C, ρ₀, hC, hρ, h⟩ := h₁.common h₂
  refine ⟨|a₁ - a₂| * C + 2 * C * (1 + C) + (2 + |a₂| + C) * (2 * C), ρ₀, by positivity, hρ,
    fun z hz => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h z hz
  have hr1 : 1 ≤ ‖z‖ := hρ.trans hz
  have hr0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hr0
  have hs1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.2 hr1
  set g := Real.log ‖z‖ with hg
  have hg0 : 0 ≤ g := Real.log_nonneg hr1
  have k1 : ‖conj (d₂ z) - 1 / (2 * conj z)‖ ≤ C / ‖z‖ ^ 2 := by
    rw [← Complex.norm_conj, map_sub, map_div₀, map_mul, map_one, map_ofNat] at e4; exact e4
  have k2 : ‖conj (d₂ z) - conj (d₁ z)‖ ≤ 2 * C / ‖z‖ ^ 2 := by
    rw [← map_sub, Complex.norm_conj]
    calc ‖d₂ z - d₁ z‖ = ‖(d₂ z - 1 / (2 * z)) - (d₁ z - 1 / (2 * z))‖ := by congr 1; ring
      _ ≤ C / ‖z‖ ^ 2 + C / ‖z‖ ^ 2 := (norm_sub_le _ _).trans (add_le_add e4 e2)
      _ = _ := by ring
  have k3 : |F₁ z - F₂ z - (a₁ - a₂)| ≤ 2 * C / ‖z‖ := by
    calc |F₁ z - F₂ z - (a₁ - a₂)| = |(F₁ z - g - a₁) - (F₂ z - g - a₂)| := by congr 1; ring
      _ ≤ C / ‖z‖ + C / ‖z‖ := (abs_sub _ _).trans (add_le_add e1 e3)
      _ = _ := by ring
  have k4 : ‖conj (d₂ z)‖ ≤ (1 + C) / ‖z‖ := by
    have h1 : ‖(1 : ℂ) / (2 * conj z)‖ ≤ 1 / ‖z‖ := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_conj, Complex.norm_ofNat]
      gcongr; linarith
    have h2 : C / ‖z‖ ^ 2 ≤ C / ‖z‖ := by gcongr; nlinarith
    calc ‖conj (d₂ z)‖ = ‖(conj (d₂ z) - 1 / (2 * conj z)) + 1 / (2 * conj z)‖ := by
          rw [sub_add_cancel]
      _ ≤ C / ‖z‖ + 1 / ‖z‖ := (norm_add_le _ _).trans (add_le_add (k1.trans h2) h1)
      _ = _ := by ring
  have k5 : |F₂ z| ≤ (2 + |a₂| + C) * √‖z‖ := by
    have h1 : |F₂ z| ≤ |F₂ z - g - a₂| + g + |a₂| := by
      calc |F₂ z| = |(F₂ z - g - a₂) + g + a₂| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq
          (by rw [abs_of_nonneg hg0])) le_rfl)
    have h2 : C / ‖z‖ ≤ C := div_le_self hC hr1
    have h3 := log_le_two_sqrt hr1
    nlinarith [mul_le_mul_of_nonneg_left hs1 hC, mul_le_mul_of_nonneg_left hs1 (abs_nonneg a₂)]
  have e : (F₁ z * conj (d₂ z) - F₂ z * conj (d₁ z) : ℂ) - ((a₁ - a₂ : ℝ) : ℂ) / (2 * conj z) =
      ((a₁ - a₂ : ℝ) : ℂ) * (conj (d₂ z) - 1 / (2 * conj z)) +
        ((F₁ z - F₂ z - (a₁ - a₂) : ℝ) : ℂ) * conj (d₂ z) +
        (F₂ z : ℂ) * (conj (d₂ z) - conj (d₁ z)) := by push_cast; ring
  rw [e]
  have b1 : ‖((a₁ - a₂ : ℝ) : ℂ) * (conj (d₂ z) - 1 / (2 * conj z))‖ ≤
      |a₁ - a₂| * C * √‖z‖ / ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |a₁ - a₂| * (C / ‖z‖ ^ 2) := by gcongr
      _ = |a₁ - a₂| * C * 1 / ‖z‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b2 : ‖((F₁ z - F₂ z - (a₁ - a₂) : ℝ) : ℂ) * conj (d₂ z)‖ ≤
      2 * C * (1 + C) * √‖z‖ / ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 2 * C / ‖z‖ * ((1 + C) / ‖z‖) := by gcongr
      _ = 2 * C * (1 + C) * 1 / ‖z‖ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have b3 : ‖(F₂ z : ℂ) * (conj (d₂ z) - conj (d₁ z))‖ ≤
      (2 + |a₂| + C) * (2 * C) * √‖z‖ / ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (2 + |a₂| + C) * √‖z‖ * (2 * C / ‖z‖ ^ 2) := by gcongr
      _ = _ := by ring
  refine (norm_add₃_le).trans ((add_le_add (add_le_add b1 b2) b3).trans_eq ?_)
  ring

lemma fieldEnd_sq {F₁ F₂ : ℂ → ℝ} {d₁ d₂ : ℂ → ℂ} {a₁ a₂ : ℝ} (h₁ : LogEnd F₁ d₁ a₁)
    (h₂ : LogEnd F₂ d₂ a₂) :
    FieldEnd (fun z => ((F₁ z - F₂ z : ℝ) : ℂ) * conj (d₁ z - d₂ z)) 0 := by
  obtain ⟨C, ρ₀, hC, hρ, h⟩ := h₁.common h₂
  refine ⟨(|a₁ - a₂| + 2 * C) * (2 * C), ρ₀, by positivity, hρ, fun z hz => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h z hz
  have hr1 : 1 ≤ ‖z‖ := hρ.trans hz
  have hr0 : 0 < ‖z‖ := by linarith
  have hs1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.2 hr1
  have k2 : ‖d₁ z - d₂ z‖ ≤ 2 * C / ‖z‖ ^ 2 := by
    calc ‖d₁ z - d₂ z‖ = ‖(d₁ z - 1 / (2 * z)) - (d₂ z - 1 / (2 * z))‖ := by congr 1; ring
      _ ≤ C / ‖z‖ ^ 2 + C / ‖z‖ ^ 2 := (norm_sub_le _ _).trans (add_le_add e2 e4)
      _ = _ := by ring
  have k3 : |F₁ z - F₂ z| ≤ |a₁ - a₂| + 2 * C := by
    have h2 : C / ‖z‖ ≤ C := div_le_self hC hr1
    calc |F₁ z - F₂ z| = |(a₁ - a₂) + ((F₁ z - Real.log ‖z‖ - a₁) -
          (F₂ z - Real.log ‖z‖ - a₂))| := by congr 1; ring
      _ ≤ |a₁ - a₂| + (C / ‖z‖ + C / ‖z‖) := (abs_add_le _ _).trans
          (add_le_add le_rfl ((abs_sub _ _).trans (add_le_add e1 e3)))
      _ ≤ _ := by linarith
  rw [Complex.ofReal_zero, zero_div, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj]
  calc _ ≤ (|a₁ - a₂| + 2 * C) * (2 * C / ‖z‖ ^ 2) := by gcongr
    _ = (|a₁ - a₂| + 2 * C) * (2 * C) * 1 / ‖z‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- A smooth real function with its first derivative and one quarter of its Laplacian. -/
structure SmoothPot (F : ℂ → ℝ) (dF : ℂ → ℂ) (w : ℂ → ℝ) : Prop where
  wirt : ∀ z, HasWirt (fun u => (F u : ℂ)) (dF z) (conj (dF z)) z
  wirt' : ∀ z, ∃ a, HasWirt dF a (w z) z
  smooth : ContDiff ℝ 1 F
  smooth' : ContDiff ℝ 1 dF
  cont : Continuous w
  supp : HasCompactSupport w

variable {F₁ F₂ : ℂ → ℝ} {d₁ d₂ : ℂ → ℂ} {w₁ w₂ : ℂ → ℝ} {a₁ a₂ : ℝ}

lemma contDiff_ofReal {F : ℂ → ℝ} (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 fun z => (F z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hF

lemma contDiff_conj {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 fun z => conj (F z) :=
  Complex.conjCLE.contDiff.comp hF

/-- Green's second identity. -/
theorem integral_cross (h₁ : SmoothPot F₁ d₁ w₁) (h₂ : SmoothPot F₂ d₂ w₂)
    (e₁ : LogEnd F₁ d₁ a₁) (e₂ : LogEnd F₂ d₂ a₂) :
    (∫ z, F₁ z * w₂ z) - ∫ z, F₂ z * w₁ z = (a₁ - a₂) * flux / 2 := by
  have hi1 : Integrable fun z => F₁ z * w₂ z :=
    (h₁.smooth.continuous.mul h₂.cont).integrable_of_hasCompactSupport h₂.supp.mul_left
  have hi2 : Integrable fun z => F₂ z * w₁ z :=
    (h₂.smooth.continuous.mul h₁.cont).integrable_of_hasCompactSupport h₁.supp.mul_left
  have hw : ∀ z, ∃ A B, HasWirt (fun z => F₁ z * conj (d₂ z) - F₂ z * conj (d₁ z)) A B z ∧
      A.re = F₁ z * w₂ z - F₂ z * w₁ z := by
    intro z
    obtain ⟨b₁, hb₁⟩ := h₁.wirt' z
    obtain ⟨b₂, hb₂⟩ := h₂.wirt' z
    refine ⟨_, _, ((h₁.wirt z).mul hb₂.conj).sub ((h₂.wirt z).mul hb₁.conj), ?_⟩
    simp; ring
  choose A B hAB hre using hw
  have hre' : (fun z => (A z).re) = fun z => F₁ z * w₂ z - F₂ z * w₁ z := funext hre
  have h := integral_div_end (((contDiff_ofReal h₁.smooth).mul (contDiff_conj h₂.smooth')).sub
    ((contDiff_ofReal h₂.smooth).mul (contDiff_conj h₁.smooth'))) hAB
    (by rw [hre']; exact (h₁.smooth.continuous.mul h₂.cont).sub (h₂.smooth.continuous.mul h₁.cont))
    (by rw [hre']; exact h₂.supp.mul_left.sub h₁.supp.mul_left) (fieldEnd_cross e₁ e₂)
  rw [hre', integral_sub hi1 hi2] at h
  exact h

/-- The energy bound on discs. -/
theorem energy_le (h₁ : SmoothPot F₁ d₁ w₁) (h₂ : SmoothPot F₂ d₂ w₂)
    (e₁ : LogEnd F₁ d₁ a₁) (e₂ : LogEnd F₂ d₂ a₂) (ρ : ℝ) :
    ∫ z in closedBall (0 : ℂ) ρ, ‖d₁ z - d₂ z‖ ^ 2 ≤ ∫ z, (F₁ z - F₂ z) * (w₂ z - w₁ z) := by
  have hcW : Continuous fun z => (F₁ z - F₂ z) * (w₂ z - w₁ z) :=
    (h₁.smooth.continuous.sub h₂.smooth.continuous).mul (h₂.cont.sub h₁.cont)
  have hsW : HasCompactSupport fun z => (F₁ z - F₂ z) * (w₂ z - w₁ z) :=
    (h₂.supp.sub h₁.supp).mul_left
  have hcd : Continuous fun z => ‖d₁ z - d₂ z‖ ^ 2 :=
    (h₁.smooth'.continuous.sub h₂.smooth'.continuous).norm.pow 2
  have hw : ∀ z, ∃ A B, HasWirt (fun z => ((F₁ z - F₂ z : ℝ) : ℂ) * conj (d₁ z - d₂ z)) A B z ∧
      A.re = ‖d₁ z - d₂ z‖ ^ 2 - (F₁ z - F₂ z) * (w₂ z - w₁ z) := by
    intro z
    obtain ⟨b₁, hb₁⟩ := h₁.wirt' z
    obtain ⟨b₂, hb₂⟩ := h₂.wirt' z
    have h0 := ((h₁.wirt z).sub (h₂.wirt z)).congr
      (g := fun u => ((F₁ u - F₂ u : ℝ) : ℂ)) (Eventually.of_forall fun u => by push_cast; rfl)
    refine ⟨_, _, h0.mul (hb₁.sub hb₂).conj, ?_⟩
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_re, Complex.ofReal_re]
    simp; ring
  choose A B hAB hre using hw
  have hre' : (fun z => (A z).re) =
      fun z => ‖d₁ z - d₂ z‖ ^ 2 - (F₁ z - F₂ z) * (w₂ z - w₁ z) := funext hre
  have h := tendsto_div ((contDiff_ofReal (h₁.smooth.sub h₂.smooth)).mul
    (contDiff_conj (h₁.smooth'.sub h₂.smooth'))) hAB (by rw [hre']; exact hcd.sub hcW)
    (fieldEnd_sq e₁ e₂)
  rw [zero_mul, zero_div] at h
  obtain ⟨M, hM⟩ := hsW.isCompact.isBounded.exists_norm_le
  refine sub_nonpos.1 (ge_of_tendsto h ?_)
  filter_upwards [eventually_ge_atTop ⌈M⌉₊, eventually_ge_atTop ⌈ρ⌉₊] with n hn hn'
  have hnM : M ≤ (n : ℝ) + 1 := by
    have h2 : (⌈M⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil M]
  have hnρ : ρ ≤ (n : ℝ) + 1 := by
    have h2 : (⌈ρ⌉₊ : ℝ) ≤ n := by exact_mod_cast hn'
    linarith [Nat.le_ceil ρ]
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hfc : Continuous (far (n + 1 : ℝ)) :=
    continuous_const.sub (contDiff_step.continuous.comp (by fun_prop))
  have hi1 : Integrable fun z => far (n + 1) z * ‖d₁ z - d₂ z‖ ^ 2 :=
    (hfc.mul hcd).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * (n + 1))) fun z hz => by
        have : 2 * ((n : ℝ) + 1) < ‖z‖ := by simpa using hz
        simp only [Pi.mul_apply]; rw [far_zero hpos this.le, zero_mul])
  have hi2 : Integrable fun z => (F₁ z - F₂ z) * (w₂ z - w₁ z) :=
    hcW.integrable_of_hasCompactSupport hsW
  have e : ∀ z, far (n + 1) z * (A z).re =
      far (n + 1) z * ‖d₁ z - d₂ z‖ ^ 2 - (F₁ z - F₂ z) * (w₂ z - w₁ z) := by
    intro z
    rw [hre, mul_sub]
    by_cases hz : (F₁ z - F₂ z) * (w₂ z - w₁ z) = 0
    · rw [hz, mul_zero]
    · rw [far_one hpos ((hM z (subset_closure hz)).trans hnM), one_mul, one_mul]
  simp only [e]
  rw [integral_sub hi1 hi2]
  refine sub_le_sub_right ?_ _
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2
    (hcd.continuousOn.integrableOn_compact (isCompact_closedBall _ _))) hi1 fun z => ?_
  by_cases hz : z ∈ closedBall (0 : ℂ) ρ
  · simp only [indicator_of_mem hz]
    rw [far_one hpos ((mem_closedBall_zero_iff.1 hz).trans hnρ), one_mul]
  · simp only [indicator_of_notMem hz]
    exact mul_nonneg (far_nonneg _ _) (by positivity)

end

end ErdosContinuumLemniscateArea
