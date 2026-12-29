import Conjectures.NormalityBeyondPisot.PeriodicSet
import Conjectures.NormalityBeyondPisot.SceneryFlow
import Mathlib.Dynamics.Ergodic.Function

/-!
# Ergodicity of one time and the spectrum of a flow

For an ergodic flow the time `L` acts ergodically if and only if no nonzero integer multiple of
`1 / L` is an eigenvalue. This is Proposition 4.1 of Hochman and Shmerkin.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace NormalityBeyondPisot

variable {X : Type*} [MeasurableSpace X]

/-- The flow is ergodic: a measurable set that is invariant up to null sets under every time has
measure `0` or `1`. -/
def FlowErgodic (S : ℝ → X → X) (Q : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → (∀ u, 0 ≤ u → S u ⁻¹' A =ᵐ[Q] A) → Q A = 0 ∨ Q A = 1

/-- The number `α` is an eigenvalue: some measurable function that is not almost everywhere zero
is multiplied by `e^{2πiαu}` at every time `u`. -/
def IsEigenvalue (S : ℝ → X → X) (Q : Measure X) (α : ℝ) : Prop :=
  ∃ φ : X → ℂ, Measurable φ ∧ (¬ ∀ᵐ x ∂Q, φ x = 0) ∧
    ∀ u, 0 ≤ u → ∀ᵐ x ∂Q, φ (S u x) = Complex.exp (2 * Real.pi * Complex.I * α * u) * φ x

variable {S : ℝ → X → X} {Q : Measure X} [IsProbabilityMeasure Q]

/-- **The spectral criterion** for a measurable measure-preserving semiflow. -/
theorem ergodic_iff_no_eigenvalue (hS : Measurable fun r : X × ℝ => S r.2 r.1)
    (hinv : ∀ u, 0 ≤ u → MeasurePreserving (S u) Q Q)
    (hadd : ∀ u w, 0 ≤ u → 0 ≤ w → ∀ x, S u (S w x) = S (w + u) x) (herg : FlowErgodic S Q) {L : ℝ} (hL : 0 < L) :
    Ergodic (S L) Q ↔ ∀ n : ℤ, n ≠ 0 → ¬ IsEigenvalue S Q (n / L) := by
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  constructor
  · rintro h n hn ⟨φ, hφ, hφ0, hφe⟩
    have h1 : φ ∘ S L =ᵐ[Q] φ := by
      filter_upwards [hφe L hL.le] with x hx
      have e : (2 * Real.pi * Complex.I * ((n / L : ℝ) : ℂ) * L : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [Function.comp_apply, hx, e, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    obtain ⟨c, hc⟩ := h.quasiErgodic.ae_eq_const_of_ae_eq_comp₀ hφ.nullMeasurable h1
    have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hu : 0 ≤ L / (2 * |(n : ℝ)|) := by positivity
    have h2 := (hinv _ hu).quasiMeasurePreserving.ae hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hφ0 (hc.mono fun x hx => hx)
    obtain ⟨x, h3, h4, h5⟩ := (hc.and (h2.and (hφe _ hu))).exists
    simp only [Function.const_apply] at h3 h4
    rw [h3, h4] at h5
    have h6 : Complex.exp (2 * Real.pi * Complex.I * ((n / L : ℝ) : ℂ) * ((L / (2 * |(n : ℝ)|) : ℝ) : ℂ)) = -1 := by
      rcases lt_or_gt_of_ne hn' with h7 | h7
      · have e : (2 * Real.pi * Complex.I * ((n / L : ℝ) : ℂ) * ((L / (2 * |(n : ℝ)|) : ℝ) : ℂ)) = -(Real.pi * Complex.I) := by
          rw [abs_of_neg h7]
          have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
          push_cast; field_simp
        rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · have e : (2 * Real.pi * Complex.I * ((n / L : ℝ) : ℂ) * ((L / (2 * |(n : ℝ)|) : ℝ) : ℂ)) = Real.pi * Complex.I := by
          rw [abs_of_pos h7]
          have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
          push_cast; field_simp
        rw [e, Complex.exp_pi_mul_I]
    rw [h6] at h5
    exact hc0 (by linear_combination h5 / 2)
  · intro h
    refine Ergodic.of_preimage_eq (hinv L hL.le) fun A hA hAinv => ?_
    set k : X × ℝ → ℂ := fun r => A.indicator (fun _ => 1) (S r.2 r.1) with hk
    have hkm : Measurable k := (measurable_const.indicator hA).comp hS
    have hk01 : ∀ r, k r = 0 ∨ k r = 1 := fun r => by
      simp only [hk, indicator]; split_ifs <;> simp
    have hper : ∀ x u, 0 ≤ u → k (x, u + L) = k (x, u) := fun x u hu => by
      simp only [hk]
      rw [← hadd L u hL.le hu]
      have : S L (S u x) ∈ A ↔ S u x ∈ A := by rw [← mem_preimage, hAinv]
      by_cases h1 : S u x ∈ A
      · rw [indicator_of_mem h1, indicator_of_mem (this.2 h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 (this.1 h2)]
    have hF : ∀ (n : ℤ) (w : ℝ) (x : X), 0 ≤ w → coeff L n (fun u => k (S w x, u))
        = Complex.exp (2 * Real.pi * Complex.I * n * w / L) * coeff L n fun u => k (x, u) := fun n w x hw => by
      rw [← coeff_translate hL n (k := fun u => k (x, u)) (hper x) hw]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hL.le] at hu
      simp only [hk]
      rw [hadd u w hu.1 hw, add_comm]
    have hz : ∀ᵐ x ∂Q, ∀ n : ℤ, n ≠ 0 → coeff L n (fun u => k (x, u)) = 0 := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hn : n = 0
      · exact Eventually.of_forall fun x hx => absurd hn hx
      by_contra hne
      refine h n hn ⟨fun x => coeff L n fun u => k (x, u), measurable_coeff hL n hkm,
        fun h0 => hne (h0.mono fun x hx _ => hx), fun u hu => Eventually.of_forall fun x => ?_⟩
      simp only
      rw [hF n u x hu]
      congr 2; push_cast; ring
    set F : X → ℂ := fun x => coeff L 0 fun u => k (x, u) with hFd
    have hFm : Measurable F := measurable_coeff hL 0 hkm
    have hF01 : ∀ᵐ x ∂Q, F x = 0 ∨ F x = L := by
      filter_upwards [hz] with x hx
      exact zero_or_one_of_coeff hL (hkm.comp (measurable_const.prodMk measurable_id)) (fun u => hk01 _) hx
    have hFinv : ∀ w, 0 ≤ w → S w ⁻¹' {x | F x = 0} =ᵐ[Q] {x | F x = 0} := fun w hw => by
      refine Eventually.of_forall fun x => ?_
      have h1 := hF 0 w x hw
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul] at h1
      exact propext (by
        change F (S w x) = 0 ↔ F x = 0
        rw [show F (S w x) = F x from h1])
    have hfub : ∫ x, F x ∂Q = L * Q.real A := by
      have h1 : ∀ x, F x = ∫ u in Ioc 0 L, k (x, u) := fun x => by
        simp only [hFd]
        rw [coeff_zero, intervalIntegral.integral_of_le hL.le]
      simp only [h1]
      rw [integral_integral_swap (f := fun x u => k (x, u))
        (Integrable.of_bound hkm.aestronglyMeasurable 1 (Eventually.of_forall fun r => by
          change ‖k (r.1, r.2)‖ ≤ 1
          rcases hk01 (r.1, r.2) with h | h <;> simp [h]))]
      have h2 : ∀ u ∈ Ioc 0 L, ∫ x, k (x, u) ∂Q = Q.real A := fun u hu => by
        have h3 := integral_map (μ := Q) (φ := S u) (f := A.indicator fun _ => (1 : ℂ))
          (hinv u hu.1.le).aemeasurable (measurable_const.indicator hA).aestronglyMeasurable
        rw [(hinv u hu.1.le).map_eq, integral_indicator_const _ hA] at h3
        change ∫ x, A.indicator (fun _ => (1 : ℂ)) (S u x) ∂Q = _
        rw [← h3, Complex.real_smul, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioc h2, setIntegral_const, Real.volume_real_Ioc_of_le hL.le, sub_zero,
        Complex.real_smul]
    refine eventuallyConst_pred.2 ?_
    have hFs : MeasurableSet {x | F x = 0} := hFm (measurableSet_singleton 0)
    rcases herg _ hFs hFinv with h1 | h1
    · left
      have h2 : ∀ᵐ x ∂Q, F x = L := by
        filter_upwards [hF01, measure_eq_zero_iff_ae_notMem.1 h1] with x h3 h4
        exact h3.resolve_left h4
      rw [integral_congr_ae h2, integral_const, probReal_univ, one_smul] at hfub
      have h3 : Q.real A = 1 := by
        have : (Q.real A : ℂ) = 1 := mul_left_cancel₀ hL' (by rw [← hfub, mul_one])
        exact_mod_cast this
      have h4 : Q A = 1 := by
        rw [measureReal_def] at h3
        exact (ENNReal.toReal_eq_one_iff _).1 h3
      exact (mem_ae_iff_prob_eq_one hA).2 h4
    · right
      have h2 : ∀ᵐ x ∂Q, F x = 0 := (mem_ae_iff_prob_eq_one hFs).2 h1
      rw [integral_congr_ae h2, integral_zero] at hfub
      have h3 : Q.real A = 0 := by
        have := (mul_eq_zero.1 hfub.symm).resolve_left hL'
        exact_mod_cast this
      exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3)

end NormalityBeyondPisot
