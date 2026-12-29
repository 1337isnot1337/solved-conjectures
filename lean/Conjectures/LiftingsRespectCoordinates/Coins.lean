import Conjectures.LiftingsRespectCoordinates.Basic
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Probability.UniformOn

/-!
# Fair coins

`coins` is the law of a sequence of fair coin tosses. The binary number `Real.ofDigits b` of a random
sequence `b` is uniformly distributed on the unit interval.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

/-- One fair coin toss. -/
noncomputable abbrev coin : Measure (Fin 2) := ProbabilityTheory.uniformOn univ

/-- A sequence of independent fair coin tosses. -/
noncomputable def coins : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

lemma coin_singleton (a : Fin 2) : coin {a} = 2⁻¹ := by
  rw [coin, ProbabilityTheory.uniformOn_univ]
  simp

lemma integral_coin (f : Fin 2 → ℝ) : ∫ a, f a ∂coin = (f 0 + f 1) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, coin_singleton, Fin.sum_univ_two, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

lemma measurable_ofDigits : Measurable (Real.ofDigits : (ℕ → Fin 2) → ℝ) :=
  Real.continuous_ofDigits.measurable

/-- The distribution function of the binary number. -/
private noncomputable def cdf (a : ℝ) : ℝ := coins.real {b | Real.ofDigits b < a}

private lemma cdf_eq (a : ℝ) : cdf a = (cdf (2 * a) + cdf (2 * a - 1)) / 2 := by
  have hS : MeasurableSet {b : ℕ → Fin 2 | Real.ofDigits b < a} :=
    measurableSet_lt measurable_ofDigits measurable_const
  have hshift : MeasurePreserving (fun (b : ℕ → Fin 2) (n : ℕ) => b (n + 1)) coins coins :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin)
      (add_left_injective 1)⟩
  have h1 : ∀ x y : ℕ → Fin 2, Real.ofDigits (mix {0} x y) =
      ((x 0 : ℕ) + Real.ofDigits (fun n => y (n + 1))) / 2 := by
    intro x y
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
    have h2 : (fun i => mix {0} x y (i + 1)) = fun n => y (n + 1) := by
      funext n; exact mix_of_notMem (by simp)
    have h3 : mix {0} x y 0 = x 0 := mix_of_mem (by simp)
    rw [h2]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, h3]
    push_cast
    ring
  have h2 : cdf a = ∫ x, cdf (2 * a - (x 0 : ℕ)) ∂coins := by
    have hp := (measurePreserving_mix (fun _ : ℕ => coin) {0})
    have h4 : cdf a = (coins.prod coins).real
        ((fun p : (ℕ → Fin 2) × (ℕ → Fin 2) => mix {0} p.1 p.2) ⁻¹'
          {b | Real.ofDigits b < a}) := by
      rw [cdf, Measure.real, Measure.real]
      congr 1
      exact (hp.measure_preimage hS.nullMeasurableSet).symm
    rw [h4, Measure.real, Measure.prod_apply (measurable_mix _ hS), ← integral_toReal
      (measurable_measure_prodMk_left (measurable_mix _ hS)).aemeasurable
      (ae_of_all _ fun x => measure_lt_top _ _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hS' : MeasurableSet {b : ℕ → Fin 2 | Real.ofDigits b < 2 * a - (x 0 : ℕ)} :=
      measurableSet_lt measurable_ofDigits measurable_const
    simp only [cdf, Measure.real]
    rw [← hshift.measure_preimage hS'.nullMeasurableSet]
    congr 2
    ext y
    simp only [mem_preimage, mem_ofPred_eq, h1]
    constructor <;> intro h <;> linarith
  rw [h2]
  have h5 : ∫ x, cdf (2 * a - (x 0 : ℕ)) ∂coins = ∫ c : Fin 2, cdf (2 * a - (c : ℕ)) ∂coin := by
    have h6 := measurePreserving_eval_infinitePi (fun _ : ℕ => coin) 0
    rw [← h6.map_eq, integral_map h6.measurable.aemeasurable (by
      exact (measurable_of_finite _).aestronglyMeasurable)]
    rfl
  rw [h5, integral_coin]
  simp

private lemma cdf_of_nonpos {a : ℝ} (ha : a ≤ 0) : cdf a = 0 := by
  have : {b : ℕ → Fin 2 | Real.ofDigits b < a} = ∅ :=
    eq_empty_of_forall_notMem fun b hb =>
      absurd (Real.ofDigits_nonneg b) (not_le.2 (lt_of_lt_of_le hb ha))
  simp [cdf, this]

private lemma cdf_of_one_lt {a : ℝ} (ha : 1 < a) : cdf a = 1 := by
  have : {b : ℕ → Fin 2 | Real.ofDigits b < a} = univ :=
    eq_univ_of_forall fun b => (Real.ofDigits_le_one b).trans_lt ha
  simp [cdf, this]

private lemma cdf_bound (n : ℕ) : ∀ a ∈ Icc (0 : ℝ) 1, |cdf a - a| ≤ (1 / 2) ^ n := by
  induction n with
  | zero =>
    intro a ha
    have h1 : 0 ≤ cdf a := measureReal_nonneg
    have h2 : cdf a ≤ 1 := measureReal_le_one
    rw [pow_zero, abs_le]
    constructor <;> linarith [ha.1, ha.2]
  | succ n ih =>
    intro a ha
    rcases le_or_gt (2 * a) 1 with h | h
    · have h1 := ih (2 * a) ⟨by linarith [ha.1], h⟩
      rw [cdf_eq, cdf_of_nonpos (a := 2 * a - 1) (by linarith),
        show (cdf (2 * a) + 0) / 2 - a = (cdf (2 * a) - 2 * a) / 2 by ring, abs_div, pow_succ,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    · have h1 := ih (2 * a - 1) ⟨by linarith, by linarith [ha.2]⟩
      rw [cdf_eq, cdf_of_one_lt h,
        show (1 + cdf (2 * a - 1)) / 2 - a = (cdf (2 * a - 1) - (2 * a - 1)) / 2 by ring, abs_div,
        pow_succ, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith

/-- The binary number of a sequence of fair coin tosses is uniformly distributed. -/
lemma coins_ofDigits_lt {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    coins {b | Real.ofDigits b < a} = ENNReal.ofReal a := by
  have h : cdf a = a := by
    have h1 : |cdf a - a| ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)) fun n => cdf_bound n a ha
    linarith [abs_nonpos_iff.1 h1]
  rw [← h, cdf, ofReal_measureReal]
  rw [show coins.real {b | Real.ofDigits b < a} = a from h]

end LiftingsRespectCoordinates
