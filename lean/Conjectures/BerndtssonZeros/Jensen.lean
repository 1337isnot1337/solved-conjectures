import Conjectures.BerndtssonZeros.Defs
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Logarithms of analytic functions

`log |F|` is plurisubharmonic, belongs to `P(K)` when `|F| ≤ 1`, and its circle averages around a
zero of `F` grow at least like `log r`.
-/

open MeasureTheory Set Filter Metric Topology Real
open scoped ENNReal

namespace BerndtssonZeros

variable {n : ℕ} {f : ℂ → ℂ}

lemma logAbs_toReal (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    (logAbs F z).toReal = Real.log ‖F z‖ := by
  rcases eq_or_ne (F z) 0 with h | h
  · simp [logAbs, h]
  · have : ‖F z‖ₑ = ENNReal.ofReal ‖F z‖ := (ofReal_norm _).symm
    rw [logAbs, this, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 h), EReal.toReal_coe]

lemma logAbs_eq_bot (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : logAbs F z = ⊥ ↔ F z = 0 := by
  simp [logAbs]

/-- The sub-mean property of `log |f|`. -/
lemma log_submean (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (h0 : f 0 ≠ 0) :
    CircleIntegrable (fun ζ => Real.log ‖f ζ‖) 0 1 ∧
      Real.log ‖f 0‖ ≤ circleAverage (fun ζ => Real.log ‖f ζ‖) 0 1 ∧
      ∀ᵐ θ : ℝ, f (circleMap 0 1 θ) ≠ 0 := by
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |1|) := by rwa [abs_one]
  refine ⟨MeromorphicOn.circleIntegrable_log_norm fun z hz =>
    (hf' z (sphere_subset_closedBall hz)).meromorphicAt, ?_, ?_⟩
  · rw [AnalyticOnNhd.circleAverage_log_norm one_ne_zero hf' h0]
    have : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 |1|) u * Real.log (1 * ‖(0:ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ closedBall (0:ℂ) |1|
      · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u) ?_
        rcases eq_or_ne u 0 with h | h
        · simp [h]
        · rw [abs_one, mem_closedBall_zero_iff] at hu
          refine Real.log_nonneg ?_
          rw [one_mul, zero_sub, norm_neg]
          exact (one_le_inv₀ (norm_pos_iff.2 h)).2 hu
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
    linarith
  · have hz : {z ∈ closedBall (0:ℂ) 1 | f z = 0}.Finite := by
      have hcd := hf.codiscrete_setOfPred_analyticOrderAt_eq_zero_or_top
      have hfin := (MeromorphicOn.divisor f (closedBall 0 1)).finiteSupport (isCompact_closedBall _ _)
      refine hfin.subset fun z hz => ?_
      rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz.1]
      have o1 : analyticOrderAt f z ≠ 0 := analyticOrderAt_ne_zero.2 ⟨hf z hz.1, hz.2⟩
      have o2 : analyticOrderAt f z ≠ ⊤ := fun h => h0
        (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
          hz.1 (analyticOrderAt_eq_top.1 h) (by simp))
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 o2
      rw [← hm] at o1 ⊢
      simpa using o1
    have := (hz.countable.preimage_circleMap 0 one_ne_zero).ae_notMem volume
    filter_upwards [this] with θ hθ h
    exact hθ ⟨by simp, h⟩

/-- Circle averages of `log |f|` around a zero. -/
lemma log_average_growth {R : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 (2 * R)))
    (h0 : f 0 = 0) {z : ℂ} (hz : z ∈ closedBall 0 (2 * R)) (hfz : f z ≠ 0) :
    circleAverage (fun ζ => Real.log ‖f ζ‖) 0 R + Real.log 2 ≤
      circleAverage (fun ζ => Real.log ‖f ζ‖) 0 (2 * R) := by
  have e1 : |R| = R := abs_of_pos hR
  have e2 : |2 * R| = 2 * R := abs_of_pos (by positivity)
  have hsub : closedBall (0:ℂ) R ⊆ closedBall 0 (2 * R) := closedBall_subset_closedBall (by linarith)
  have hf1 : AnalyticOnNhd ℂ f (closedBall 0 |R|) := by rw [e1]; exact hf.mono hsub
  have hf2 : AnalyticOnNhd ℂ f (closedBall 0 |2 * R|) := by rwa [e2]
  rw [MeromorphicOn.circleAverage_log_norm hR.ne' hf1.meromorphicOn,
    MeromorphicOn.circleAverage_log_norm (by positivity) hf2.meromorphicOn]
  set D1 := MeromorphicOn.divisor f (closedBall 0 |R|) with hD1
  set D2 := MeromorphicOn.divisor f (closedBall 0 |2 * R|) with hD2
  have m0 : (0:ℂ) ∈ closedBall (0:ℂ) |R| := by simp
  have m0' : (0:ℂ) ∈ closedBall (0:ℂ) |2 * R| := by simp
  have d0 : D1 0 = D2 0 := by
    rw [hD1, hD2, MeromorphicOn.divisor_apply hf1.meromorphicOn m0,
      MeromorphicOn.divisor_apply hf2.meromorphicOn m0']
  have d1 : 1 ≤ D2 0 := by
    rw [hD2, MeromorphicOn.AnalyticOnNhd.divisor_apply hf2 m0']
    have o1 : analyticOrderAt f 0 ≠ 0 := analyticOrderAt_ne_zero.2 ⟨hf2 0 m0', h0⟩
    have o2 : analyticOrderAt f 0 ≠ ⊤ := fun h => hfz
      (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
        (by simp; positivity) (analyticOrderAt_eq_top.1 h) hz)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 o2
    rw [← hm] at o1 ⊢
    have : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by simpa using o1)
    simpa using this
  have fin1 := D1.finiteSupport (isCompact_closedBall _ _)
  have fin2 := D2.finiteSupport (isCompact_closedBall _ _)
  have s1 : (Function.support fun u => (D1 u : ℝ) * Real.log (R * ‖(0:ℂ) - u‖⁻¹)).Finite :=
    fin1.subset fun u hu h => hu (by simp [show D1 u = 0 from h])
  have s2 : (Function.support fun u => (D2 u : ℝ) * Real.log (2 * R * ‖(0:ℂ) - u‖⁻¹)).Finite :=
    fin2.subset fun u hu h => hu (by simp [show D2 u = 0 from h])
  have cmp : ∑ᶠ u, (D1 u : ℝ) * Real.log (R * ‖(0:ℂ) - u‖⁻¹) ≤
      ∑ᶠ u, (D2 u : ℝ) * Real.log (2 * R * ‖(0:ℂ) - u‖⁻¹) := by
    refine finsum_le_finsum s1 s2 fun u => ?_
    rcases eq_or_ne u 0 with h | h
    · simp [h]
    have hu0 := norm_pos_iff.2 h
    have D2n : (0:ℝ) ≤ D2 u := by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf2 u
    rw [zero_sub, norm_neg]
    by_cases hu : u ∈ closedBall (0:ℂ) |R|
    · have hu' : u ∈ closedBall (0:ℂ) |2 * R| := by rw [e1] at hu; rw [e2]; exact hsub hu
      have : D1 u = D2 u := by
        rw [hD1, hD2, MeromorphicOn.divisor_apply hf1.meromorphicOn hu,
          MeromorphicOn.divisor_apply hf2.meromorphicOn hu']
      rw [this]
      gcongr; linarith
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D1 hu, Int.cast_zero, zero_mul]
      by_cases hu' : u ∈ closedBall (0:ℂ) |2 * R|
      · refine mul_nonneg D2n (Real.log_nonneg ?_)
        rw [e2, mem_closedBall_zero_iff] at hu'
        rw [← div_eq_mul_inv, le_div_iff₀ hu0]; linarith
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D2 hu']; simp
  have d1' : (1:ℝ) ≤ D2 0 := by exact_mod_cast d1
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [d0, Real.log_mul two_ne_zero hR.ne']
  nlinarith

/-- A complex line in `ℂⁿ`. -/
lemma analytic_line {F : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℂ F Ω) {a w : Fin n → ℂ} {R : ℝ}
    (h : ∀ ζ : ℂ, ‖ζ‖ ≤ R → a + ζ • w ∈ Ω) :
    AnalyticOnNhd ℂ (fun ζ : ℂ => F (a + ζ • w)) (closedBall 0 R) := by
  have hd : Differentiable ℂ fun ζ : ℂ => a + ζ • w := by fun_prop
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ => F (a + ζ • w)) ((fun ζ : ℂ => a + ζ • w) ⁻¹' Ω) :=
    hF.comp hd.differentiableOn fun _ h => h
  exact (h1.analyticOnNhd (hΩ.preimage hd.continuous)).mono fun ζ hζ =>
    h ζ (mem_closedBall_zero_iff.1 hζ)

theorem psh_logAbs {F : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℂ F Ω) : PSH (logAbs F) Ω := by
  refine ⟨?_, fun z _ => by simp [logAbs], fun a w h => ?_⟩
  · exact (ENNReal.continuous_log.comp_continuousOn hF.continuousOn.enorm).upperSemicontinuousOn
  · by_cases h0 : F a = 0
    · exact Or.inl ((logAbs_eq_bot F a).2 h0)
    · obtain ⟨h1, h2, h3⟩ := log_submean (analytic_line hΩ hF h) (by simpa using h0)
      refine Or.inr ⟨?_, ?_, ?_⟩
      · filter_upwards [h3] with θ hθ
        rwa [ne_eq, logAbs_eq_bot]
      · simpa only [logAbs_toReal] using h1
      · simpa only [logAbs_toReal, zero_smul, add_zero] using h2

/-- `log |F|` belongs to `P(K)` when `F` is analytic in the tube, `|F| ≤ 1` and `F ≢ 0`. -/
theorem classP_logAbs {K : Set (Fin n → ℝ)} (hK : IsOpen K) {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Tube K)) (h1 : ∀ z ∈ Tube K, ‖F z‖ ≤ 1)
    (h0 : ∃ z ∈ Tube K, F z ≠ 0) : ClassP K (logAbs F) := by
  have le : ∀ z ∈ Tube K, logAbs F z ≤ 0 := fun z hz => by
    rw [logAbs, ENNReal.log_le_zero_iff, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (h1 z hz)
  refine ⟨psh_logAbs (isOpen_tube hK) hF, ?_, ⟨0, 0, fun z hz => ?_⟩, fun y => ?_⟩
  · obtain ⟨z, hz, h⟩ := h0
    exact ⟨z, hz, by rwa [ne_eq, logAbs_eq_bot]⟩
  · simpa using le z hz
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact le _ (by simpa [Tube] using hx)

end BerndtssonZeros
