-- SPDX-License-Identifier: MIT
-- Partial verification of the weighted lemniscate problem.
import Definitions.Def_Prove2MeErdosLemniscate

open MeasureTheory Polynomial Metric Filter

namespace Prove2MeErdosLemniscate.Counterexample

lemma monomial_lemniscate (n : ℕ) (hn : 0 < n) :
    lemniscate ((X : Polynomial ℂ) ^ n) = closedBall 0 1 := by
  ext z
  simp only [lemniscate, Set.mem_ofPred_eq, eval_pow, eval_X, norm_pow, mem_closedBall,
    dist_zero_right, pow_le_one_iff_of_nonneg (norm_nonneg z) hn.ne']

lemma monomial_admissible (n : ℕ) (hn : 0 < n) :
    Admissible n ((X : Polynomial ℂ) ^ n) := by
  refine ⟨monic_X.pow n, natDegree_X_pow n, ?_⟩
  rw [monomial_lemniscate n hn]
  exact (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩

lemma monomial_integral (n : ℕ) (hn : 0 < n) :
    weightedArea ((X : Polynomial ℂ) ^ n) = 2 * Real.pi / ((n : ℝ) + 2) := by
  let f := (Set.Iic (1 : ℝ)).indicator (fun r => r ^ n)
  have hradial : weightedArea ((X : Polynomial ℂ) ^ n) = ∫ z : ℂ, f ‖z‖ := by
    rw [weightedArea, monomial_lemniscate n hn, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with z
    simp [f, Set.indicator, mem_closedBall]
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hpow : (fun r : ℝ => r ^ (2 - 1 : ℕ) • f r) =
      (Set.Iic (1 : ℝ)).indicator (fun r => r ^ (n + 1)) := by
    funext r
    by_cases h : r ≤ 1 <;> simp [f, Set.indicator, h, pow_succ', smul_eq_mul]
  rw [hradial, integral_fun_norm_addHaar (volume : Measure ℂ) f, Complex.finrank_real_complex,
    hvol, hpow, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, nsmul_eq_mul, smul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_pow, zero_pow (by omega : n + 1 + 1 ≠ 0),
    sub_zero]
  ring

/-- Translating the input preserves the area integral, including its domain. -/
lemma weightedArea_translate (P : Polynomial ℂ) (c : ℂ) :
    weightedArea (P.comp (X + C c)) = weightedArea P := by
  have hm (Q : Polynomial ℂ) : MeasurableSet (lemniscate Q) :=
    measurableSet_le Q.continuous.norm.measurable measurable_const
  unfold weightedArea
  rw [← integral_indicator (hm _), ← integral_indicator (hm P)]
  refine Eq.trans ?_ (integral_add_right_eq_self _ c)
  apply integral_congr_ae
  filter_upwards with z
  simp only [Set.indicator, lemniscate, Set.mem_ofPred_eq, eval_comp, eval_add, eval_X, eval_C]

/-- In degree one, every monic polynomial attains the same value. -/
lemma degree_one_integral (P : Polynomial ℂ) (hP : P.Monic) (hn : P.natDegree = 1) :
    weightedArea P = 2 * Real.pi / 3 := by
  have ht := weightedArea_translate X (P.coeff 0)
  rw [X_comp] at ht
  rw [hP.eq_X_add_C hn, ht]
  convert monomial_integral 1 (by decide) using 1 <;> norm_num

end Prove2MeErdosLemniscate.Counterexample

namespace Prove2MeErdosLemniscate.Counterexample

/-- All positive-degree polynomials have compact unit lemniscates. -/
lemma compact_set (P : Polynomial ℂ) (h : 0 < P.natDegree) : IsCompact (lemniscate P) := by
  have hc := (P.isProperMap_eval (natDegree_pos_iff_degree_pos.mp h)).isCompact_preimage
    (isCompact_closedBall (0 : ℂ) 1)
  simpa only [lemniscate, Metric.closedBall, dist_zero_right, Set.preimage_ofPred_eq] using hc

lemma integrable_weight (P : Polynomial ℂ) (h : 0 < P.natDegree) : HasIntegrableWeight P :=
  P.continuous.norm.continuousOn.integrableOn_compact (compact_set P h)

/-- Moving the constant term by at most one preserves connectedness. -/
lemma shifted_admissible (n : ℕ) (hn : 0 < n) (b : ℂ) (hb : ‖b‖ ≤ 1) :
    Admissible n (X ^ n + C b) := by
  refine ⟨monic_X_pow_add_C b hn.ne', natDegree_X_pow_add_C, ?_⟩
  have hz : (0 : ℂ) ∈ lemniscate (X ^ n + C b) := by
    simpa [lemniscate, zero_pow hn.ne'] using hb
  have hs : StarConvex ℝ (0 : ℂ) (lemniscate (X ^ n + C b)) := by
    intro z hz' a t ha ht hat
    simp only [lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow, eval_X, eval_C,
      smul_zero, zero_add] at hz' ⊢
    have ht0 := pow_nonneg ht n
    have ht1 := pow_le_one₀ ht (show t ≤ 1 by linarith) (n := n)
    have he : (t • z) ^ n + b = (1 - t ^ n) • b + t ^ n • (z ^ n + b) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
        mul_pow]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
    nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left hz' ht0]
  exact (hs.isPathConnected hz).isConnected

/-- Rotate the disc by a multiplier whose nth power is -1. -/
lemma integral_pow_zero (n : ℕ) (hn : 0 < n) (R : ℝ) :
    (∫ z in closedBall (0 : ℂ) R, z ^ n) = 0 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  have hnorm : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow, hu, norm_neg, norm_one, one_pow]
  let e := rotation (⟨u, mem_sphere_zero_iff_norm.mpr hnorm⟩ : Circle)
  have he : e ⁻¹' closedBall 0 R = closedBall 0 R := by
    ext z
    simp [mem_closedBall, dist_zero_right]
  have hrot := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding (fun z : ℂ => z ^ n) (closedBall 0 R)
  rw [he] at hrot
  have hm (z : ℂ) : (e z) ^ n = -(z ^ n) := by
    change (u * z) ^ n = _
    rw [mul_pow, hu, neg_one_mul]
  simp only [hm, integral_neg] at hrot
  exact neg_eq_self.mp hrot

/-- The disc of radius R lies in the lemniscate. Its mean polynomial value is b. -/
lemma disk_bound (n : ℕ) (hn : 0 < n) (b : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : R ^ n + ‖b‖ ≤ 1) :
    R ^ 2 * Real.pi * ‖b‖ ≤ weightedArea (X ^ n + C b) := by
  let D := closedBall (0 : ℂ) R
  have sub : D ⊆ lemniscate (X ^ n + C b) := by
    intro z hz
    have hr : ‖z‖ ≤ R := by simpa [D, mem_closedBall] using hz
    simp only [lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow, eval_X, eval_C]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    exact (add_le_add_left (pow_le_pow_left₀ (norm_nonneg z) hr n) _).trans h
  have hD : volume.real D = R ^ 2 * Real.pi := by
    simp [D, Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hR]
  have hp : IntegrableOn (fun z : ℂ => z ^ n) D volume :=
    (continuous_id.pow n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hb : IntegrableOn (fun _ : ℂ => b) D volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hi := integrable_weight (X ^ n + C b) (by rwa [natDegree_X_pow_add_C])
  calc
    _ = ‖∫ z in D, (X ^ n + C b).eval z‖ := by
      simp only [eval_add, eval_pow, eval_X, eval_C]
      rw [integral_add hp hb, integral_pow_zero n hn R, zero_add, setIntegral_const, norm_smul,
        Real.norm_of_nonneg measureReal_nonneg, hD]
    _ ≤ ∫ z in D, ‖(X ^ n + C b).eval z‖ := norm_integral_le_integral_norm _
    _ ≤ weightedArea (X ^ n + C b) := by
      unfold weightedArea
      apply setIntegral_mono_set hi
      · exact Eventually.of_forall fun z => norm_nonneg _
      · exact Eventually.of_forall fun z hz => sub hz

end Prove2MeErdosLemniscate.Counterexample

namespace Prove2MeErdosLemniscate.Counterexample

/-- A disc certificate that contradicts maximality of the monomial. -/
theorem improves (n : ℕ) (hn : 0 < n) (b : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : R ^ n + ‖b‖ ≤ 1) (hsize : 2 < (n + (2 : ℝ)) * R ^ 2 * ‖b‖) :
    Admissible n (X ^ n + C b) ∧
      weightedArea ((X : Polynomial ℂ) ^ n) < weightedArea (X ^ n + C b) := by
  refine ⟨shifted_admissible n hn b (by linarith [pow_nonneg hR n]), ?_⟩
  rw [monomial_integral n hn]
  apply lt_of_lt_of_le _ (disk_bound n hn b R hR h)
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n + (2 : ℝ))).mpr
  linarith [mul_lt_mul_of_pos_right hsize Real.pi_pos]

/-- Every phase of the half-unit shift works from degree four onwards. -/
theorem half_shift (n : ℕ) (hn : 4 ≤ n) (b : ℂ) (hb : ‖b‖ = 1 / 2) :
    Admissible n (X ^ n + C b) ∧
      weightedArea ((X : Polynomial ℂ) ^ n) < weightedArea (X ^ n + C b) := by
  apply improves n (by omega) b (5 / 6) (by norm_num)
  · rw [hb]
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num) hn
    linarith
  · rw [hb]
    linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn]

/-- The quarter-unit shift in §2 of the written proof, for n ≥ 7. -/
theorem quarter_shift (n : ℕ) (hn : 7 ≤ n) :
    Admissible n (X ^ n - C (1 / 4 : ℂ)) ∧
      weightedArea ((X : Polynomial ℂ) ^ n) < weightedArea (X ^ n - C (1 / 4 : ℂ)) := by
  simp only [sub_eq_add_neg, ← map_neg]
  apply improves n (by omega) (-(1 / 4)) (19 / 20) (by norm_num)
  · rw [norm_neg, norm_div, norm_one, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num) hn
    linarith
  · rw [norm_neg, norm_div, norm_one, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith [show (7 : ℝ) ≤ n by exact_mod_cast hn]

end Prove2MeErdosLemniscate.Counterexample
