import Conjectures.PisotRajchmanNormality.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

/-!
# A strong law for bounded functions with finite range correlations

If `D n` are uniformly bounded and `∫ conj (D m) D n = 0` for `n ≥ m + H`, then the averages of
`D n` tend to zero almost surely. This covers bounded martingale differences.
-/

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

namespace PisotRajchmanNormality

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
/-- A bounded sequence whose averages tend to zero along the squares has averages tending to
zero. -/
lemma tendsto_avg_of_squares {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C)
    (h : Tendsto (fun k : ℕ => avg a (k ^ 2)) atTop (𝓝 0)) : Tendsto (avg a) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun k => ⟨k * k, fun n hn => Nat.le_sqrt.2 hn⟩
  have h1 : Tendsto (fun N : ℕ => ‖avg a (N.sqrt ^ 2)‖ + 2 * C * (N.sqrt : ℝ)⁻¹) atTop (𝓝 0) := by
    have e1 := (tendsto_zero_iff_norm_tendsto_zero.1 h).comp hsqrt
    have e2 := (tendsto_inv_atTop_nhds_zero_nat.comp hsqrt).const_mul (2 * C)
    simpa using e1.add e2
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with N hN
  set k := N.sqrt with hk
  have hk1 : 1 ≤ k := Nat.le_sqrt.2 (by simpa using hN)
  have hkN : k ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
  have hNk : N ≤ k ^ 2 + 2 * k := by have := Nat.sqrt_le_add N; rw [← hk] at this; rw [sq]; omega
  have e1 : ∑ n ∈ Icc 1 N, a n = ∑ n ∈ Icc 1 (k ^ 2), a n + ∑ n ∈ Icc (k ^ 2 + 1) N, a n := by
    rw [← sum_union]
    · congr 1; ext n; simp only [mem_union, mem_Icc]; omega
    · exact disjoint_left.2 fun n => by simp only [mem_Icc]; omega
  have e2 : ‖∑ n ∈ Icc (k ^ 2 + 1) N, a n‖ ≤ 2 * k * C := by
    refine (norm_sum_le_of_le _ fun n _ => hC n).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    gcongr
    have : N + 1 - (k ^ 2 + 1) ≤ 2 * k := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkN' : (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hkN
  have hinv : (N : ℝ)⁻¹ ≤ ((k ^ 2 : ℕ) : ℝ)⁻¹ := by
    push_cast; exact inv_anti₀ (by positivity) hkN'
  unfold avg
  rw [e1, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((k ^ 2 : ℕ) : ℝ)⁻¹ * (‖∑ n ∈ Icc 1 (k ^ 2), a n‖ + 2 * k * C) := by
        gcongr; exact (norm_add_le _ _).trans (by gcongr)
    _ = _ := by push_cast; field_simp

theorem ae_tendsto_avg_zero {D : ℕ → Ω → ℂ} (hm : ∀ n, Measurable (D n)) {C : ℝ}
    (hC : ∀ n ω, ‖D n ω‖ ≤ C) (H : ℕ)
    (horth : ∀ m n, m + H ≤ n → ∫ ω, conj (D m ω) * D n ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (avg fun n => D n ω) atTop (𝓝 0) := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Classical.choice hne))
  have hprod : ∀ m n, Integrable (fun ω => conj (D m ω) * D n ω) P := fun m n =>
    Integrable.of_bound ((Complex.continuous_conj.measurable.comp (hm m)).mul
      (hm n)).aestronglyMeasurable (C * C) (ae_of_all _ fun ω => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hC _ _) (hC _ _) (norm_nonneg _) hC0)
  have hint : ∀ m n, ‖∫ ω, conj (D m ω) * D n ω ∂P‖ ≤ C ^ 2 := fun m n => by
    refine (norm_integral_le_of_norm_le_const (C := C ^ 2) (ae_of_all _ fun ω => ?_)).trans
      (by simp)
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (hC _ _) (hC _ _) (norm_nonneg _) hC0
  -- symmetric form of the orthogonality
  have horth' : ∀ m n, n + H ≤ m → ∫ ω, conj (D m ω) * D n ω ∂P = 0 := by
    intro m n h
    have h1 := congrArg conj (horth n m h)
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    congr 1; ext ω; simp [mul_comm]
  -- second moments
  have hsm : ∀ N : ℕ, ∫ ω, ‖∑ n ∈ Icc 1 N, D n ω‖ ^ 2 ∂P ≤ N * (2 * H + 1) * C ^ 2 := by
    intro N
    have e1 : ((∫ ω, ‖∑ n ∈ Icc 1 N, D n ω‖ ^ 2 ∂P : ℝ) : ℂ)
        = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ∫ ω, conj (D m ω) * D n ω ∂P := by
      rw [← integral_complex_ofReal]
      have : ∀ ω, ((‖∑ n ∈ Icc 1 N, D n ω‖ ^ 2 : ℝ) : ℂ)
          = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, conj (D m ω) * D n ω := by
        intro ω
        rw [← sum_mul_sum, ← map_sum]
        push_cast
        exact (Complex.conj_mul' _).symm
      simp only [this]
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hprod m n]
      exact sum_congr rfl fun m _ => integral_finsetSum _ fun n _ => hprod m n
    have e2 : ‖((∫ ω, ‖∑ n ∈ Icc 1 N, D n ω‖ ^ 2 ∂P : ℝ) : ℂ)‖ ≤ N * (2 * H + 1) * C ^ 2 := by
      rw [e1]
      calc _ ≤ ∑ m ∈ Icc 1 N, ((2 * H + 1 : ℕ) : ℝ) * C ^ 2 := by
            refine norm_sum_le_of_le _ fun m _ => ?_
            have h1 : ∑ n ∈ Icc 1 N, ∫ ω, conj (D m ω) * D n ω ∂P
                = ∑ n ∈ (Icc 1 N).filter (fun n => n ∈ Icc (m - H) (m + H)),
                  ∫ ω, conj (D m ω) * D n ω ∂P := by
              rw [sum_filter_of_ne]
              intro n _ hn
              rw [mem_Icc]
              by_contra hh
              rcases not_and_or.1 hh with hh | hh
              · exact hn (horth' m n (by omega))
              · exact hn (horth m n (by omega))
            rw [h1]
            refine (norm_sum_le_of_le _ fun n _ => hint m n).trans ?_
            rw [sum_const, nsmul_eq_mul]
            gcongr
            refine (card_le_card (t := Icc (m - H) (m + H)) fun n hn => (mem_filter.1 hn).2).trans ?_
            rw [Nat.card_Icc]; omega
        _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; simp [mul_assoc]
    rwa [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun ω => by positivity)] at e2
  -- summability along the squares
  set f : ℕ → Ω → ℝ := fun k ω => ‖avg (fun n => D n ω) ((k + 1) ^ 2)‖ ^ 2 with hf
  have hfm : ∀ k, Measurable (f k) := fun k => by
    simp only [hf, avg]
    exact ((Finset.measurable_sum _ fun n _ => hm n).const_smul _).norm.pow_const 2
  have hfb : ∀ k ω, ‖f k ω‖ ≤ C ^ 2 := fun k ω => by
    simp only [hf, norm_pow, norm_norm]
    gcongr
    exact norm_avg_le_const hC0 (fun n _ => hC n ω) _
  have hfi : ∀ k, Integrable (f k) P := fun k =>
    Integrable.of_bound (hfm k).aestronglyMeasurable _ (ae_of_all _ (hfb k))
  have hfs : ∀ k, ∫ ω, f k ω ∂P ≤ (2 * H + 1) * C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    have e1 : ∀ ω, f k ω = ((((k + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2 *
        ‖∑ n ∈ Icc 1 ((k + 1) ^ 2), D n ω‖ ^ 2 := fun ω => by
      simp only [hf, avg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [e1]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hsm _) (by positivity)).trans (le_of_eq ?_)
    push_cast
    field_simp
  have hsum : Summable fun k => ∫ ω, f k ω ∂P := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => by positivity) hfs ?_
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hae : ∀ᵐ ω ∂P, Summable fun k => f k ω := by
    have h1 : ∑' k, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≠ ⊤ := by
      have : ∀ k, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P = ENNReal.ofReal (∫ ω, f k ω ∂P) := fun k =>
        (ofReal_integral_eq_lintegral_ofReal (hfi k) (ae_of_all _ fun ω => by
          simp only [hf]; positivity)).symm
      simp only [this]
      exact hsum.tsum_ofReal_ne_top
    rw [← lintegral_tsum fun k => (hfm k).ennreal_ofReal.aemeasurable] at h1
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k =>
      (hfm k).ennreal_ofReal.aemeasurable) h1] with ω hω
    have h2 := ENNReal.summable_toReal hω.ne
    refine h2.congr fun k => ?_
    rw [ENNReal.toReal_ofReal (by simp only [hf]; positivity)]
  filter_upwards [hae] with ω hω
  refine tendsto_avg_of_squares (fun n => hC n ω) ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := hω.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := h1.sqrt
  simpa [hf] using h2

end PisotRajchmanNormality
