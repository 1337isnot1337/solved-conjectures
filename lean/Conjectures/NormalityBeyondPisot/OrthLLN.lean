import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# A strong law for bounded variables that are orthogonal at a fixed distance

Bounded variables `ξ k` with `E ξ k ξ l = 0` whenever `k + s ≤ l` have averages tending to zero
almost surely, and also for the averages of the conditional means given a random variable.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace NormalityBeyondPisot

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ} {C : ℝ} {s : ℕ}

lemma integral_sq_sum_le (hm : ∀ k, Measurable (ξ k)) (hC : ∀ k ω, |ξ k ω| ≤ C)
    (ho : ∀ k l, k + s ≤ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0) (N : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range N, ξ k ω) ^ 2 ∂P ≤ 2 * (s + 1) * C ^ 2 * N := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 P.nonempty_of_neZero.some)
  have hb : ∀ k l ω, |ξ k ω * ξ l ω| ≤ C ^ 2 := fun k l ω => by
    rw [abs_mul, sq]; exact mul_le_mul (hC k ω) (hC l ω) (abs_nonneg _) hC0
  have hi : ∀ k l, Integrable (fun ω => ξ k ω * ξ l ω) P := fun k l =>
    Integrable.of_bound ((hm k).mul (hm l)).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun ω => hb k l ω)
  have hle : ∀ k l, ∫ ω, ξ k ω * ξ l ω ∂P ≤ if l < k + (s + 1) ∧ k < l + (s + 1) then C ^ 2 else 0 := by
    intro k l
    split_ifs with h
    · have := integral_mono (hi k l) (integrable_const (C ^ 2)) fun ω => (le_abs_self _).trans (hb k l ω)
      simpa using this
    · rw [not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · exact (ho k l (by omega)).le
      · simp only [mul_comm (ξ k _)]; exact (ho l k (by omega)).le
  have e : ∀ ω, (∑ k ∈ Finset.range N, ξ k ω) ^ 2
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ξ k ω * ξ l ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  have h1 : ∀ k ∈ Finset.range N, ∫ ω, ∑ l ∈ Finset.range N, ξ k ω * ξ l ω ∂P
      ≤ 2 * (s + 1) * C ^ 2 := by
    intro k _
    rw [integral_finsetSum _ fun l _ => hi k l]
    refine (Finset.sum_le_sum fun l _ => hle k l).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg C)
    have h2 : (Finset.range N).filter (fun l => l < k + (s + 1) ∧ k < l + (s + 1))
        ⊆ Finset.Ioo (k - (s + 1)) (k + (s + 1)) ∪ {0} := by
      intro l hl
      have h3 := (Finset.mem_filter.1 hl).2
      rw [Finset.mem_union, Finset.mem_Ioo, Finset.mem_singleton]; omega
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ioo, Finset.card_singleton] at h3
    have h4 : ((Finset.range N).filter (fun l => l < k + (s + 1) ∧ k < l + (s + 1))).card
        ≤ 2 * (s + 1) := by omega
    exact_mod_cast h4
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **The strong law.** -/
theorem ae_tendsto_avg_of_orth (hm : ∀ k, Measurable (ξ k)) (hC : ∀ k ω, |ξ k ω| ≤ C)
    (ho : ∀ k l, k + s ≤ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ξ k ω) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 P.nonempty_of_neZero.some)
  set T : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, ξ k ω with hT
  have hTm : ∀ N, Measurable (T N) := fun N => Finset.measurable_sum _ fun k _ => hm k
  have hTb : ∀ N ω, |T N ω| ≤ N * C := fun N ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hC k ω).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ 2 * T ((n + 1) ^ 2) ω ^ 2)
    with hF
  have hFm : ∀ n, Measurable (F n) := fun n => (((hTm _).pow_const 2).const_mul _).ennreal_ofReal
  have hFi : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (2 * (s + 1) * C ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have h1 := integral_sq_sum_le (P := P) hm hC ho ((n + 1) ^ 2)
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at this ⊢
      field_simp
    · refine Integrable.of_bound (((hTm _).pow_const 2).const_mul _).aestronglyMeasurable
        ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ 2 * ((((n + 1) ^ 2 : ℕ) : ℝ) * C) ^ 2) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hTb _ ω) 2
    · exact Eventually.of_forall fun ω => by positivity
  have hsum : Summable fun n : ℕ => 2 * (s + 1) * C ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))).mul_left _
  have hfin : ∫⁻ ω, ∑' n, F n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => (hFm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFi)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top (Measurable.tsum hFm) hfin
  filter_upwards [hae] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * |T ((n + 1) ^ 2) ω|) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h4
    refine h4.congr fun n => ?_
    simp only [Function.comp, hF]
    rw [ENNReal.toReal_ofReal (by positivity), ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)]
  -- compare a general index with the preceding square
  have h5 : Tendsto (fun N : ℕ => Nat.sqrt N - 1) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop ((M + 1) ^ 2)] with N hN
    have := Nat.le_sqrt'.2 hN; omega
  have h6 : Tendsto (fun N : ℕ => 3 * C * ((Nat.sqrt N : ℕ) : ℝ)⁻¹) atTop (𝓝 (3 * C * 0)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_natCast_atTop_atTop.inv_tendsto_atTop.comp (tendsto_atTop.2 fun M => ?_)
    filter_upwards [eventually_ge_atTop (M ^ 2)] with N hN using Nat.le_sqrt'.2 hN
  have h7 := (h2.comp h5).add h6
  rw [mul_zero, add_zero] at h7
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h7
  filter_upwards [eventually_ge_atTop 1] with N hN
  set n := Nat.sqrt N with hn
  have hn1 : 1 ≤ n := Nat.le_sqrt'.2 (by simpa using hN)
  have hn2 : n ^ 2 ≤ N := Nat.sqrt_le' N
  have hn3 : N < (n + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hn2' : (n : ℝ) ^ 2 ≤ N := by exact_mod_cast hn2
  have e1 : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  simp only [Function.comp]
  rw [← hn, e1]
  have h8 : |T N ω| ≤ |T (n ^ 2) ω| + 3 * n * C := by
    have e2 : T N ω = T (n ^ 2) ω + ∑ k ∈ Finset.Ico (n ^ 2) N, ξ k ω := by
      simp only [hT]; exact (Finset.sum_range_add_sum_Ico _ hn2).symm
    have h9 : |∑ k ∈ Finset.Ico (n ^ 2) N, ξ k ω| ≤ ((N - n ^ 2 : ℕ) : ℝ) * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hC k ω).trans_eq ?_)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h10 : ((N - n ^ 2 : ℕ) : ℝ) ≤ 3 * n := by
      have : N - n ^ 2 ≤ 3 * n := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      exact_mod_cast this
    rw [e2]
    exact (abs_add_le _ _).trans (by gcongr; exact h9.trans (by gcongr))
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  calc (N : ℝ)⁻¹ * |T N ω| ≤ ((n : ℝ) ^ 2)⁻¹ * (|T (n ^ 2) ω| + 3 * n * C) := by gcongr
    _ = _ := by field_simp

/-- The strong law for the conditional means along a disintegration. -/
theorem ae_tendsto_avg_kernel {E : Type*} {mE : MeasurableSpace E} {x : Ω → E}
    {κ : Kernel E Ω} [IsMarkovKernel κ] (hκ : κ ∘ₘ (P.map x) = P)
    (hm : ∀ k, Measurable (ξ k)) (hC : ∀ k ω, |ξ k ω| ≤ C)
    (ho : ∀ k l, k + s ≤ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0) :
    ∀ᵐ u ∂(P.map x),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, ξ k ω ∂(κ u)) atTop (𝓝 0) := by
  have h := ae_tendsto_avg_of_orth hm hC ho
  rw [← hκ] at h
  filter_upwards [Measure.ae_ae_of_ae_comp h] with u hu
  have hi : ∀ k, Integrable (ξ k) (κ u) := fun k =>
    Integrable.of_bound (hm k).aestronglyMeasurable C (Eventually.of_forall fun ω => hC k ω)
  have e : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, ξ k ω ∂(κ u)
      = ∫ ω, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ξ k ω ∂(κ u) := fun N => by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
  simp only [e]
  rw [← integral_zero Ω ℝ (μ := κ u)]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun N =>
    ((Finset.measurable_sum _ fun k _ => hm k).const_mul _).aestronglyMeasurable) (integrable_const _)
    (fun N => Eventually.of_forall fun ω => ?_) hu
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ω)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have h1 : |∑ k ∈ Finset.range N, ξ k ω| ≤ N * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hC k ω).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hC0
  · rw [inv_mul_cancel_left₀ (by exact_mod_cast hN)]

end NormalityBeyondPisot
