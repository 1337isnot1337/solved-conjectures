import Conjectures.PisotRajchmanNormality.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# No rate is independent of the modulus of continuity
-/

open MeasureTheory Filter Topology Finset
open scoped Finset

namespace EffectiveSelfSimilarNormality

/-- Points of the circle have measure zero. -/
lemma volume_singleton_circle (z : UnitAddCircle) : volume ({z} : Set UnitAddCircle) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have h1 : ({z} : Set UnitAddCircle) ⊆ Metric.closedBall z (ε / 2) := by
    rw [Set.singleton_subset_iff]; exact Metric.mem_closedBall_self (by positivity)
  refine (measure_mono h1).trans ?_
  rw [AddCircle.volume_closedBall]
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq ?_)
  rw [mul_div_cancel₀ _ (two_ne_zero), ENNReal.ofReal_coe_nnreal]

/-- The error functional: the average over the samples `y 0, …, y (N - 1)` minus the integral. -/
noncomputable def errorFunctional (y : ℕ → UnitAddCircle) (N : ℕ) : C(UnitAddCircle, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => (N : ℝ)⁻¹ * ∑ n ∈ range N, f (y n) - ∫ z, f z
      map_add' := fun f g => by
        have hf : Integrable (fun z => f z) (volume : Measure UnitAddCircle) :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hg : Integrable (fun z => g z) (volume : Measure UnitAddCircle) :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp only [ContinuousMap.add_apply]
        rw [sum_add_distrib, integral_add hf hg]; ring
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← mul_sum, integral_const_mul]; ring }
    2 fun f => by
      have h1 : |(N : ℝ)⁻¹ * ∑ n ∈ range N, f (y n)| ≤ ‖f‖ := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹), inv_mul_le_iff₀ hN0]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => f.norm_coe_le_norm (y n)).trans ?_)
        simp
      have h2 : ‖∫ z, f z‖ ≤ ‖f‖ := by
        have := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle)) (f := f)
          (ae_of_all _ fun z => f.norm_coe_le_norm z)
        simpa using this
      change ‖(N : ℝ)⁻¹ * ∑ n ∈ range N, f (y n) - ∫ z, f z‖ ≤ _
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs]; linarith

lemma errorFunctional_apply (y : ℕ → UnitAddCircle) (N : ℕ) (f : C(UnitAddCircle, ℝ)) :
    errorFunctional y N f = (N : ℝ)⁻¹ * ∑ n ∈ range N, f (y n) - ∫ z, f z := rfl

/-- The error functional of a nonempty sample has norm two. -/
theorem norm_errorFunctional (y : ℕ → UnitAddCircle) {N : ℕ} (hN : 1 ≤ N) :
    ‖errorFunctional y N‖ = 2 := by
  classical
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let F : Set UnitAddCircle := ((range N).image y : Finset UnitAddCircle)
  have hF : F.Finite := Finset.finite_toSet _
  have hne : F.Nonempty := ⟨y 0, by
    simp only [F, coe_image]; exact ⟨0, mem_coe.2 (mem_range.2 hN), rfl⟩⟩
  -- functions equal to one on the sample and minus one away from it
  let g : ℕ → C(UnitAddCircle, ℝ) := fun k =>
    ⟨fun z => 2 * max 0 (1 - k * Metric.infDist z F) - 1, by
      have := Metric.continuous_infDist_pt F; fun_prop⟩
  have hg : ∀ k z, g k z = 2 * max 0 (1 - k * Metric.infDist z F) - 1 := fun _ _ => rfl
  have hg1 : ∀ k z, ‖g k z‖ ≤ 1 := fun k z => by
    have h1 : 0 ≤ (k : ℝ) * Metric.infDist z F := mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg
    have h2 : max 0 (1 - k * Metric.infDist z F) ≤ 1 := max_le zero_le_one (by linarith)
    have h3 : 0 ≤ max 0 (1 - k * Metric.infDist z F) := le_max_left _ _
    rw [hg, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hval : ∀ k, (N : ℝ)⁻¹ * ∑ n ∈ range N, g k (y n) = 1 := fun k => by
    rw [sum_congr rfl fun n hn => show g k (y n) = 1 by
      have h1 : y n ∈ F := by simp only [F, coe_image]; exact ⟨n, by simpa using hn, rfl⟩
      rw [hg, Metric.infDist_zero_of_mem h1]; norm_num]
    simp [hN0.ne']
  have hint : Tendsto (fun k => ∫ z, g k z) atTop (𝓝 (∫ _z : UnitAddCircle, (-1 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (g k).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hg1 k)) ?_
    have hF0 : ∀ᵐ z : UnitAddCircle, z ∉ F := by
      refine measure_eq_zero_iff_ae_notMem.1 ?_
      rw [← Set.biUnion_of_singleton F]
      exact (measure_biUnion_null_iff hF.countable).2 fun z _ => volume_singleton_circle z
    filter_upwards [hF0] with z hz
    have h1 : 0 < Metric.infDist z F := (hF.isClosed.notMem_iff_infDist_pos hne).1 hz
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / Metric.infDist z F)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have h2 : 1 ≤ (k : ℝ) * Metric.infDist z F := by
      rw [← div_le_iff₀ h1]; exact hk₀.le.trans (by exact_mod_cast hk)
    rw [hg, max_eq_left (by linarith)]; norm_num
  have hT : Tendsto (fun k => errorFunctional y N (g k)) atTop (𝓝 2) := by
    simp only [errorFunctional_apply, hval]
    have := hint.const_sub 1
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using this
  refine le_of_tendsto' hT fun k => ?_
  refine (le_abs_self _).trans (((errorFunctional y N).le_opNorm (g k)).trans ?_)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact (ContinuousMap.norm_le _ zero_le_one).2 (hg1 k)

/-- **No rate is independent of the function.** For every sequence of points on the circle and every
positive sequence `ρ` tending to zero there is a continuous function whose error is not `O(ρ)`. -/
theorem exists_not_isBigO (y : ℕ → UnitAddCircle) {ρ : ℕ → ℝ} (hρ : ∀ N, 0 < ρ N)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ f : C(UnitAddCircle, ℝ),
      ¬ (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, f (y n) - ∫ z, f z) =O[atTop] ρ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun N => (ρ N)⁻¹ • errorFunctional y N) (by
    intro f
    obtain ⟨C, hC⟩ := (hcon f).bound
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
    refine ⟨max C (∑ N ∈ range N₀, ‖(ρ N)⁻¹ • errorFunctional y N f‖), fun N => ?_⟩
    rw [_root_.smul_apply]
    rcases lt_or_ge N N₀ with h | h
    · exact (single_le_sum (f := fun N => ‖(ρ N)⁻¹ • errorFunctional y N f‖)
        (fun _ _ => norm_nonneg _) (mem_range.2 h)).trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      have h1 := hN₀ N h
      rw [Real.norm_of_nonneg (hρ N).le] at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hρ N).le), inv_mul_le_iff₀ (hρ N), mul_comm]
      exact h1)
  have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
  obtain ⟨N, h1, h2⟩ := ((hρ0.eventually (gt_mem_nhds (div_pos two_pos hC1))).and
    (eventually_ge_atTop 1)).exists
  have h3 := hC N
  rw [norm_smul, norm_errorFunctional y h2, Real.norm_of_nonneg (inv_nonneg.2 (hρ N).le),
    inv_mul_le_iff₀ (hρ N)] at h3
  rw [lt_div_iff₀ hC1] at h1
  have h4 : ρ N * C ≤ ρ N * max C 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hρ N).le
  linarith

end EffectiveSelfSimilarNormality
