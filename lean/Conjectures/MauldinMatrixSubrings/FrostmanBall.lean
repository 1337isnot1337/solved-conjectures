import Conjectures.MauldinMatrixSubrings.Frostman
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Frostman's lemma in finite-dimensional spaces

The ball form of Frostman's lemma, for analytic subsets of a finite-dimensional real normed space.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

/-- `μ` gives mass at most `C r^d` to every ball of radius `r`. -/
def BallBound {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] (μ : Measure V) (d : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (x : V) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)

variable {ι : Type*} [Fintype ι]

theorem ballBound_of_cubes {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ q, μ (cset q) ≤ C * wt d q.1) : BallBound μ d := by
  refine ⟨C * 3 ^ Fintype.card ι * ENNReal.ofReal (2 ^ d) + 1, by finiteness, fun x r hr => ?_⟩
  rcases le_or_gt r 1 with h1 | h1
  · obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one hr h1 (y := (2 : ℝ)⁻¹) (by positivity)
      (by norm_num)
    have hsub : closedBall x r ⊆ ⋃ q ∈ nbr n (idx n x), cset q := by
      intro y hy
      refine mem_iUnion₂.2 ⟨(n, idx n y), mem_nbr fun i => ?_, rfl⟩
      rw [abs_sub_comm, ← inv_pow]
      exact ((dist_le_pi_dist y x i).trans hy).trans n2
    have hwt : wt d n ≤ ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (r ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity), wt, two_rpow_neg_mul,
        ← Real.mul_rpow (by norm_num) hr.le]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hd.le)
      rw [pow_succ, inv_pow] at n1
      linarith
    calc μ (closedBall x r) ≤ ∑' q : nbr n (idx n x), μ (cset q.1) :=
          (measure_mono hsub).trans (measure_biUnion_le _ (to_countable _) _)
      _ ≤ ∑' q : nbr n (idx n x), C * wt d q.1.1 := ENNReal.tsum_le_tsum fun q => h _
      _ = C * W d (nbr n (idx n x)) := by rw [ENNReal.tsum_mul_left, W_eq_tsum]
      _ ≤ C * (3 ^ Fintype.card ι * (ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (r ^ d))) := by
          gcongr; exact (W_nbr_le d n _).trans (by gcongr)
      _ = C * 3 ^ Fintype.card ι * ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (r ^ d) := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · calc μ (closedBall x r) ≤ 1 * 1 := by rw [one_mul]; exact prob_le_one
      _ ≤ _ := by
        gcongr
        · exact le_add_self
        · rw [ENNReal.one_le_ofReal]; exact Real.one_le_rpow h1.le hd.le

/-- **Frostman's lemma** for analytic subsets of a finite-dimensional real normed space. -/
theorem exists_frostman_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {A : Set V} (hA : AnalyticSet A)
    {d : ℝ} (hd : 0 < d) (h : ENNReal.ofReal d < dimH A) : ∃ K ⊆ A, IsCompact K ∧ ∃ μ : Measure V,
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ BallBound μ d := by
  let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨K, hKA, hK, μ, hμ, hμK, C, hC, hb⟩ := exists_frostman
    (hA.image_of_continuous e.continuous) hd (by rwa [e.dimH_image])
  refine ⟨e.symm '' K, ?_, hK.image e.symm.continuous, μ.map e.symm, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hKA hx
    simpa using hy
  · exact (Measure.isProbabilityMeasure_map_iff e.symm.continuous.measurable.aemeasurable).2 hμ
  · rw [Measure.map_apply e.symm.continuous.measurable
      (hK.image e.symm.continuous).measurableSet.compl]
    refine measure_mono_null (fun x hx hxK => hx (mem_image_of_mem _ hxK)) hμK
  · obtain ⟨C', hC', hb'⟩ := ballBound_of_cubes hd hC hb
    set L : ℝ := ‖(e : V →L[ℝ] (Fin (finrank ℝ V) → ℝ))‖ + 1 with hL
    have hL0 : 0 < L := by positivity
    refine ⟨C' * ENNReal.ofReal (L ^ d), by finiteness, fun x r hr => ?_⟩
    rw [Measure.map_apply e.symm.continuous.measurable measurableSet_closedBall]
    have : e.symm ⁻¹' closedBall x r ⊆ closedBall (e x) (L * r) := by
      intro y hy
      have h1 : dist (e (e.symm y)) (e x) ≤ ‖(e : V →L[ℝ] (Fin (finrank ℝ V) → ℝ))‖ *
          dist (e.symm y) x := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (e : V →L[ℝ] (Fin (finrank ℝ V) → ℝ)).le_opNorm _
      rw [e.apply_symm_apply] at h1
      have h2 : dist (e.symm y) x ≤ r := hy
      exact h1.trans (by
        have := norm_nonneg (e : V →L[ℝ] (Fin (finrank ℝ V) → ℝ))
        calc _ ≤ ‖(e : V →L[ℝ] (Fin (finrank ℝ V) → ℝ))‖ * r := by gcongr
          _ ≤ L * r := by gcongr; rw [hL]; linarith)
    refine (measure_mono this).trans ((hb' _ _ (by positivity)).trans ?_)
    rw [Real.mul_rpow hL0.le hr.le, ENNReal.ofReal_mul (by positivity), mul_assoc]

end

end MauldinMatrixSubrings
