import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Shape.Unique
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Theorem
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
import Conjectures.LimitShapeChain
import Conjectures.LimitShapeFamily

/-!
# The time constant

The shape theorem gives a norm with directional limits and with uniform convergence. The norm is
determined by its values on the lattice, and in each direction it is at most the mean passage
time.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-- A norm is the time constant of an edge law if passage times from the origin to the multiples
of each lattice point, divided by the multiple, converge almost surely to the norm of the
point. -/
def IsTimeConstant (ν : Measure ℝ≥0) (μ : PlaneNorm) : Prop :=
  ∀ z : ℤ × ℤ, ∀ᵐ ω ∂law ν,
    Tendsto (fun n : ℕ => (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 (μ.1 (toPlane z)))

theorem continuous_planeNorm (μ : PlaneNorm) : Continuous μ.1 := by
  have h := μ.1.convexOn.continuousOn isOpen_univ
  exact continuousOn_univ.1 h

/-- A closed set that contains all rational points is the whole plane. -/
theorem eq_univ_of_rational {C : Set Plane} (hC : IsClosed C)
    (h : ∀ (z : ℤ × ℤ) (n : ℕ), 0 < n → (n : ℝ)⁻¹ • toPlane z ∈ C) (x : Plane) : x ∈ C := by
  have hfl : ∀ a : ℝ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⌊(n : ℝ) * a⌋) atTop (𝓝 a) := by
    intro a
    have h1 : Tendsto (fun n : ℕ => a - (n : ℝ)⁻¹) atTop (𝓝 (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n hn
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h2 := Int.lt_floor_add_one ((n : ℝ) * a)
      rw [inv_mul_eq_div, le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne']
      linarith
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h2 := Int.floor_le ((n : ℝ) * a)
      rw [inv_mul_eq_div, div_le_iff₀ hn']
      linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (⌊(n : ℝ) * x 0⌋, ⌊(n : ℝ) * x 1⌋)) atTop
      (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => ![(n : ℝ)⁻¹ * ⌊(n : ℝ) * x 0⌋, (n : ℝ)⁻¹ * ⌊(n : ℝ) * x 1⌋])
        atTop (𝓝 x.ofLp) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      fin_cases i
      · exact hfl _
      · exact hfl _
    have h2 := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto x.ofLp).comp h1
    refine h2.congr fun n => ?_
    ext i
    fin_cases i <;> simp [toPlane]
  refine hC.mem_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact h _ n hn

section

variable {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]

theorem exists_isShapeNorm (h0 : ν {0} < 1 / 2) (hm : moment ν < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm (law ν) μ := by
  refine Strict.Shape.exists_isShapeNorm_of_iid (isIIDWeights_law ν) (h0.trans_le ?_) hm
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
  exact ENNReal.ofReal_le_ofReal Strict.half_le_bondCriticalProb

theorem tendsto_nsmul_cofinite {z : ℤ × ℤ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => n • z) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  refine Function.Injective.tendsto_cofinite fun a b hab => ?_
  have h1 : a * supNorm z = b * supNorm z := by
    rw [← supNorm_nsmul, ← supNorm_nsmul]; exact congrArg _ hab
  have h2 : supNorm z ≠ 0 := by
    intro h
    refine hz ?_
    simp only [supNorm] at h
    ext <;> simp <;> omega
  exact mul_right_cancel₀ h2 h1

omit [IsProbabilityMeasure ν] in
theorem IsTimeConstant.of_isShapeNorm {μ : PlaneNorm} (h : IsShapeNorm (law ν) μ) :
    IsTimeConstant ν μ := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · refine ae_of_all _ fun ω => ?_
    simp [passageTime_self, toPlane_zero]
  · filter_upwards [h] with ω hω
    have h1 := (hω.comp (tendsto_nsmul_cofinite hz)).mul_const ‖toPlane z‖
    rw [zero_mul] at h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hz' : 0 < ‖toPlane z‖ := norm_pos_iff.2 (toPlane_ne_zero hz)
    simp only [Function.comp_apply, toPlane_nsmul, map_smul_eq_mul, norm_smul, Real.norm_natCast]
    rw [Real.norm_eq_abs, show (passageTime ω 0 (n • z) : ℝ) / n - μ.1 (toPlane z) =
      ((passageTime ω 0 (n • z) : ℝ) - n * μ.1 (toPlane z)) / n by field_simp, abs_div,
      Nat.abs_cast]
    field_simp

theorem IsTimeConstant.unique {μ μ' : PlaneNorm} (h : IsTimeConstant ν μ)
    (h' : IsTimeConstant ν μ') : μ = μ' := by
  refine Subtype.ext (seminorm_eq_of_eq_on_lattice fun z => ?_)
  obtain ⟨ω, h1, h2⟩ := ((h z).and (h' z)).exists
  exact tendsto_nhds_unique h1 h2

/-- Mean passage times over the multiples of a point approach the time constant from above. -/
theorem IsTimeConstant.eq_iInf {μ : PlaneNorm} (h : IsTimeConstant ν μ) (hm : moment ν < ∞)
    {z : ℤ × ℤ} (hz : z ≠ 0) : μ.1 (toPlane z) =
      ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂law ν) / (n + 1) := by
  have h1 := ae_tendsto_passageTime_div (isIIDWeights_law ν) hz
    (integrable_passageTime (isIIDWeights_law ν) hm 0 z)
  obtain ⟨ω, h2, h3⟩ := ((h z).and h1).exists
  exact tendsto_nhds_unique h2 h3

omit [IsProbabilityMeasure ν] in
theorem integral_passageTime (z : ℤ × ℤ) : ∫ ω, (passageTime ω 0 z : ℝ) ∂law ν =
    (∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂law ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => NNReal.coe_nonneg _)
    (measurable_passageTime_real _ _).aestronglyMeasurable]
  simp only [ENNReal.ofReal_coe_nnreal]

theorem IsTimeConstant.le_mean {μ : PlaneNorm} (h : IsTimeConstant ν μ) (hm : moment ν < ∞)
    (z : ℤ × ℤ) : μ.1 (toPlane z) ≤ (∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂law ν).toReal := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [toPlane_zero]
  · rw [h.eq_iInf hm hz, ← integral_passageTime]
    refine (ciInf_le ⟨0, ?_⟩ 0).trans (le_of_eq (by simp))
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (integral_nonneg fun ω => NNReal.coe_nonneg _) (by positivity)

end

end LimitShapes
