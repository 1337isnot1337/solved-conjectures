import Conjectures.NonpowerWordMoveLaw

/-! Compute the integral of a bounded continuous test for one selected
pair. The continuous weight is only bounded on the relevant support. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {μ : Measure RankSpace} [IsProbabilityMeasure μ]

theorem limitMove_integral (F : RankTest) (x : RankSpace) (p : ℕ × ℕ) :
    (∫ u, F (movePoint p (x,u)) ∂unitUniform) = limitMove F x p.1 p.2 := by
  unfold limitMove movePoint
  by_cases h : p.1 = p.2
  · simp only [ite_eq_left h]
  simp only [ite_eq_right h,integral_const,probReal_univ,one_smul]

theorem limitMove_bound (F : RankTest) (x : RankSpace) (i j : ℕ) :
    |limitMove F x i j| ≤ ‖F‖ := by
  rw [← limitMove_integral F x (i,j),← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ =>
    F.norm_coe_le_norm _)).trans_eq (by rw [probReal_univ,mul_one])

def pairTest (F : RankTest) (p : ℕ × ℕ) (x : RankSpace) :=
  x p.1 * x p.2 * limitMove F x p.1 p.2

theorem weighted_bound {x : RankSpace} (hx : massPartition x) (i j : ℕ)
    {v c : ℝ} (h : |v| ≤ c) : |x i * x j * v| ≤ c := by
  have hb := subPartition_cube hx.sub
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hx.1 i) (hx.1 j))]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (hx.1 j) (hb i).2).trans (hb j).2)).trans h

theorem integrable_pairTest (hm : ∀ᵐ x ∂μ, massPartition x) (F : RankTest) (p : ℕ × ℕ) :
    Integrable (pairTest F p) μ := by
  have hc : Continuous (pairTest F p) := ((continuous_apply p.1).mul
    (continuous_apply p.2)).mul (continuous_limitMove F _ _)
  refine Integrable.of_bound hc.aestronglyMeasurable ‖F‖ ?_
  filter_upwards [hm] with x hx
  rw [Real.norm_eq_abs]
  exact weighted_bound hx _ _ (limitMove_bound F x _ _)

theorem pairLaw_integral (hm : ∀ᵐ x ∂μ, massPartition x) (F : RankTest) (p : ℕ × ℕ) :
    (∫ y, F y ∂pairLaw μ p) = ∫ x, pairTest F p x ∂μ := by
  let f := fun z : RankSpace × ℝ => z.1 p.1 * z.1 p.2 * F (movePoint p z)
  have hc : Continuous f := (((continuous_apply p.1).comp continuous_fst).mul
    ((continuous_apply p.2).comp continuous_fst)).mul (F.continuous.comp (continuous_movePoint p))
  have hi : Integrable f (μ.prod unitUniform) := by
    refine Integrable.of_bound hc.aestronglyMeasurable ‖F‖ ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
    rw [Real.norm_eq_abs]
    exact weighted_bound hz _ _ (by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)
  rw [pairLaw,integral_map (continuous_movePoint p).measurable.aemeasurable
    F.continuous.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
      (measurable_pairWeight p) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  trans ∫ z, f z ∂(μ.prod unitUniform)
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
    rw [pairWeight,ENNReal.toReal_ofReal (mul_nonneg (hz.1 _) (hz.1 _)),smul_eq_mul]
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only [f,pairTest]
    rw [integral_const_mul,limitMove_integral]

end
end FerayNonpower
