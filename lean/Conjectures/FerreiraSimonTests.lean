import Conjectures.FerreiraSimonProducts

/-! Continuous test functions for the scaled stable laws, via polynomial
approximation on the compact range of their exponential transforms. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace Conjectures.FerreiraSimonStochastic

open Polynomial

/-- A positive stable law, specified by its defining Laplace transform. -/
def PositiveStable (a : ℝ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ z ∂μ, 0 < z) ∧
  ∀ t : ℝ, 0 ≤ t → (∫ z, Real.exp (-(t * z)) ∂μ) = Real.exp (-(t ^ a))

def scale (a u : ℝ) : ℝ := (u * Real.Gamma (1 - a)) ^ a⁻¹

def project (a u z : ℝ) : ℝ := Real.exp (-(scale a u * z))

theorem project_cont (a u : ℝ) : Continuous (project a u) := by
  unfold project
  fun_prop

theorem scale_pos {a u : ℝ} (ha' : a < 1) (hu : 0 < u) : 0 < scale a u :=
  Real.rpow_pos_of_pos (mul_pos hu (Real.Gamma_pos_of_pos (sub_pos.mpr ha'))) _

variable {a b u : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem project_mem (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ) :
    ∀ᵐ z ∂μ, project a u z ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [hμ.1] with z hz
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos (scale_pos ha' hu) hz).le)⟩

private theorem test_integrable (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun z => f (project a u z)) μ := by
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hf.norm.continuousOn
  apply (integrable_const c).mono' (hf.comp (project_cont a u)).aestronglyMeasurable
  filter_upwards [project_mem ha' hu hμ] with z hz
  exact hc (Set.mem_image_of_mem _ hz)

omit [IsProbabilityMeasure μ] in
private theorem project_moment (ha : 0 < a) (ha' : a < 1) (hu : 0 < u)
    (hμ : PositiveStable a μ) (j : ℕ) :
    (∫ z, (project a u z) ^ j ∂μ) =
      Real.exp (-(u * (j : ℝ) ^ a * Real.Gamma (1 - a))) := by
  have h := scale_pos ha' hu
  have hf : (fun z => (project a u z) ^ j) =
      fun z => Real.exp (-((j * scale a u) * z)) := by
    ext z
    rw [project, ← Real.exp_nat_mul, mul_neg, mul_assoc]
  rw [hf, hμ.2 _ (by positivity), Real.mul_rpow (by positivity) h.le, scale,
      Real.rpow_inv_rpow (mul_pos hu (Real.Gamma_pos_of_pos (sub_pos.mpr ha'))).le ha.ne']
  ring_nf

private theorem poly_limit (ha : 0 < a) (ha' : a < 1) (hu : 0 < u)
    (hμ : PositiveStable a μ) (p : ℝ[X]) :
    Tendsto (fun n => average a u n p.eval) atTop
      (𝓝 (∫ z, p.eval (project a u z) ∂μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp_rw [Polynomial.eval_add, avg_add]
    rw [integral_add (test_integrable ha' hu hμ p.continuous)
        (test_integrable ha' hu hμ q.continuous)]
    exact ihp.add ihq
  | monomial j c =>
    simp_rw [Polynomial.eval_monomial, avg_scale_pow]
    rw [integral_const_mul, project_moment ha ha' hu hμ]
    exact (grid_limit ha ha' hu j).const_mul c

private theorem integral_error (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x + ε) :
    (∫ z, f (project a u z) ∂μ) ≤ (∫ z, g (project a u z) ∂μ) + ε := by
  have hg' := test_integrable ha' hu hμ hg
  calc
    _ ≤ ∫ z, g (project a u z) + ε ∂μ := by
      apply integral_mono_ae (test_integrable ha' hu hμ hf) (hg'.add (integrable_const ε))
      filter_upwards [project_mem ha' hu hμ] with z hz
      exact h _ hz
    _ = _ := by rw [integral_add hg' (integrable_const ε)]; simp

/-- Monotone continuous tests vanishing on the excluded half-line. -/
theorem test_comparison (ha : 0 < a) (hab : a < b) (hb : b < 1) (hu : 0 < u)
    (hμ : PositiveStable a μ) (hν : PositiveStable b ν)
    {f : ℝ → ℝ} (hf : Continuous f) (hmono : Monotone f)
    (hzero : ∀ x ≤ Real.exp (-1), f x = 0) :
    (∫ z, f (project b u z) ∂ν) ≤ ∫ z, f (project a u z) ∂μ := by
  by_contra! h
  let ε := ((∫ z, f (project b u z) ∂ν) - ∫ z, f (project a u z) ∂μ) / 5
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε he
  have hx := integral_error hb hu hν hf p.continuous
    (ε := ε) (fun x hx => by linarith [(abs_lt.mp (hp x hx)).1])
  have hy := integral_error (hab.trans hb) hu hμ p.continuous hf
    (ε := ε) (fun x hx => by linarith [(abs_lt.mp (hp x hx)).2])
  have hv := le_of_tendsto_of_tendsto
    (poly_limit (ha.trans hab) hb hu hν p)
    ((poly_limit ha (hab.trans hb) hu hμ p).add_const (2 * ε))
    ((eventually_ne_atTop 0).mono fun _ hn => compare_grid ha hab hu hmono hzero hp hn)
  dsimp [ε] at hx hy hv
  linarith

end Conjectures.FerreiraSimonStochastic
