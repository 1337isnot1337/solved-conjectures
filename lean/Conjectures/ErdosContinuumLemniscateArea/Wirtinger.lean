import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Wirtinger derivatives

`HasWirt f a b z` says that the real derivative of `f : ℂ → ℂ` at `z` is `v ↦ a v + b conj v`.
This file has the rules of calculus for such pairs, the formula `|a|² - |b|²` for the real
Jacobian, and the divergence theorem for vector fields with compact support.
-/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The real linear map `v ↦ a v + b conj v`. -/
def wirt (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a +
    (ContinuousLinearMap.mul ℝ ℂ b).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma wirt_apply (a b v : ℂ) : wirt a b v = a * v + b * conj v := by simp [wirt]

/-- The function `f` is real differentiable at `z` with `∂f = a` and `∂̄f = b`. -/
def HasWirt (f : ℂ → ℂ) (a b z : ℂ) : Prop := HasFDerivAt f (wirt a b) z

variable {f g : ℂ → ℂ} {a b c d z : ℂ}

lemma HasWirt.congr_vals (h : HasWirt f a b z) (ha : a = c) (hb : b = d) : HasWirt f c d z := by
  subst ha; subst hb; exact h

lemma HasWirt.congr (h : HasWirt f a b z) (hg : g =ᶠ[𝓝 z] f) : HasWirt g a b z :=
  h.congr_of_eventuallyEq hg

lemma HasWirt.continuousAt (h : HasWirt f a b z) : ContinuousAt f z := HasFDerivAt.continuousAt h

lemma HasWirt.of_eq {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) (e : ∀ v, L v = a * v + b * conj v) :
    HasWirt f a b z := by
  have : L = wirt a b := by ext1; simp [e]
  rw [HasWirt, ← this]; exact h

lemma hasWirt_const (c z : ℂ) : HasWirt (fun _ => c) 0 0 z :=
  .of_eq (hasFDerivAt_const c z) (by simp)

lemma hasWirt_id (z : ℂ) : HasWirt (fun w => w) 1 0 z :=
  .of_eq (hasFDerivAt_id z) (by simp)

lemma _root_.HasDerivAt.hasWirt (h : HasDerivAt f a z) : HasWirt f a 0 z :=
  .of_eq (h.hasFDerivAt.restrictScalars ℝ) fun v => by simp [mul_comm]

lemma HasWirt.conj (h : HasWirt f a b z) : HasWirt (fun w => conj (f w)) (conj b) (conj a) z :=
  .of_eq ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h) fun v => by
    simp [add_comm]

lemma hasWirt_conj (z : ℂ) : HasWirt (fun w => conj w) 0 1 z := by simpa using (hasWirt_id z).conj

lemma HasWirt.add (h : HasWirt f a b z) (h' : HasWirt g c d z) :
    HasWirt (fun w => f w + g w) (a + c) (b + d) z :=
  .of_eq (HasFDerivAt.add h h') fun v => by simp; ring

lemma HasWirt.sub (h : HasWirt f a b z) (h' : HasWirt g c d z) :
    HasWirt (fun w => f w - g w) (a - c) (b - d) z :=
  .of_eq (HasFDerivAt.sub h h') fun v => by simp; ring

lemma HasWirt.neg (h : HasWirt f a b z) : HasWirt (fun w => -f w) (-a) (-b) z :=
  .of_eq (HasFDerivAt.neg h) fun v => by simp; ring

lemma HasWirt.mul (h : HasWirt f a b z) (h' : HasWirt g c d z) :
    HasWirt (fun w => f w * g w) (a * g z + f z * c) (b * g z + f z * d) z :=
  .of_eq (HasFDerivAt.mul h h') fun v => by simp; ring

lemma HasWirt.const_mul (k : ℂ) (h : HasWirt f a b z) :
    HasWirt (fun w => k * f w) (k * a) (k * b) z :=
  ((hasWirt_const k z).mul h).congr_vals (by simp) (by simp)

lemma HasWirt.inv (h : HasWirt f a b z) (h0 : f z ≠ 0) :
    HasWirt (fun w => (f w)⁻¹) (-a / f z ^ 2) (-b / f z ^ 2) z :=
  .of_eq (((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).comp z h) fun v => by
    simp; ring

/-- Composition of a real function of one variable with a real function on the plane. -/
lemma HasWirt.real_comp {φ : ℝ → ℝ} {u : ℂ → ℝ} {φ' : ℝ} (h : HasWirt (fun w => (u w : ℂ)) a b z)
    (hφ : HasDerivAt φ φ' (u z)) : HasWirt (fun w => (φ (u w) : ℂ)) (φ' * a) (φ' * b) z := by
  have h1 : HasFDerivAt u (Complex.reCLM.comp (wirt a b)) z := by
    have := Complex.reCLM.hasFDerivAt.comp z h
    simpa [Function.comp_def] using this
  have h2 : ∀ v, ((Complex.reCLM.comp (wirt a b) v : ℝ) : ℂ) = wirt a b v := by
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp z h1
    have h4 := HasFDerivAt.unique h3 h
    intro v
    simpa using congrArg (fun L => L v) h4
  refine .of_eq (Complex.ofRealCLM.hasFDerivAt.comp z (hφ.hasFDerivAt.comp z h1)) fun v => ?_
  have := h2 v
  simp only [ContinuousLinearMap.comp_apply, wirt_apply, Complex.reCLM_apply] at this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    wirt_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, this]
  ring

lemma HasWirt.sq_norm (h : HasWirt f a b z) :
    HasWirt (fun w => ((‖f w‖ ^ 2 : ℝ) : ℂ)) (a * conj (f z) + f z * conj b)
      (b * conj (f z) + f z * conj a) z := by
  refine (h.mul h.conj).congr (Eventually.of_forall fun w => ?_)
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma hasWirt_sq_norm (z : ℂ) : HasWirt (fun w => ((‖w‖ ^ 2 : ℝ) : ℂ)) (conj z) z z :=
  (hasWirt_id z).sq_norm.congr_vals (by simp) (by simp)

/-- The real Jacobian. -/
lemma det_wirt (a b : ℂ) : (wirt a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **The divergence theorem** for a continuously differentiable field `X` with compact support.
The divergence of `X` is `2 Re ∂X`. -/
theorem integral_div_eq_zero {X : ℂ → ℂ} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    {A B : ℂ → ℂ} (h : ∀ z, HasWirt X (A z) (B z) z) : ∫ z, 2 * (A z).re = 0 := by
  have hint : ∀ v : ℂ, Integrable (fun z => fderiv ℝ X z v) := by
    intro v
    refine Continuous.integrable_of_hasCompactSupport
      ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const) ?_
    exact (hc.fderiv ℝ).mono' (fun z hz => subset_closure fun h => hz (by simp [h]))
  have hzero : ∀ v : ℂ, ∫ z, fderiv ℝ X z v = 0 := by
    intro v
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ : ℂ => (1 : ℂ)) (g := X) (v := v) (by simp) (by simpa using hint v)
      (by simpa using hX.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun z _ => hX.differentiable one_ne_zero z)
    simpa using h
  have e : ∀ z, 2 * (A z).re = (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im := by
    intro z
    rw [(show HasFDerivAt X _ z from h z).fderiv]
    simp; ring
  simp_rw [e]
  have h1 := Complex.reCLM.integral_comp_comm (hint 1)
  have h2 := Complex.imCLM.integral_comp_comm (hint Complex.I)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, hzero] at h1 h2
  have h3 := integral_add (Complex.reCLM.integrable_comp (hint 1))
    (Complex.imCLM.integrable_comp (hint Complex.I))
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h3
  rw [h3, h1, h2]; simp

end

end ErdosContinuumLemniscateArea
