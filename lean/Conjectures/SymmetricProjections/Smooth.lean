import Conjectures.SymmetricProjections.Support
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Odd functions of class `C^{1,1}` on the sphere

An odd function on the unit sphere is extended to a function `g` with `g (t • x) = t * g x` for all
real `t`. The function on the sphere is of class `C^{1,1}` if and only if `g` is differentiable away
from the origin and its derivative is Lipschitz on the sphere. The theorem `odd_linear` is the
general statement in Remark 3.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable {g : E → ℝ} (hom : ∀ (t : ℝ) x, g (t • x) = t * g x)
  (hdiff : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x)
include hom hdiff

/-- The derivative is homogeneous of degree 0. -/
lemma fderiv_smul {t : ℝ} (ht : t ≠ 0) {x : E} (hx : x ≠ 0) :
    fderiv ℝ g (t • x) = fderiv ℝ g x := by
  have h1 : HasFDerivAt (fun y => g (t • y))
      ((fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    (hdiff _ (smul_ne_zero ht hx)).hasFDerivAt.comp x
      ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul t)
  have h2 : HasFDerivAt (fun y => g (t • y)) (t • fderiv ℝ g x) x := by
    simp_rw [hom]
    exact (hdiff x hx).hasFDerivAt.const_mul t
  ext v
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul] at h3
  exact mul_left_cancel₀ ht h3

/-- Euler's identity. -/
lemma fderiv_self {x : E} (hx : x ≠ 0) : fderiv ℝ g x x = g x := by
  have h1 : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g ((1 : ℝ) • x) ((1 : ℝ) • x)) 1 := by
    have := (hdiff ((1 : ℝ) • x) (by simpa using hx)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x)
    exact this
  have h2 : HasDerivAt (fun t : ℝ => g (t • x)) (1 * g x) 1 := by
    simp_rw [hom]
    exact (hasDerivAt_id (1 : ℝ)).mul_const (g x)
  have := h1.unique h2
  rwa [one_smul, one_mul] at this

/-- The second-order estimate on the sphere. -/
lemma second_order {K : ℝ≥0} (hL : LipschitzOnWith K (fderiv ℝ g) (Metric.sphere 0 1)) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |g y - fderiv ℝ g x y| ≤ 8 * K * (1 - ⟪x, y⟫) := by
  have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; exact one_ne_zero
  have hy0 : y ≠ 0 := by rw [← norm_ne_zero_iff, hy]; exact one_ne_zero
  have hdn : ‖y - x‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
    rw [norm_sub_sq_real, hx, hy, real_inner_comm]; ring
  have hK : (0 : ℝ) ≤ K := K.2
  have hsph : ∀ z w : E, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖fderiv ℝ g z - fderiv ℝ g w‖ ≤ K * ‖z - w‖ := fun z w hz hw =>
    hL.norm_sub_le (by simpa using hz) (by simpa using hw)
  suffices h : |g y - fderiv ℝ g x y| ≤ 4 * K * ‖y - x‖ ^ 2 by rw [hdn] at h; linarith
  rcases le_total (‖y - x‖) (1 / 2) with hd | hd
  · -- the mean value inequality on the ball around `x`
    have hball : ∀ z ∈ Metric.closedBall x ‖y - x‖, z ≠ 0 ∧
        ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ 4 * K * ‖y - x‖ := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have h1 : 1 / 2 ≤ ‖z‖ := by
        have := norm_sub_norm_le x z
        rw [hx, norm_sub_rev] at this; linarith
      have hz0 : z ≠ 0 := by rw [← norm_pos_iff]; linarith
      refine ⟨hz0, ?_⟩
      have hzp := norm_pos_iff.2 hz0
      rw [← fderiv_smul hom hdiff (inv_ne_zero hzp.ne') hz0]
      refine (hsph _ _ (norm_normalize hz0) hx).trans ?_
      have h2 : ‖‖z‖⁻¹ • z - x‖ ≤ 2 * ‖z - x‖ := by
        have e : ‖z‖⁻¹ • z - x = (‖z‖⁻¹ • z - z) + (z - x) := by abel
        have h3 : ‖‖z‖⁻¹ • z - z‖ = |1 - ‖z‖| := by
          have e2 : ‖z‖⁻¹ • z - z = (‖z‖⁻¹ * (1 - ‖z‖)) • z := by
            rw [mul_sub, mul_one, inv_mul_cancel₀ hzp.ne']; module
          rw [e2, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs]
          field_simp
        have h4 : |1 - ‖z‖| ≤ ‖z - x‖ := by
          have := abs_norm_sub_norm_le x z
          rwa [hx, norm_sub_rev] at this
        rw [e]
        exact (norm_add_le _ _).trans (by rw [h3]; linarith)
      calc (K : ℝ) * ‖‖z‖⁻¹ • z - x‖ ≤ K * (2 * ‖y - x‖) := by gcongr; linarith
        _ ≤ 4 * K * ‖y - x‖ := by nlinarith [mul_nonneg hK (norm_nonneg (y - x))]
    have h1 := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := g) (f' := fderiv ℝ g) (φ := fderiv ℝ g x) (C := 4 * K * ‖y - x‖)
      (fun z hz => (hdiff z (hball z hz).1).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => (hball z hz).2) (Metric.mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [map_sub, fderiv_self hom hdiff hx0, Real.norm_eq_abs] at h1
    calc _ = |g y - g x - (fderiv ℝ g x y - g x)| := by congr 1; ring
      _ ≤ _ := h1
      _ = _ := by ring
  · have h1 : g y - fderiv ℝ g x y = (fderiv ℝ g y - fderiv ℝ g x) y := by
      rw [sub_apply, fderiv_self hom hdiff hy0]
    have h2 := ((fderiv ℝ g y - fderiv ℝ g x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hsph y x hy hx) (norm_nonneg y))
    rw [hy, mul_one, Real.norm_eq_abs] at h2
    rw [h1]
    refine h2.trans ?_
    have h3 : ‖y - x‖ ≤ 4 * ‖y - x‖ ^ 2 := by nlinarith
    calc (K : ℝ) * ‖y - x‖ ≤ K * (4 * ‖y - x‖ ^ 2) := by gcongr
      _ = _ := by ring

end

variable [FiniteDimensional ℝ E]

/-- **Remark 3.** Let `dim E ≥ 4` and let `g` be the homogeneous extension of an odd function of
class `C^{1,1}` on the unit sphere. Suppose that for every unit vector `u` there are a linear
function `⟪a, ·⟫` and a group `H` that fixes `u` and acts irreducibly on `u^⊥` such that
`g - ⟪a, ·⟫` is invariant under `H` on `u^⊥`. Then `g` is linear. -/
theorem odd_linear (hE : 4 ≤ Module.finrank ℝ E) {g : E → ℝ}
    (hom : ∀ (t : ℝ) x, g (t • x) = t * g x) (hdiff : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x)
    {K : ℝ≥0} (hL : LipschitzOnWith K (fderiv ℝ g) (Metric.sphere 0 1))
    (hsym : ∀ u : E, ‖u‖ = 1 → ∃ (H : Subgroup (Q E)) (a : E), Irr H u ∧
      ∀ φ ∈ H, ∀ x, ⟪u, x⟫ = 0 → g (φ x) - ⟪a, φ x⟫ = g x - ⟪a, x⟫) :
    ∃ b : E, ∀ x, g x = ⟪b, x⟫ := by
  classical
  borelize E
  have hd : Data g (fun x => if x = 0 then 0 else (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x))
      (8 * K) := by
    refine ⟨hom, fun t ht x => ?_, by simp, by positivity, fun x y hx => ?_⟩
    · rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simp only [smul_eq_zero, ht, hx, or_self, ite_false, fderiv_smul hom hdiff ht hx]
    · have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; exact one_ne_zero
      simp only [hx0, ite_false, InnerProductSpace.toDual_symm_apply]
      rcases eq_or_ne y 0 with rfl | hy
      · have := hom 0 0
        simp only [zero_smul, zero_mul] at this
        simp [this]
      have hy0 := norm_pos_iff.2 hy
      have h1 := second_order hom hdiff hL hx (norm_normalize hy)
      rw [hom, map_smul, smul_eq_mul, inner_smul_right, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hy0)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hy0.le
      rw [mul_inv_cancel_left₀ hy0.ne'] at h2
      refine h2.trans (le_of_eq ?_)
      field_simp
  refine hd.linear hE fun u hu => ?_
  obtain ⟨H, a, hH, hinv⟩ := hsym u hu
  refine hH.mono (fun φ hφ => ?_) fun φ hφ => hφ.1
  refine mem_Gam_of_translate hd.g_continuous hu (hH.fix φ hφ) (a := φ⁻¹ a - a) fun x hx => ?_
  have h1 := hinv φ hφ x hx
  rw [inner_sub_left, Q_inner_left, inv_inv]
  linarith

end SymmetricProjections
