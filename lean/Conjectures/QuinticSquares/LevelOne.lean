import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A vanishing criterion at level one
-/

namespace QuinticSquares

open UpperHalfPlane ModularForm SlashInvariantForm Complex Filter Topology
open scoped ModularForm MatrixGroups Manifold Real

set_option backward.isDefEq.respectTransparency.types false in
/-- A holomorphic function on the upper half plane with the transformation law of a level one
modular form of weight `12m`, decaying faster than `exp(-2πm Im τ)`, is zero. -/
theorem levelOne_eq_zero {P : ℂ → ℂ} {m : ℕ} (hol : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ P τ)
    (hT : ∀ τ : ℂ, 0 < τ.im → P (τ + 1) = P τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → P (-1 / τ) = τ ^ (12 * m) * P τ)
    {C : ℝ} (hC : ∀ τ : ℂ, 1 ≤ τ.im → ‖P τ‖ ≤ C * Real.exp (-(2 * π * m + π) * τ.im)) :
    ∀ τ : ℂ, 0 < τ.im → P τ = 0 := by
  let f : ℍ → ℂ := fun z ↦ P z / discriminant z ^ m
  have hΔS : ∀ z : ℍ, discriminant (ModularGroup.S • z) = (z : ℂ) ^ 12 * discriminant z := by
    intro z
    have h := congrFun discriminant_S_invariant z
    rw [SL_slash_apply] at h
    have h2 : (denom (ModularGroup.S : GL (Fin 2) ℝ) z : ℂ) = z := by simp [denom, ModularGroup.S]
    rw [h2] at h
    rw [← h]
    have := z.ne_zero
    rw [zpow_neg]
    field_simp
  have hΔT : ∀ z : ℍ, discriminant (ModularGroup.T • z) = discriminant z := by
    intro z
    have h := congrFun discriminant_T_invariant z
    rw [SL_slash_apply] at h
    have h2 : (denom (ModularGroup.T : GL (Fin 2) ℝ) z : ℂ) = 1 := by simp [denom, ModularGroup.T]
    rw [h2] at h
    simpa using h
  have hfS : f ∣[(0 : ℤ)] ModularGroup.S = f := by
    ext z
    rw [SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one, f]
    rw [hΔS, modular_S_smul]
    have h1 := hS z z.2
    have h2 : (((⟨(-(z : ℂ))⁻¹, z.im_inv_neg_coe_pos⟩ : ℍ) : ℍ) : ℂ) = -1 / (z : ℂ) := by
      change (-(z : ℂ))⁻¹ = _
      rw [inv_neg, neg_div, one_div]
    rw [h2, h1, mul_pow, ← pow_mul]
    have := z.ne_zero
    exact mul_div_mul_left _ _ (pow_ne_zero _ this)
  have hfT : f ∣[(0 : ℤ)] ModularGroup.T = f := by
    ext z
    rw [SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one, f]
    rw [hΔT, modular_T_smul]
    have h2 : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) + 1 := by rw [coe_vadd]; push_cast; ring
    rw [h2, hT z z.2]
  have hzero : IsZeroAtImInfty f := by
    have h1 := exp_isBigO_discriminant.pow m
    have h2 : (fun z : ℍ ↦ P z) =O[atImInfty] fun z : ℍ ↦
        Real.exp (-(2 * π * m + π) * z.im) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      rw [Filter.eventually_iff, atImInfty_mem]
      refine ⟨1, fun z hz ↦ ?_⟩
      have := hC z hz
      change ‖P z‖ ≤ C * ‖Real.exp (-(2 * π * m + π) * z.im)‖
      rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h3 : f =O[atImInfty] fun z : ℍ ↦ Real.exp (-π * z.im) := by
      have h4 := h2.mul (h1.inv_rev (by
        refine Filter.Eventually.of_forall fun z hz ↦ ?_
        exact absurd hz (pow_ne_zero _ (Real.exp_ne_zero _))))
      refine (h4.congr_left fun z ↦ by simp [f, div_eq_mul_inv]).trans ?_
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [one_mul]
      refine le_of_eq (congrArg _ ?_)
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    refine h3.trans_tendsto ?_
    have h5 : Tendsto (fun z : ℍ ↦ -π * z.im) atImInfty atBot :=
      (tendsto_comap (f := UpperHalfPlane.im) (x := atTop)).const_mul_atTop_of_neg
        (by have := Real.pi_pos; linarith)
    exact Real.tendsto_exp_atBot.comp h5
  let F : CuspForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact slash_action_generators_SL2Z hfS hfT A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        have hΔ := (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo')
        refine DifferentiableOn.congr (f := fun z ↦ P z /
          ((CuspForm.discriminant : ℍ → ℂ) ∘ ofComplex) z ^ m) ?_ ?_
        · refine DifferentiableOn.div (fun z hz ↦ (hol z hz).differentiableWithinAt)
            (hΔ.pow m) fun z hz ↦ ?_
          simp only [Function.comp, CuspForm.coe_discriminant]
          exact pow_ne_zero _ (discriminant_ne_zero _)
        · intro z hz
          simp only [Function.comp, SlashInvariantForm.coe_mk, f, ofComplex_apply_of_im_pos hz,
            CuspForm.coe_discriminant]
      zero_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        change IsZeroAtImInfty (f ∣[(0 : ℤ)] γ)
        rw [slash_action_generators_SL2Z hfS hfT]
        exact hzero }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  have hc0 : c = 0 := by
    have h1 : Tendsto f atImInfty (𝓝 c) := by
      have : f = Function.const ℍ c := hc
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 hzero
  intro τ hτ
  have h1 : f ⟨τ, hτ⟩ = 0 := by
    have := congrFun hc ⟨τ, hτ⟩
    rw [hc0] at this; exact this
  rcases div_eq_zero_iff.1 h1 with h | h
  · exact h
  · exact absurd h (pow_ne_zero _ (discriminant_ne_zero _))

end QuinticSquares
