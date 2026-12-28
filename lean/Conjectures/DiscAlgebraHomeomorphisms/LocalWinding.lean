import Conjectures.DiscAlgebraHomeomorphisms.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Winding numbers under holomorphic maps

Near a point `w₀` a nonconstant holomorphic function is `f w₀ + (w - w₀)^k u(w)` with `u ≠ 0`.  So it
multiplies winding numbers of small curves about `w₀` by the positive number `k`.
-/

open Set Filter Topology Metric
open scoped Real

namespace DiscAlgebraHomeomorphisms

theorem exists_winding_factor {f : ℂ → ℂ} {w₀ : ℂ} (hf : AnalyticAt ℂ f w₀)
    (hne : ¬ ∀ᶠ w in 𝓝 w₀, f w = f w₀) :
    ∃ k : ℕ, 0 < k ∧ ∃ ρ > 0, ∀ (γ : ℝ → ℂ), Continuous γ → (∀ t, γ (t + 2 * π) = γ t) →
      (∀ t, ‖γ t - w₀‖ < ρ) → ∀ m : ℤ, HasWinding (fun t => γ t - w₀) m →
        HasWinding (fun t => f (γ t) - f w₀) (k * m) := by
  have hg : AnalyticAt ℂ (fun w => f w - f w₀) w₀ := hf.sub analyticAt_const
  obtain ⟨k, u, hu, hu0, he⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.2
    (fun h => hne (h.mono fun w hw => sub_eq_zero.1 hw))
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso
      have := he.self_of_nhds
      simp only [sub_self, pow_zero, one_smul] at this
      exact hu0 this.symm
    · exact h
  have hev : ∀ᶠ w in 𝓝 w₀, (f w - f w₀ = (w - w₀) ^ k • u w) ∧ ‖u w - u w₀‖ < ‖u w₀‖ ∧
      ContinuousAt u w :=
    he.and (((Metric.tendsto_nhds.1 hu.continuousAt) _ (norm_pos_iff.2 hu0)).mono
      (fun w hw => by rwa [dist_eq_norm] at hw) |>.and
        (hu.eventually_analyticAt.mono fun w hw => hw.continuousAt))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨k, hk, ρ, hρ, fun γ hγ hγp hγρ m hm => ?_⟩
  have h' := fun t => h (y := γ t) (by rw [dist_eq_norm]; exact hγρ t)
  have huw : HasWinding (fun t => u (γ t)) 0 :=
    (HasWinding.const hu0).of_norm_sub_lt continuous_const (fun _ => rfl)
      (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (h' t).2.2 hγ.continuousAt)
      (fun t => by simp only [hγp]) fun t => (h' t).2.1
  have := (hm.pow k).mul huw
  rw [add_zero] at this
  exact this.congr fun t => by rw [(h' t).1, smul_eq_mul]

end DiscAlgebraHomeomorphisms
