import Conjectures.ConstantinescuSewing.Surface
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The type of the end is well defined

For one conformal structure the end `∞` cannot be both hyperbolic and parabolic. This follows from
Riemann's theorem on removable singularities and the maximum principle.
-/

open Set Filter Topology Complex
open scoped ENNReal Manifold

namespace ConstantinescuSewing

/-- There is no holomorphic function near `∞` whose absolute value is less than a positive constant
and tends to this constant. -/
lemma no_bounded_end {f : ℂ → ℂ} {r : ℝ}
    (hd : ∀ᶠ z in cocompact ℂ, DifferentiableAt ℂ f z) (hlt : ∀ᶠ z in cocompact ℂ, ‖f z‖ < r)
    (hl : Tendsto (fun z => ‖f z‖) (cocompact ℂ) (𝓝 r)) : False := by
  have ht : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w => f w⁻¹) w := by
    filter_upwards [ht.eventually hd, self_mem_nhdsWithin] with w hw h0
    exact DifferentiableAt.comp (g := f) (f := fun w : ℂ => w⁻¹) w hw (differentiableAt_inv h0)
  have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖f w⁻¹‖ < r := ht.eventually hlt
  obtain ⟨s, hs, hs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1.and h2)
  have hu := differentiableOn_update_limUnder_of_bddAbove (f := fun w => f w⁻¹) hs
    (fun w hw => (hs' hw).1.differentiableWithinAt)
    ⟨r, by rintro _ ⟨w, hw, rfl⟩; exact (hs' hw).2.le⟩
  set F : ℂ → ℂ := Function.update (fun w => f w⁻¹) 0 (limUnder (𝓝[≠] 0) fun w => f w⁻¹)
  have hF : ∀ w, w ≠ 0 → F w = f w⁻¹ := fun w hw => Function.update_of_ne hw _ _
  have h0 : ‖F 0‖ = r := by
    have t1 : Tendsto (fun w => ‖F w‖) (𝓝[≠] 0) (𝓝 ‖F 0‖) :=
      ((hu.differentiableAt hs).continuousAt.norm).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 ((hl.comp ht).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hF w hw]; rfl
  have hmax : IsLocalMax (norm ∘ F) 0 := by
    filter_upwards [hs] with w hw
    by_cases hw0 : w = 0
    · rw [hw0]
    · simp only [Function.comp]; rw [hF w hw0, h0]; exact (hs' ⟨hw, hw0⟩).2.le
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ F z := by
    filter_upwards [eventually_mem_nhds_iff.2 hs] with z hz using hu.differentiableAt hz
  have h4 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w = F 0 :=
    nhdsWithin_le_nhds (eventually_eq_of_isLocalMax_norm h3 hmax)
  obtain ⟨w, hw1, hw2, hw3⟩ := (h4.and (h2.and self_mem_nhdsWithin)).exists
  rw [← hF w hw3, hw1, h0] at hw2
  exact lt_irrefl _ hw2

variable {β : SewingFunction}

/-- The end of a conformal structure is not both hyperbolic and parabolic. -/
theorem ConformalStructure.not_both (s : ConformalStructure β) {ρ : ℝ≥0∞} (hρ : ρ ≠ ⊤)
    (h1 : s.EndModel ρ) (h2 : s.EndModel ⊤) : False := by
  obtain ⟨U₁, r₁, Ψ₁, J₁, hr₁, m₁, e₁⟩ := h1
  obtain ⟨U₂, r₂, Ψ₂, J₂, hr₂, m₂, e₂⟩ := h2
  let _ := s.charts
  have hU₁ : U₁ ∈ endFilter β := by rw [e₁]; exact mem_inf_of_right (mem_principal_self _)
  have tn : Tendsto (fun z : ℂ => ‖z‖ₑ) (cocompact ℂ) (𝓝 ⊤) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact (ENNReal.tendsto_ofReal_atTop.comp tendsto_norm_cobounded_atTop).congr fun z =>
      ofReal_norm z
  have hA : ∀ᶠ z in cocompact ℂ, z ∈ annulus r₂ ⊤ := by
    filter_upwards [tn.eventually (lt_mem_nhds hr₂)] with z hz using ⟨hz, enorm_lt_top⟩
  have tJ : Tendsto J₂ (cocompact ℂ) (endFilter β) := by
    rw [e₂]
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (tn.congr' ?_), tendsto_principal.2 ?_⟩
    · filter_upwards [hA] with z hz
      simp only [Function.comp]; rw [m₂.right_inv z hz]
    · filter_upwards [hA] with z hz using m₂.mapsTo' hz
  have tΨ : Tendsto (fun z => ‖Ψ₁ (J₂ z)‖ₑ) (cocompact ℂ) (𝓝 ρ) := by
    have h3 : Tendsto (fun x => ‖Ψ₁ x‖ₑ) (endFilter β) (𝓝 ρ) := by
      rw [e₁]; exact tendsto_comap.mono_left inf_le_left
    exact h3.comp tJ
  have hm : ∀ᶠ z in cocompact ℂ, J₂ z ∈ U₁ := tJ.eventually hU₁
  refine no_bounded_end (f := fun z => Ψ₁ (J₂ z)) (r := ρ.toReal) ?_ ?_ ?_
  · have ho : IsOpen (annulus r₂ ⊤) :=
      (isOpen_lt continuous_const continuous_enorm).inter
        (isOpen_lt continuous_enorm continuous_const)
    filter_upwards [hA, hm] with z hz hz'
    have d1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ₁ (J₂ z) :=
      (m₁.holomorphic _ hz').mdifferentiableAt (m₁.isOpen.mem_nhds hz')
    have d2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J₂ z :=
      (m₂.holomorphic' _ hz).mdifferentiableAt (ho.mem_nhds hz)
    exact mdifferentiableAt_iff_differentiableAt.1 (d1.comp z d2)
  · filter_upwards [hm] with z hz
    have := (m₁.mapsTo hz).2
    rwa [← ofReal_norm, ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) hρ] at this
  · refine ((ENNReal.tendsto_toReal hρ).comp tΨ).congr fun z => ?_
    simp

/-- The type of the end does not depend on the choice between equal structures. -/
lemma ConformalStructure.Same.endModel {s s' : ConformalStructure β} (h : s.Same s') {ρ : ℝ≥0∞}
    (hs : s.EndModel ρ) : s'.EndModel ρ := by
  obtain ⟨U, r, Ψ, J, hr, m, e⟩ := hs
  refine ⟨U, r, Ψ, J, hr, ⟨m.isOpen, m.mapsTo, m.mapsTo', m.left_inv, m.right_inv, ?_, ?_⟩, e⟩
  · exact @MDifferentiableOn.comp ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts ℂ _ _ ℂ _ 𝓘(ℂ)
      (Sewn β) _ s.charts ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ id U Ψ U m.holomorphic
      (@MDifferentiable.mdifferentiableOn ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts ℂ _ _ ℂ _ 𝓘(ℂ)
        (Sewn β) _ s.charts id U h.2) (fun _ hx => hx)
  · exact @MDifferentiable.comp_mdifferentiableOn ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ ℂ _ _ ℂ _ 𝓘(ℂ)
      (Sewn β) _ s.charts ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts J _ id h.1 m.holomorphic'

end ConstantinescuSewing
