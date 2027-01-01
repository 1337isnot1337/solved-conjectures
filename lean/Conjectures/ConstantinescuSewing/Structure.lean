import Conjectures.ConstantinescuSewing.Embedding
import Conjectures.ConstantinescuSewing.Uniform
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Existence and uniqueness of the conformal structure

This is Lemma 1 of the written proof. The homeomorphism onto an annulus gives a conformal
structure. For every conformal structure that extends the one of the half-strip this homeomorphism
is conformal, because the seam is analytic outside a locally finite set.
-/

open Set Filter Topology Complex
open scoped ENNReal Manifold ContDiff

namespace ConstantinescuSewing

namespace Weld

variable {β : SewingFunction} {c : ℝ} {g : ℂ → ℂ} {ρ : ℝ≥0∞} {V : Set ℝ}
  (h : Weld c β.start g β) (hρ : ∀ x : ℝ, 0 < x → (c * Real.log x < 1 ↔ ENNReal.ofReal x < ρ))

/-- The inverse of the induced map. -/
noncomputable def inv : ℂ → Sewn β := Function.invFun h.map

lemma inv_map (x : Sewn β) : h.inv (h.map x) = x := Function.leftInverse_invFun h.map_inj x

lemma inv_exp {z : ℂ} (hz : z ∈ Hb β.start) : h.inv (exp (g z)) = emb β z := by
  rw [← h.map_emb hz, h.inv_map]

include h

/-- Near a point of the seam, the points of the seam have nearby parameters. -/
lemma seam_near {x₀ : ℝ} (hx₀ : 0 < x₀) {W : Set ℝ} (hW : W ∈ 𝓝 x₀) :
    ∀ᶠ w in 𝓝 (exp (g x₀)), ∀ x : ℝ, 0 < x → exp (g x) = w → x ∈ W := by
  have h0 := h.strip _ (Hl_sub (lower_mem hx₀))
  obtain ⟨s₁, hs1, hs1'⟩ := exists_between h0.1
  obtain ⟨s₂, hs2, hs2'⟩ : ∃ s₂, (g x₀).re < s₂ ∧ c * s₂ < 1 := by
    have h1 : ∀ᶠ s in 𝓝 (g x₀).re, c * s < 1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const h0.2
    have h1' : ∀ᶠ s in 𝓝[>] (g x₀).re, c * s < 1 := nhdsWithin_le_nhds h1
    obtain ⟨s, h2, h3⟩ := (h1'.and self_mem_nhdsWithin).exists
    exact ⟨s, h3, h2⟩
  have hK := h.isCompact (s₁ := s₁) hs2'
  have hC : IsClosed {z : ℂ | z.im = 0 ∧ z.re ∈ (interior W)ᶜ} :=
    (isClosed_eq continuous_im continuous_const).inter
      (isOpen_interior.isClosed_compl.preimage continuous_re)
  have hK' := hK.inter_right hC
  have hi : IsCompact ((fun z => exp (g z)) '' ({z | z ∈ Hc ∧ (g z).re ∈ Icc s₁ s₂} ∩
      {z : ℂ | z.im = 0 ∧ z.re ∈ (interior W)ᶜ})) :=
    hK'.image_of_continuousOn
      ((continuous_exp.comp_continuousOn h.cont).mono fun z hz => hz.1.1)
  have hn : exp (g x₀) ∉ (fun z => exp (g z)) '' ({z | z ∈ Hc ∧ (g z).re ∈ Icc s₁ s₂} ∩
      {z : ℂ | z.im = 0 ∧ z.re ∈ (interior W)ᶜ}) := by
    rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, e⟩
    have h5 : z ∈ Hl := by
      rcases h.mem_Hb h1 (hs1.trans_le h2.1) with h5 | h5 | h5
      · exact absurd h3 h5.2.1.ne'
      · exact Or.inr h5
      · rw [h5.1] at h3; exact absurd h3 one_ne_zero
    have := h.inj z h5 _ (lower_mem hx₀) e
    rw [this, ofReal_re] at h4
    exact h4 (mem_interior_iff_mem_nhds.2 hW)
  have hre : ∀ᶠ w in 𝓝 (exp (g x₀)), Real.log ‖w‖ ∈ Icc s₁ s₂ := by
    have : ContinuousAt (fun w : ℂ => Real.log ‖w‖) (exp (g x₀)) :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.2 (exp_ne_zero _))
    refine this.eventually_mem (Icc_mem_nhds ?_ ?_) <;> rwa [norm_exp, Real.log_exp]
  filter_upwards [hi.isClosed.isOpen_compl.mem_nhds hn, hre] with w h1 h2 x hx e
  by_contra hxW
  refine h1 ⟨x, ⟨⟨Hb_sub h.ha (Hl_sub (lower_mem hx)), ?_⟩, by simp, ?_⟩, e⟩
  · rw [← e, norm_exp, Real.log_exp] at h2; exact h2
  · rw [ofReal_re]; exact fun h3 => hxW (interior_subset h3)

include hρ

lemma inv_continuousAt {w : ℂ} (hw : w ∈ annulus 1 ρ) : ContinuousAt h.inv w := by
  rw [← h.range_map hρ] at hw
  obtain ⟨x, rfl⟩ := hw
  rw [ContinuousAt, ← (h.isOpenEmbedding_map hρ).map_nhds_eq, tendsto_map'_iff, h.inv_map]
  exact tendsto_id.congr fun y => (h.inv_map y).symm

lemma exists_point {w : ℂ} (hw : w ∈ annulus 1 ρ) :
    (∃ z ∈ Hs, exp (g z) = w) ∨ ∃ x : ℝ, 0 < x ∧ exp (g x) = w := by
  rw [← h.range_map hρ] at hw
  obtain ⟨x, rfl⟩ := hw
  obtain ⟨z, hz, rfl⟩ := exists_rep x
  rw [h.map_emb (Hl_sub hz)]
  rcases hz with hz | hz
  · exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr ⟨z.re, hz.2, by rw [show (z.re : ℂ) = z from Complex.ext rfl (by simp [hz.1])]⟩

/-- The structure of the annulus. -/
theorem definesSewing : DefinesSewing β := by
  have he := h.isOpenEmbedding_map hρ
  let _ := he.singletonChartedSpace
  refine ⟨⟨he.singletonChartedSpace, he.isManifold_singleton, ?_⟩⟩
  have h1 := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℂ)) (n := 1) he
  have h2 : DifferentiableOn ℂ (fun z => exp (g z)) Hs := h.diff.cexp
  have h3 := (h1.mdifferentiableOn one_ne_zero).comp h2.mdifferentiableOn (fun z hz => by
    exact ⟨emb β z, h.map_emb (Or.inl hz)⟩)
  refine h3.congr fun z hz => ?_
  simp only [Function.comp]
  rw [← h.map_emb (Or.inl hz)]
  exact (he.toOpenPartialHomeomorph_left_inv _).symm

variable (s : ConformalStructure β)

/-- In the chart at a given point, `inv` is differentiable if and only if it is holomorphic. -/
lemma chart_iff {w : ℂ} (hw : w ∈ annulus 1 ρ) (y : Sewn β) (hy : letI := s.charts
    h.inv w ∈ (chartAt ℂ y).source) : letI := s.charts
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h.inv w ↔ DifferentiableAt ℂ (fun v => chartAt ℂ y (h.inv v)) w := by
  let _ := s.charts
  have := s.isManifold
  have : IsManifold 𝓘(ℂ) 1 (Sewn β) := IsManifold.of_le (n := ω) le_top
  rw [mdifferentiableAt_iff_target_of_mem_source hy, mdifferentiableAt_iff_differentiableAt]
  exact and_iff_right (h.inv_continuousAt hρ hw)

omit hρ in
lemma holo_inner {z : ℂ} (hz : z ∈ Hs) : letI := s.charts
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h.inv (exp (g z)) := by
  let _ := s.charts
  have hi : InjOn (fun z => exp (g z)) Hs := fun z hz w hw e =>
    h.inj z (Or.inl hz) w (Or.inl hw) e
  have hd : DifferentiableOn ℂ (fun z => exp (g z)) Hs := h.diff.cexp
  have hb : Bih (fun z => exp (g z)) z :=
    ⟨hd.analyticAt (isOpen_Hs.mem_nhds hz), deriv_ne_zero_of_injOn isOpen_Hs hd hi hz⟩
  obtain ⟨i, b1, i1, -, i2⟩ := hb.inv
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (emb β) (i (exp (g z))) := by
    rw [i1]; exact (s.holomorphic z hz).mdifferentiableAt (isOpen_Hs.mem_nhds hz)
  have h2 := h1.comp _ b1.1.differentiableAt.mdifferentiableAt
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ w in 𝓝 (exp (g z)), i w ∈ Hs := by
    have := b1.1.continuousAt.tendsto
    rw [i1] at this
    exact this.eventually_mem (isOpen_Hs.mem_nhds hz)
  filter_upwards [i2, h3] with w h4 h5
  rw [Function.comp, ← h.inv_exp (Or.inl h5)]
  exact congrArg h.inv h4.symm

/-- At regular points of the seam we use Morera's theorem for a line. -/
lemma holo_regular {x₀ : ℝ} (hx₀ : 0 < x₀) (hr : RegLo g x₀) : letI := s.charts
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h.inv (exp (g x₀)) := by
  let _ := s.charts
  obtain ⟨ζ, b1, e1⟩ := hr
  have hA := isOpen_annulus 1 ρ
  have hw : exp (g x₀) ∈ annulus 1 ρ := (exp_mem hρ).2 (h.strip _ (Hl_sub (lower_mem hx₀)))
  have b2 : Bih (fun z => exp (ζ z)) x₀ := ⟨b1.1.cexp, by
    rw [(b1.1.differentiableAt.hasDerivAt.cexp).deriv]
    exact mul_ne_zero (exp_ne_zero _) b1.2⟩
  obtain ⟨i, b3, i1, i2, i3⟩ := b2.inv
  have e0 : exp (ζ x₀) = exp (g x₀) := by rw [e1.self_of_nhds]
  rw [e0] at b3 i1 i3
  set φ := chartAt ℂ (h.inv (exp (g x₀)))
  have hφ : ∀ᶠ w in 𝓝 (exp (g x₀)), h.inv w ∈ φ.source :=
    (h.inv_continuousAt hρ hw).eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _))
  have hη : Tendsto (fun z => exp (ζ z)) (𝓝 (x₀ : ℂ)) (𝓝 (exp (g x₀))) := by
    have := b2.1.continuousAt.tendsto
    rwa [e0] at this
  -- the seam near the point is the image of the real line
  have hW : {x : ℝ | ζ x = g x ∧ i (exp (ζ x)) = x} ∈ 𝓝 x₀ :=
    e1.and ((continuous_ofReal.tendsto x₀).eventually i2)
  have off : ∀ᶠ z in 𝓝 (x₀ : ℂ), z.im ≠ 0 → ∀ x : ℝ, 0 < x → exp (g x) ≠ exp (ζ z) := by
    filter_upwards [hη.eventually (h.seam_near hx₀ hW), i2] with z h1 h2 h3 x hx e
    obtain ⟨h4, h5⟩ := h1 x hx e
    rw [h4, e, h2] at h5
    exact h3 (by rw [h5, ofReal_im])
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (off.and ((hη.eventually (hA.mem_nhds hw)).and
    ((hη.eventually hφ).and b2.1.eventually_analyticAt)))
  have hd : DifferentiableOn ℂ (fun z => φ (h.inv (exp (ζ z)))) U := by
    refine differentiableOn_of_off_real hUo (fun z hz => ?_) fun z hz hz0 => ?_
    · obtain ⟨-, h2, h3, h4⟩ := hU z hz
      have c1 : ContinuousAt φ (h.inv (exp (ζ z))) := φ.continuousAt h3
      have c2 : ContinuousAt (fun z => h.inv (exp (ζ z))) z :=
        ContinuousAt.comp (g := h.inv) (f := fun z => exp (ζ z)) (h.inv_continuousAt hρ h2)
          h4.continuousAt
      exact (ContinuousAt.comp (g := φ) (f := fun z => h.inv (exp (ζ z))) c1
        c2).continuousWithinAt
    · obtain ⟨h1, h2, h3, h4⟩ := hU z hz
      rcases h.exists_point hρ h2 with ⟨z', hz', e⟩ | ⟨x, hx, e⟩
      · have h5 := h.holo_inner s hz'
        rw [e, h.chart_iff hρ s h2 _ h3] at h5
        exact DifferentiableAt.comp (g := fun v => φ (h.inv v)) (f := fun z => exp (ζ z)) z h5
          h4.differentiableAt
      · exact absurd e (h1 hz0 x hx)
  rw [h.chart_iff hρ s hw (h.inv (exp (g x₀))) (mem_chart_source ℂ _)]
  have h6 : DifferentiableAt ℂ (fun z => φ (h.inv (exp (ζ z)))) (i (exp (g x₀))) := by
    rw [i1]; exact hd.differentiableAt (hUo.mem_nhds hxU)
  refine (h6.comp _ b3.1.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [i3] with w hw
  simp only [Function.comp]; rw [hw]

variable (hV : ∀ m M : ℝ, 0 < m → (V ∩ Icc m M).Finite)
  (hr : ∀ x, 0 < x → x ∉ V → RegLo g x)

include hV hr

/-- The map `inv` is holomorphic for every conformal structure that extends the one of the
half-strip. -/
theorem holo_inv {w : ℂ} (hw : w ∈ annulus 1 ρ) : letI := s.charts
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h.inv w := by
  let _ := s.charts
  rcases h.exists_point hρ hw with ⟨z, hz, rfl⟩ | ⟨x₀, hx₀, rfl⟩
  · exact h.holo_inner s hz
  -- the remaining points of the seam are isolated
  set φ := chartAt ℂ (h.inv (exp (g x₀)))
  have hφ : ∀ᶠ w in 𝓝 (exp (g x₀)), h.inv w ∈ φ.source :=
    (h.inv_continuousAt hρ hw).eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _))
  have hW : {x : ℝ | x ∈ V → x = x₀} ∈ 𝓝 x₀ := by
    have h1 : ((V ∩ Icc (x₀ / 2) (x₀ + 1)) \ {x₀})ᶜ ∈ 𝓝 x₀ :=
      ((hV _ _ (half_pos hx₀)).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl)
    filter_upwards [h1, Icc_mem_nhds (half_lt_self hx₀) (lt_add_one x₀)] with x h2 h3 h4
    by_contra h5
    exact h2 ⟨⟨h4, h3⟩, h5⟩
  rw [h.chart_iff hρ s hw (h.inv (exp (g x₀))) (mem_chart_source ℂ _)]
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (ContinuousAt.comp (g := φ) (f := h.inv) (φ.continuousAt (mem_chart_source ℂ _))
      (h.inv_continuousAt hρ hw))).differentiableAt
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hφ, (isOpen_annulus 1 ρ).mem_nhds hw, h.seam_near hx₀ hW] with w h1 h2 h3 h4
  refine (h.chart_iff hρ s h2 _ h1).1 ?_
  rcases h.exists_point hρ h2 with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩
  · exact h.holo_inner s hz
  · refine h.holo_regular hρ s hx (hr x hx fun h5 => h4 ?_)
    rw [h3 x hx rfl h5]; rfl

/-- The map onto the annulus is holomorphic for every conformal structure that extends the one of
the half-strip. -/
theorem holo_map : letI := s.charts
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.map := by
  let _ := s.charts
  have := s.isManifold
  have : IsManifold 𝓘(ℂ) 1 (Sewn β) := IsManifold.of_le (n := ω) le_top
  intro x
  have hA := isOpen_annulus 1 ρ
  have hw : h.map x ∈ annulus 1 ρ := by rw [← h.range_map hρ]; exact mem_range_self x
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have hφ : ∀ᶠ w in 𝓝 (h.map x), h.inv w ∈ φ.source :=
    (h.inv_continuousAt hρ hw).eventually_mem (by
      rw [h.inv_map]; exact φ.open_source.mem_nhds hx)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hφ.and (hA.mem_nhds hw))
  have h1 : DifferentiableOn ℂ (fun w => φ (h.inv w)) U := fun w hw' =>
    ((h.chart_iff hρ s (hU w hw').2 x (hU w hw').1).1
      (h.holo_inv hρ s hV hr (hU w hw').2)).differentiableWithinAt
  have h2 : ∀ w ∈ U, h.map (φ.symm (φ (h.inv w))) = w := fun w hw' => by
    have h3 : w ∈ annulus 1 ρ := (hU w hw').2
    rw [← h.range_map hρ] at h3
    obtain ⟨y, rfl⟩ := h3
    rw [φ.left_inv (hU _ hw').1, h.inv_map]
  have h3 := (differentiableAt_leftInv (g := fun v => h.map (φ.symm v)) hUo h1 h2 hxU).1
  rw [h.inv_map] at h3
  rw [mdifferentiableAt_iff_source_of_mem_source (x := x) hx]
  exact (mdifferentiableAt_iff_differentiableAt.2 h3).mdifferentiableWithinAt

theorem conformalMap : s.ConformalMap univ (annulus 1 ρ) h.map h.inv where
  isOpen := isOpen_univ
  mapsTo := fun x _ => by rw [← h.range_map hρ]; exact mem_range_self x
  mapsTo' := fun _ _ => mem_univ _
  left_inv := fun x _ => h.inv_map x
  right_inv := fun z hz => by
    rw [← h.range_map hρ] at hz
    obtain ⟨x, rfl⟩ := hz
    rw [h.inv_map]
  holomorphic := by
    let _ := s.charts
    exact (h.holo_map hρ s hV hr).mdifferentiableOn
  holomorphic' := by
    let _ := s.charts
    exact fun z hz => (h.holo_inv hρ s hV hr hz).mdifferentiableWithinAt

theorem same (s' : ConformalStructure β) : s.Same s' := by
  have key : ∀ s s' : ConformalStructure β, @MDifferentiable ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s.charts
      ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts id := by
    intro s s' x
    have h1 := h.holo_map hρ s hV hr x
    have hw : h.map x ∈ annulus 1 ρ := by rw [← h.range_map hρ]; exact mem_range_self x
    have h2 := h.holo_inv hρ s' hV hr hw
    let _ := s'.charts
    have h3 := @MDifferentiableAt.comp ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s.charts ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _
      ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts h.map x h.inv h2 h1
    have e : h.inv ∘ h.map = id := funext h.inv_map
    rwa [e] at h3
  exact ⟨key s s', key s' s⟩

end Weld

end ConstantinescuSewing
