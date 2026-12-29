import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The theorem of Lavrentieff

A homeomorphism between subsets of two completely metrizable spaces extends to a homeomorphism
between `G_δ` sets [Engelking, General Topology, Theorem 4.3.21].
-/

open Set Topology Filter

namespace MetricCompletionsInd

universe u v

/-- Kuratowski's extension theorem: a continuous map from a subset `A` of a metrizable space to a
completely metrizable space extends to a `G_δ` set between `A` and its closure. -/
theorem exists_extension {E : Type u} {Z : Type v} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] {A : Set E} {f : A → Z} (hf : Continuous f) :
    ∃ (G : Set E) (hAG : A ⊆ G) (F : G → Z), IsGδ G ∧ G ⊆ closure A ∧ Continuous F ∧
      ∀ a : A, F ⟨a, hAG a.2⟩ = f a := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Z
  let W : ℕ → Set E := fun k =>
    ⋃₀ {U | IsOpen U ∧ ∀ y y' : A, y.1 ∈ U → y'.1 ∈ U → dist (f y) (f y') < 1 / ((k : ℝ) + 1)}
  have hAG : A ⊆ closure A ∩ ⋂ k, W k := by
    refine fun a ha => ⟨subset_closure ha, mem_iInter.2 fun k => ?_⟩
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1
      ((Metric.isOpen_ball (x := f ⟨a, ha⟩) (ε := 1 / ((k : ℝ) + 1) / 2)).preimage hf)
    refine mem_sUnion.2 ⟨U, ⟨hU, fun y y' hy hy' => ?_⟩, ?_⟩
    · have h1 : y ∈ f ⁻¹' Metric.ball (f ⟨a, ha⟩) (1 / ((k : ℝ) + 1) / 2) := hU' ▸ hy
      have h2 : y' ∈ f ⁻¹' Metric.ball (f ⟨a, ha⟩) (1 / ((k : ℝ) + 1) / 2) := hU' ▸ hy'
      have := dist_triangle_right (f y) (f y') (f ⟨a, ha⟩)
      have h1' := Metric.mem_ball.1 h1
      have h2' := Metric.mem_ball.1 h2
      linarith
    · have : (⟨a, ha⟩ : A) ∈ f ⁻¹' Metric.ball (f ⟨a, ha⟩) (1 / ((k : ℝ) + 1) / 2) :=
        Metric.mem_ball_self (by positivity)
      rw [← hU'] at this
      exact this
  let i : A → ↥(closure A ∩ ⋂ k, W k) := inclusion hAG
  have hi : IsDenseInducing i := by
    refine ⟨(IsEmbedding.inclusion hAG).isInducing, fun x => ?_⟩
    rw [closure_subtype]
    have : Subtype.val '' range i = A := by
      ext z
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact a.2
      · exact fun hz => ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    rw [this]
    exact x.2.1
  have hlim : ∀ x, ∃ c, Tendsto f (comap i (𝓝 x)) (𝓝 c) := by
    intro x
    have := hi.comap_nhds_neBot x
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨U, ⟨hU, hU'⟩, hx⟩ := mem_sUnion.1 (mem_iInter.1 x.2.2 k)
    refine ⟨f '' {a | a.1 ∈ U}, image_mem_map ⟨Subtype.val ⁻¹' U,
      (hU.preimage continuous_subtype_val).mem_nhds hx, fun a ha => ha⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    exact (hU' y y' hy hy').trans hk
  refine ⟨_, hAG, hi.extend f, ?_, inter_subset_left, hi.continuous_extend hlim,
    fun a => hi.extend_eq hf a⟩
  let := TopologicalSpace.metrizableSpaceMetric E
  exact isClosed_closure.isGδ.inter (.iInter_of_isOpen fun k => isOpen_sUnion fun U hU => hU.1)

/-- The preimage of a `G_δ` set under a continuous map on a `G_δ` set is a `G_δ` set. -/
theorem isGδ_image_preimage {E : Type u} {Z : Type v} [TopologicalSpace E] [TopologicalSpace Z]
    {G : Set E} (hG : IsGδ G) {F : G → Z} (hF : Continuous F) {H : Set Z} (hH : IsGδ H) :
    IsGδ (Subtype.val '' (F ⁻¹' H)) := by
  obtain ⟨O, hO, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hH
  have : ∀ n, ∃ O' : Set E, IsOpen O' ∧ Subtype.val ⁻¹' O' = F ⁻¹' O n := fun n =>
    isOpen_induced_iff.1 ((hO n).preimage hF)
  choose O' h1 h2 using this
  have : Subtype.val '' (F ⁻¹' ⋂ n, O n) = G ∩ ⋂ n, O' n := by
    rw [preimage_iInter, ← iInter_congr h2, ← preimage_iInter, Subtype.image_preimage_coe]
  rw [this]
  exact hG.inter (.iInter_of_isOpen h1)

/-- **The theorem of Lavrentieff.** An embedding `f` of a subset `A` of a completely metrizable
space `E` into a completely metrizable space `Z` extends to an embedding of a `G_δ` set `G ⊇ A`
onto a `G_δ` subset of `Z`. -/
theorem lavrentieff {E : Type u} {Z : Type v} [TopologicalSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] {A : Set E} {f : A → Z} (hf : IsEmbedding f) :
    ∃ (G : Set E) (hAG : A ⊆ G) (F : G → Z), IsGδ G ∧ IsEmbedding F ∧ IsGδ (range F) ∧
      ∀ a : A, F ⟨a, hAG a.2⟩ = f a := by
  obtain ⟨G₁, h₁, F₁, g₁, c₁, hF₁, e₁⟩ := exists_extension hf.continuous
  let g : range f → E := fun z => hf.toHomeomorph.symm z
  have hg : Continuous g := continuous_subtype_val.comp hf.toHomeomorph.symm.continuous
  have hgf : ∀ a : A, g ⟨f a, a, rfl⟩ = a := fun a =>
    congrArg Subtype.val (hf.toHomeomorph.symm_apply_apply a)
  obtain ⟨G₂, h₂, F₂, g₂, c₂, hF₂, e₂⟩ := exists_extension hg
  have e₂' : ∀ a : A, F₂ ⟨f a, h₂ ⟨a, rfl⟩⟩ = a := fun a => (e₂ ⟨f a, a, rfl⟩).trans (hgf a)
  -- the two extensions are inverse to each other
  have k₁ : ∀ (x : G₁) (hx : F₁ x ∈ G₂), F₂ ⟨F₁ x, hx⟩ = x := by
    intro x hx
    let P := {x : G₁ // F₁ x ∈ G₂}
    have hcl : IsClosed {x : P | F₂ ⟨F₁ x.1, x.2⟩ = x.1.1} :=
      isClosed_eq (hF₂.comp ((hF₁.comp continuous_subtype_val).subtype_mk _))
        (continuous_subtype_val.comp continuous_subtype_val)
    have hx' : (⟨x, hx⟩ : P) ∈ closure {x : P | x.1.1 ∈ A} := by
      have hi : IsInducing fun x : P => x.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
      rw [hi.closure_eq_preimage_closure_image]
      refine closure_mono ?_ (c₁ x.2)
      exact fun a ha => ⟨⟨⟨a, h₁ ha⟩, by rw [e₁ ⟨a, ha⟩]; exact h₂ ⟨_, rfl⟩⟩, ha, rfl⟩
    refine (closure_minimal ?_ hcl) hx'
    rintro ⟨⟨a, ha₁⟩, ha₂⟩ ha
    have : (⟨F₁ ⟨a, ha₁⟩, ha₂⟩ : G₂) = ⟨f ⟨a, ha⟩, h₂ ⟨_, rfl⟩⟩ := Subtype.ext (e₁ ⟨a, ha⟩)
    exact (congrArg F₂ this).trans (e₂' ⟨a, ha⟩)
  have k₂ : ∀ (z : G₂) (hz : F₂ z ∈ G₁), F₁ ⟨F₂ z, hz⟩ = z := by
    intro z hz
    let P := {z : G₂ // F₂ z ∈ G₁}
    have hcl : IsClosed {z : P | F₁ ⟨F₂ z.1, z.2⟩ = z.1.1} :=
      isClosed_eq (hF₁.comp ((hF₂.comp continuous_subtype_val).subtype_mk _))
        (continuous_subtype_val.comp continuous_subtype_val)
    have hz' : (⟨z, hz⟩ : P) ∈ closure {z : P | z.1.1 ∈ range f} := by
      have hi : IsInducing fun x : P => x.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
      rw [hi.closure_eq_preimage_closure_image]
      refine closure_mono ?_ (c₂ z.2)
      rintro _ ⟨a, rfl⟩
      exact ⟨⟨⟨f a, h₂ ⟨a, rfl⟩⟩, by rw [e₂' a]; exact h₁ a.2⟩, ⟨a, rfl⟩, rfl⟩
    refine (closure_minimal ?_ hcl) hz'
    rintro ⟨⟨_, ha₁⟩, ha₂⟩ ⟨a, rfl⟩
    have : (⟨F₂ ⟨f a, ha₁⟩, ha₂⟩ : G₁) = ⟨a, h₁ a.2⟩ := Subtype.ext (e₂' a)
    exact (congrArg F₁ this).trans (e₁ a)
  let G : Set E := Subtype.val '' (F₁ ⁻¹' G₂)
  have hG₁ : ∀ x : G, x.1 ∈ G₁ := by rintro ⟨_, y, -, rfl⟩; exact y.2
  have hG₂ : ∀ x : G, F₁ ⟨x, hG₁ x⟩ ∈ G₂ := by rintro ⟨_, y, hy, rfl⟩; exact hy
  let F : G → Z := fun x => F₁ ⟨x, hG₁ x⟩
  have hF : Continuous F := hF₁.comp (continuous_subtype_val.subtype_mk _)
  have hr : range F = Subtype.val '' (F₂ ⁻¹' G₁) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨F x, hG₂ x⟩, ?_, rfl⟩
      rw [mem_preimage, k₁ ⟨x, hG₁ x⟩ (hG₂ x)]
      exact hG₁ x
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨F₂ z, ⟨F₂ z, hz⟩, by rw [mem_preimage, k₂ z hz]; exact z.2, rfl⟩, k₂ z hz⟩
  refine ⟨G, fun a ha => ⟨⟨a, h₁ ha⟩, by rw [mem_preimage, e₁ ⟨a, ha⟩]; exact h₂ ⟨_, rfl⟩, rfl⟩, F,
    isGδ_image_preimage g₁ hF₁ g₂, ?_, hr ▸ isGδ_image_preimage g₂ hF₂ g₁, fun a => e₁ a⟩
  have hc : Continuous fun x : G => (⟨F x, hG₂ x⟩ : G₂) := hF.subtype_mk _
  have h1 : IsEmbedding fun x : G => F₂ ⟨F x, hG₂ x⟩ := by
    have : (fun x : G => F₂ ⟨F x, hG₂ x⟩) = Subtype.val := funext fun x => k₁ ⟨x, hG₁ x⟩ (hG₂ x)
    rw [this]; exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hc hF₂ h1)

end MetricCompletionsInd
