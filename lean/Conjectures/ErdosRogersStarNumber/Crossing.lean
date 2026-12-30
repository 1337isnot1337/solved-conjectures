import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Functions that do not change across countably many hyperplanes

A function that is constant near every point outside countably many hyperplanes, and almost
everywhere constant near almost every point of each hyperplane, is almost everywhere constant.
-/

open Set Metric Topology MeasureTheory Filter

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A linear form that is nonzero on a subspace takes a given value on a null set. -/
theorem ae_inner_ne {W : Submodule ℝ E} {n : E} (h : ∃ w ∈ W, inner ℝ n w ≠ 0) (c : ℝ) :
    ∀ᵐ w : W, inner ℝ n (w : E) ≠ c := by
  have h1 : Function.Surjective (((innerSL ℝ n).toLinearMap.comp W.subtype) : W →ₗ[ℝ] ℝ) := by
    refine LinearMap.surjective fun h0 => ?_
    obtain ⟨w, hw, hw0⟩ := h
    exact hw0 (LinearMap.congr_fun h0 ⟨w, hw⟩)
  have h2 := (ae_comp_linearMap_mem_iff (𝕜 := ℝ) _ (volume : Measure W) (volume : Measure ℝ) h1
    (measurableSet_singleton c).compl).2 (by
      rw [ae_iff]; simp)
  exact h2

/-- The function is almost everywhere constant near the point. -/
def ConstNear {V : Type*} [TopologicalSpace V] [MeasureSpace V] (F : V → ℝ) (v : V) : Prop :=
  ∃ c : ℝ, ∃ U : Set V, IsOpen U ∧ v ∈ U ∧ ∀ᵐ u : V, u ∈ U → F u = c

theorem isOpen_constNear {V : Type*} [TopologicalSpace V] [MeasureSpace V] (F : V → ℝ) :
    IsOpen {v | ConstNear F v} := by
  rw [isOpen_iff_forall_mem_open]
  rintro v ⟨c, U, hU, hv, h⟩
  exact ⟨U, fun u hu => ⟨c, U, hU, hu, h⟩, hU, hv⟩

/-- Two almost everywhere constant values agree when they are taken on overlapping open sets. -/
theorem value_unique {V : Type*} [TopologicalSpace V] [MeasureSpace V]
    [(volume : Measure V).IsOpenPosMeasure] {F : V → ℝ} {c c' : ℝ} {U U' : Set V} (hU : IsOpen U)
    (hU' : IsOpen U') (h : ∀ᵐ u : V, u ∈ U → F u = c) (h' : ∀ᵐ u : V, u ∈ U' → F u = c') {v : V}
    (hv : v ∈ U) (hv' : v ∈ U') : c = c' := by
  obtain ⟨u, hu, h1, h2⟩ := (Measure.dense_of_ae (h.and h')).inter_open_nonempty _ (hU.inter hU')
    ⟨v, hv, hv'⟩
  rw [← h1 hu.1, h2 hu.2]

theorem const_of_crossing {V : Submodule ℝ E} {F : V → ℝ} {J : Type*} [Countable J] (n : J → E)
    (hn : ∀ j, n j ∈ V ∧ n j ≠ 0) (c : J → ℝ)
    (hgood : ∀ v : V, (∀ j, inner ℝ (n j) (v : E) ≠ c j) → ∀ᶠ u in 𝓝 v, F u = F v)
    (hcross : ∀ j, ∀ z : V, ∀ᵐ w : (V ⊓ (ℝ ∙ n j)ᗮ : Submodule ℝ E),
      ConstNear F (z + Submodule.inclusion inf_le_left w)) :
    ∃ C : ℝ, ∀ᵐ v : V, F v = C := by
  have hnull : ∀ᵐ v : V, ∀ j, inner ℝ (n j) (v : E) ≠ c j := by
    rw [ae_all_iff]
    exact fun j => ae_inner_ne ⟨n j, (hn j).1, inner_self_ne_zero.2 (hn j).2⟩ _
  have hgoodN : ∀ v : V, (∀ j, inner ℝ (n j) (v : E) ≠ c j) → ConstNear F v := by
    intro v hv
    obtain ⟨U, hU, hUo, hvU⟩ := _root_.eventually_nhds_iff.1 (hgood v hv)
    exact ⟨F v, U, hUo, hvU, Eventually.of_forall fun u hu => hU u hu⟩
  obtain ⟨a, ha⟩ := hnull.exists
  -- almost every segment from `a` crosses each hyperplane at a harmless point
  have hseg : ∀ᵐ b : V, ∀ j, ∀ s : ℝ, inner ℝ (n j) ((a + s • (b - a) : V) : E) = c j →
      ConstNear F (a + s • (b - a)) := by
    rw [ae_all_iff]
    intro j
    set d := inner ℝ (n j) (a : E) with hd
    let β : V → ℝ := fun b => inner ℝ (n j) (b : E)
    have hβ : Continuous β := by fun_prop
    let h : V → V := fun b => a + ((c j - d) / (β b - d)) • (b - a)
    have hhm : Measurable h := by
      have h1 : Measurable fun b => (c j - d) / (β b - d) :=
        measurable_const.div (hβ.measurable.sub_const d)
      exact (h1.smul (measurable_id.sub_const a)).const_add a
    have h1 : MeasurableSet ({b | β b = d} ∪ h ⁻¹' {v | ConstNear F v}) :=
      (isClosed_eq hβ continuous_const).measurableSet.union
        (hhm (isOpen_constNear F).measurableSet)
    have h2 : ∀ᵐ b : V, b ∈ ({b | β b = d} ∪ h ⁻¹' {v | ConstNear F v} : Set V) := by
      refine ae_mem_of_ae_add_linearMap_mem (𝕜 := ℝ)
        (Submodule.inclusion (inf_le_left : V ⊓ (ℝ ∙ n j)ᗮ ≤ V)) volume volume h1 fun t => ?_
      have h3 : ∀ w : (V ⊓ (ℝ ∙ n j)ᗮ : Submodule ℝ E),
          β (t + Submodule.inclusion inf_le_left w) = β t := by
        intro w
        have : inner ℝ (n j) (w : E) = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2.2
        simp [β, inner_add_right, this]
      by_cases h4 : β t = d
      · exact Eventually.of_forall fun w => Or.inl ((h3 w).trans h4)
      set s := (c j - d) / (β t - d) with hs
      have hs0 : s ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm (ha j))) (sub_ne_zero.2 h4)
      have h5 := (Measure.quasiMeasurePreserving_smul (μ := (volume :
        Measure (V ⊓ (ℝ ∙ n j)ᗮ : Submodule ℝ E))) hs0).ae (hcross j (a + s • (t - a)))
      filter_upwards [h5] with w hw
      refine Or.inr ?_
      change ConstNear F (a + ((c j - d) / (β (t + _) - d)) • (t + _ - a))
      rw [h3, ← hs]
      convert hw using 1
      rw [map_smul]
      module
    filter_upwards [h2] with b hb s hsb
    have h3 : d + s * (β b - d) = c j := by
      rw [← hsb]
      simp [β, hd, inner_add_right, inner_sub_right, real_inner_smul_right]
    rcases hb with hb | hb
    · have hb : β b = d := hb
      rw [hb, sub_self, mul_zero, add_zero] at h3
      exact absurd h3 (ha j)
    · have h4 : β b - d ≠ 0 := fun h0 => ha j (by rw [h0, mul_zero, add_zero] at h3; exact h3)
      have h5 : (c j - d) / (β b - d) = s := by rw [div_eq_iff h4]; linarith
      have hb : ConstNear F (a + ((c j - d) / (β b - d)) • (b - a)) := hb
      rwa [h5] at hb
  refine ⟨F a, ?_⟩
  filter_upwards [hnull, hseg] with b hb hbs
  have h1 : ∀ s : unitInterval, ConstNear F (a + (s : ℝ) • (b - a)) := by
    intro s
    by_cases h : ∀ j, inner ℝ (n j) ((a + (s : ℝ) • (b - a) : V) : E) ≠ c j
    · exact hgoodN _ h
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact hbs j s hj
  choose C U hU hmem hC using h1
  have hcont : Continuous fun s : unitInterval => a + (s : ℝ) • (b - a) := by fun_prop
  have hloc : IsLocallyConstant C := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    filter_upwards [hcont.continuousAt.eventually ((hU s).mem_nhds (hmem s))] with s' hs'
    exact value_unique (hU s') (hU s) (hC s') (hC s) (hmem s') hs'
  have hend : ∀ (s : unitInterval) (v : V), a + (s : ℝ) • (b - a) = v →
      (∀ j, inner ℝ (n j) (v : E) ≠ c j) → C s = F v := by
    intro s v hs hv
    obtain ⟨U', hU', hUo, hvU⟩ := _root_.eventually_nhds_iff.1 (hgood v hv)
    exact value_unique (hU s) hUo (hC s) (Eventually.of_forall fun u hu => hU' u hu)
      (hs ▸ hmem s) hvU
  rw [← hend 0 a (by simp) ha, ← hend 1 b (by simp) hb]
  exact hloc.apply_eq_of_preconnectedSpace _ _

end ErdosRogersStarNumber
