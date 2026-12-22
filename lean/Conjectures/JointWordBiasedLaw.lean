import Conjectures.JointWordWeightedCuts

/-! Even after adding copies, the leading ranks capture all the mass in
any limit. Stationarity for a single coordinate then gives the same
Poisson–Dirichlet marginal as in the original sample. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop}
    {φ : ℕ → ℕ} {ν : Measure (I → CompactRanks)} [IsProbabilityMeasure ν]

theorem Roots.biased_unit (h : c.Roots len) (hi : s.base i = i)
    (hφ : Tendsto φ atTop atTop) (hw : WeakProducts (more ht len E) φ ν) :
    ∀ᵐ x ∂ν.map (coord i), massPartition x := by
  let : NeZero (len i) := ⟨(h.pos _).ne'⟩
  have hm := (continuous_coord i).measurable
  have : IsProbabilityMeasure (ν.map (coord i)) := by
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply full_of_heads
  · rw [ae_map_iff hm.aemeasurable closed_subPartition.measurableSet]
    exact Eventually.of_forall fun z => (z i).property
  intro ε hε
  obtain ⟨m,hhead⟩ := h.tight ht hi (n := len i) rfl (half_pos hε)
  refine ⟨m,?_⟩
  rw [integral_map hm.aemeasurable (continuous_headSum m).aestronglyMeasurable]
  apply ge_of_tendsto (hw _ ((continuous_headSum m).comp (continuous_coord i)))
  filter_upwards [hφ.eventually hhead] with k hk
  let f := fun a : Inputs target (φ k) => headSum m (coord i (family ht len (φ k) a))
  have h0 (a) : 0 ≤ 1 - f a :=
    sub_nonneg.mpr ((family ht len (φ k) a i).property.2.2 m)
  have hh := bias_bound (E (φ k)) h0
  have he : 1 - biased (E (φ k)) f ≤ 2 * (1 - uniformMean f) := by
    simpa only [biased,mean_sub,mean_const] using hh
  have ha : 1 - ε / 2 ≤ uniformMean f := (hk m le_rfl).1
  change 1 - ε ≤ biased (E (φ k)) f
  linarith only [he,ha]

theorem Roots.biased_law (h : c.Roots len) (hi : s.base i = i)
    (he : Robust E) (hφ : Tendsto φ atTop atTop) (hw : WeakProducts (more ht len E) φ ν)
    (F : RankTest) : (∫ z, F (coord i z) ∂ν) = stickMean F := by
  let : NeZero (len i) := ⟨(h.pos _).ne'⟩
  obtain ⟨b,hb⟩ := positive_steps ht i (len i)
  have hs : ∀ j ∈ ({i} : Finset I), s.base j = j := by simpa using hi
  have hv := hw.preserves hφ (h.biased_stationary ht he {i} hs b)
  have hm := (continuous_coord i).measurable
  have : IsProbabilityMeasure (ν.map (coord i)) := by
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have hI : InvariantPower (ν.map (coord i)) (h.times b i) := by
    intro G
    have hc := hv (fun _ => G)
    simp only [productTest,prod_singleton,advance] at hc
    rw [integral_map hm.aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable,
      integral_map hm.aemeasurable G.continuous.aestronglyMeasurable]
    exact hc.symm
  have hl := all_periods_unique (show 0 < h.times b i from hb) ⟨ν.map (coord i),inferInstance⟩
    (h.biased_unit ht hi hφ hw) hI F
  change (∫ x, F x ∂ν.map (coord i)) = _ at hl
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable] at hl
  rw [stickMean,reference_law]
  exact hl

theorem Roots.biased_marginal (h : c.Roots len) (hi : s.base i = i) (he : Robust E)
    (F : RankTest) :
    Tendsto (fun N => uniformMean fun x => F (coord i (more ht len E N x))) atTop
      (𝓝 (stickMean F)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose d hd hdist using hbad
  have hd' : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  obtain ⟨ψ,hψ,ρ,hw⟩ := product_subsequence (more ht len E) d
  have hφ := hd'.comp hψ.tendsto_atTop
  have hl := hw _ (F.continuous.comp (continuous_coord i))
  have hρ := h.biased_law ht hi he hφ hw F
  rw [← hρ] at hdist
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  exact (hdist (ψ k)).not_gt hk
end Circuits

end
end FerayNonpower.Joint
