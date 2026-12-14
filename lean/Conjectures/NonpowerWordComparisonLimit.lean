import Conjectures.NonpowerWordComparisonTail

/-! Convert a pointwise one-step comparison into the missing uniqueness
hypothesis. The input measures enter only after the pointwise estimate. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {μ ν : Measure RankSpace} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem comparison_integrals (hm : ∀ᵐ x ∂μ, massPartition x)
    (hn : ∀ᵐ y ∂ν, massPartition y) (hp : nextLaw μ = μ) (hq : nextLaw ν = ν)
    (hc : SplitComparison) (F : RankTest) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ,
      a * (∫ x, F x ∂μ) - (∫ x, tailTest k x ∂μ) - a * ε ≤
        a * (∫ y, F y ∂ν) + ∫ y, tailTest k y ∂ν := by
  obtain ⟨δ,hd,hs⟩ := comparison_scale F he
  obtain ⟨c,hc',h⟩ := hc δ hd
  obtain ⟨a,ha,hs'⟩ := hs c hc'
  refine ⟨a,ha,fun k => ?_⟩
  obtain ⟨V,C,hV,hC,ht⟩ := h k
  let R := fun f g : RankTest => ∀ x y v, V x y v → f x - g y ≤ v
  have h0 : R 0 0 := by
    intro x y v hv
    change (0 : ℝ) - 0 ≤ v
    rw [sub_zero]
    exact (hV x y v hv).2.2
  have hb : ∀ f g, R f g → ∀ x y, massPartition x → massPartition y → f x - g y ≤ C := hC
  let A := a • F - tailTest k - BoundedContinuousFunction.const RankSpace (a * ε)
  let B := a • F + tailTest k
  have hstep : ∀ f g, R f g → R (lazyTest f + A) (lazyTest g + B) := by
    intro f g hfg x y v hv
    obtain ⟨hx,hy,_⟩ := hV x y v hv
    change lazyTest f x + (a * F x - tailTest k x - a * ε) -
      (lazyTest g y + (a * F y + tailTest k y)) ≤ v
    rw [tailTest_apply k hx,tailTest_apply k hy]
    linarith only [ht f g hfg x y v hv,hs' x y hx hy]
  have hi := stationary_comparison hm hn hp hq R h0 hb hstep
  change (∫ x, a * F x - tailTest k x - a * ε ∂μ) ≤
    (∫ y, a * F y + tailTest k y ∂ν) at hi
  have hf := (F.integrable μ).const_mul a
  have hg := (F.integrable ν).const_mul a
  have hf' : Integrable (fun x => a * F x - tailTest k x) μ := hf.sub ((tailTest k).integrable μ)
  rw [integral_sub hf' (integrable_const _),
    integral_sub hf ((tailTest k).integrable μ),integral_add hg ((tailTest k).integrable ν),
    integral_const (μ := μ) (a * ε),probReal_univ,one_smul,integral_const_mul,integral_const_mul] at hi
  exact hi

theorem comparison_le (hm : ∀ᵐ x ∂μ, massPartition x)
    (hn : ∀ᵐ y ∂ν, massPartition y) (hp : nextLaw μ = μ) (hq : nextLaw ν = ν)
    (hc : SplitComparison) (F : RankTest) :
    (∫ x, F x ∂μ) ≤ ∫ y, F y ∂ν := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨a,ha,h⟩ := comparison_integrals hm hn hp hq hc F he
  have hl := ((tendsto_const_nhds (x := a * ∫ x, F x ∂μ)).sub
    (tailTest_limit hm)).sub (tendsto_const_nhds (x := a * ε))
  have hr := (tendsto_const_nhds (x := a * ∫ y, F y ∂ν)).add (tailTest_limit hn)
  have ht := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall h)
  rw [sub_zero,add_zero] at ht
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add]
  exact sub_le_iff_le_add.mp ht

theorem stationary_unique_of_comparison (hc : SplitComparison) : StationaryUnique := by
  intro μ ν hm hn hp hq
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  exact le_antisymm (comparison_le hm hn hp hq hc F) (comparison_le hn hm hq hp hc F)


end
end FerayNonpower
