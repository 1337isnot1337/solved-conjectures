import Conjectures.JointWordBiasedLaw

/-! Joint convergence under a bounded change of measure coming from any
event asymptotically invariant under every generator switch. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

attribute [local instance] unitSecond

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop}

theorem Roots.biased_product (h : c.Roots len) (he : Robust E)
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i) (F : I → RankTest) :
    Tendsto (productMean (more ht len E) S F) atTop (𝓝 (∏ j ∈ S, stickMean (F j))) := by
  apply joint_product_limit S (fun i hi => h.biased_marginal ht (hs i hi) he)
  intro t ht' i hi
  have : NeZero (len i) := ⟨(h.pos i).ne'⟩
  obtain ⟨b,hb⟩ := positive_steps ht i (len i)
  exact ⟨h.times b,hb,h.biased_stationary ht he t (fun j hj => hs j (ht' hj)) b⟩

def biasedFamily (len : I → ℕ) (e : J ↪ I) (E : (N : ℕ) → Inputs target N → Prop) (N : ℕ) :
    ProbabilityMeasure (J → UnitRanks) :=
  finiteLaw (fun x : Copies (E N) => signedRanks ht len e N (sampleOf (E N) x))

theorem Roots.biased_joint (h : c.Roots len) (he : Robust E) (e : J ↪ I)
    (hs : ∀ j, s.base (e j) = e j) :
    Tendsto (biasedFamily ht len e E) atTop (𝓝 (independentSticks J)) := by
  apply unit_convergence
  intro F
  let G := Function.extend e F (fun _ => (1 : RankTest))
  have hG (j : J) : G (e j) = F j := e.injective.extend_apply _ _ _
  have ht' : ∀ i ∈ univ.map e, s.base i = i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact hs j
  have hl := h.biased_product ht he _ ht' G
  unfold productMean productTest at hl
  simp only [Finset.prod_map,hG] at hl
  refine hl.congr fun N => ?_
  rw [biasedFamily,finiteLaw_mean]
  rfl

theorem Roots.biased_l1 (h : c.Roots len) (he : Robust E) (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (F : (J → UnitRanks) → ℝ) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C)
    (hc : ∀ (u : ℕ → J → UnitRanks) (x : J → UnitRanks),
      Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) →
        Tendsto (fun k => F (u k)) atTop (𝓝 (F x))) :
    Tendsto (fun N => biased (E N) fun g => F (signedRanks ht len e N g)) atTop
      (𝓝 (∫ x, F x ∂Measure.pi (fun _ : J => (stickUnitLaw : Measure UnitRanks)))) := by
  have hf : Continuous F := continuous_iff_seqContinuous.mpr fun {u x} hu =>
    hc u x (familyDistance_limit hu)
  obtain ⟨C,hC⟩ := hb
  let G := BoundedContinuousFunction.ofNormedAddCommGroup F hf C (fun x => by
    rw [Real.norm_eq_abs]; exact hC x)
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.biased_joint ht he e hs) G
  refine hu.congr fun N => ?_
  rw [biasedFamily,finiteLaw_mean]
  rfl

end Circuits

end
end FerayNonpower.Joint
