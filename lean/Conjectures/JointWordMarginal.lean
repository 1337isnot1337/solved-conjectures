import Conjectures.JointWordLaws
import Conjectures.NonpowerWordNormLimit

/-! An individual signed root has the ranked uniform stick law. The
identification only uses one generator with positive multiplicity. It
uses all-period uniqueness from the positive-word argument unchanged. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a) {n : ℕ} [NeZero n]

theorem Roots.marginal_limit (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (F : RankTest) :
    Tendsto (ranks ht i n F) atTop (𝓝 (∫ x, F x ∂(stickProbability : Measure RankSpace))) := by
  obtain ⟨b,hb⟩ := positive_steps ht i n
  rw [reference_law F,Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose d hd hdist using hbad
  have hd' : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  obtain ⟨ψ,hψ,μ,hs,hl⟩ := marginal_subsequence ht i n d
  have hφ := hd'.comp hψ.tendsto_atTop
  have hμ := all_periods_unique hb μ (h.unit ht hi hn hφ hs hl) (h.invariant ht b hi hn hφ hl)
  have he := hl F F.continuous
  rw [hμ F] at he
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  exact (hdist (ψ k)).not_gt hk

def unitLaw (i : I) (n N : ℕ) : ProbabilityMeasure UnitRanks :=
  finiteLaw (fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    (⟨rankedCycles N (walk ht g i n),permutation_mass _⟩ : UnitRanks))

theorem Roots.unit_limit (h : c.Roots len) (hi : s.base i = i) (hn : len i = n) :
    Tendsto (unitLaw ht i n) atTop (𝓝 stickUnitLaw) := by
  have ha : Tendsto (fun N => (unitLaw ht i n N).map (Subtype.val : UnitRanks → RankSpace))
      atTop (𝓝 (stickUnitLaw.map (Subtype.val : UnitRanks → RankSpace))) := by
    rw [stickUnit_map,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    refine (h.marginal_limit ht hi hn F).congr fun N => ?_
    rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_subtype_coe.aemeasurable
      F.continuous.aestronglyMeasurable,unitLaw,finiteLaw_mean]
    rfl
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  obtain ⟨D,hD,rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hC
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ha hD
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe
    hD.measurableSet] at he
  exact he

theorem Roots.l1_limit (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (F : UnitRanks → ℝ) (hb : ∃ C : ℝ, ∀ x, |F x| ≤ C)
    (hc : ∀ (u : ℕ → UnitRanks) (x : UnitRanks),
      Tendsto (fun j => rankDistance (u j).val x.val) atTop (𝓝 0) →
      Tendsto (fun j => F (u j)) atTop (𝓝 (F x))) :
    Tendsto (fun N => uniformMean fun g : {a // target a = true} → Perm (Fin (N+1)) =>
        F ⟨rankedCycles N (walk ht g i n),permutation_mass _⟩)
      atTop (𝓝 (∫ x, F x ∂(stickUnitLaw : Measure UnitRanks))) := by
  have hf : Continuous F := continuous_iff_seqContinuous.mpr fun {u x} hu =>
    hc u x (rankDistance_limit hu)
  obtain ⟨C,hC⟩ := hb
  let G := BoundedContinuousFunction.ofNormedAddCommGroup F hf C (fun x => by
    rw [Real.norm_eq_abs]; exact hC x)
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.unit_limit ht hi hn) G).congr fun N => ?_
  rw [unitLaw,finiteLaw_mean]
  rfl

end Circuits

end
end FerayNonpower.Joint
