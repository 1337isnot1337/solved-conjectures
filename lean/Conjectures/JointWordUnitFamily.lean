import Conjectures.JointWordStone

/-! Weak convergence on the full unit-mass subspace, for finitely many
distinct signed roots. The limiting probability is the product of the
original ranked uniform stick laws. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

variable {J : Type*} [Fintype J]

local instance unitSecond : SecondCountableTopology UnitRanks :=
  inferInstanceAs (SecondCountableTopology (↥{x : RankSpace | massPartition x}))

def unitInclusion (x : UnitRanks) : CompactRanks := ⟨x.val,x.property.sub⟩

def unitFamily (z : J → UnitRanks) (j : J) : CompactRanks := unitInclusion (z j)

omit [Fintype J] in
theorem inducing_unitFamily :
    Topology.IsInducing (unitFamily (J := J)) := by
  have hi : Topology.IsInducing unitInclusion :=
    Topology.IsInducing.of_comp (by exact continuous_subtype_val.subtype_mk _)
      (continuous_subtype_val (p := fun x => x ∈ admissible))
      Topology.IsEmbedding.subtypeVal.isInducing
  exact Topology.IsInducing.piMap (f := fun _ : J => unitInclusion) (fun _ => hi)

def independentSticks (J : Type*) [Fintype J] : ProbabilityMeasure (J → UnitRanks) :=
  ⟨Measure.pi (fun _ : J => (stickUnitLaw : Measure UnitRanks)),inferInstance⟩

theorem independent_bundle (F : J → RankTest) :
    (∫ x, bundle F x ∂((independentSticks J).map unitFamily : Measure (J → CompactRanks))) =
      ∏ j, stickMean (F j) := by
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    inducing_unitFamily.continuous.measurable.aemeasurable (bundle F).continuous.aestronglyMeasurable]
  let H (j : J) (x : UnitRanks) := F j x.val
  change (∫ z, ∏ j, H j (z j) ∂Measure.pi (fun _ : J => (stickUnitLaw : Measure UnitRanks))) = _
  rw [integral_fintype_prod_eq_prod]
  refine prod_congr rfl fun j _ => ?_
  unfold stickMean
  rw [← stickUnit_map,ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable (F j).continuous.aestronglyMeasurable]

theorem lift_unit_convergence {P : ℕ → ProbabilityMeasure (J → UnitRanks)}
    {Q : ProbabilityMeasure (J → UnitRanks)}
    (ha : Tendsto (fun N => (P N).map unitFamily) atTop (𝓝 (Q.map unitFamily))) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  obtain ⟨D,hD,rfl⟩ := inducing_unitFamily.isClosed_iff.mp hC
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ha hD
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply
    inducing_unitFamily.continuous.measurable hD.measurableSet] at he
  exact he

theorem unit_convergence {P : ℕ → ProbabilityMeasure (J → UnitRanks)}
    (h : ∀ F : J → RankTest, Tendsto
      (fun N => ∫ z, ∏ j, F j (z j).val ∂(P N : Measure (J → UnitRanks))) atTop
      (𝓝 (∏ j, stickMean (F j)))) :
    Tendsto P atTop (𝓝 (independentSticks J)) := by
  have ha : Tendsto (fun N => (P N).map unitFamily)
      atTop (𝓝 ((independentSticks J).map unitFamily)) := by
    apply product_convergence
    intro F
    unfold tracks
    rw [independent_bundle]
    refine (h F).congr fun N => ?_
    rw [ProbabilityMeasure.toMeasure_map,integral_map
      inducing_unitFamily.continuous.measurable.aemeasurable
        (bundle F).continuous.aestronglyMeasurable]
    rfl
  exact lift_unit_convergence ha

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)

def signedRanks (len : I → ℕ) (e : J ↪ I) (N : ℕ)
    (g : {z // target z = true} → Perm (Fin (N+1))) (j : J) : UnitRanks :=
  ⟨rankedCycles N (walk ht g (e j) (len (e j))),permutation_mass _⟩

def jointLaw (len : I → ℕ) (e : J ↪ I) (N : ℕ) : ProbabilityMeasure (J → UnitRanks) :=
  finiteLaw (signedRanks ht len e N)

theorem Roots.joint_unit (h : c.Roots len) (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) :
    Tendsto (jointLaw ht len e) atTop (𝓝 (independentSticks J)) := by
  apply unit_convergence
  intro F
  let G := Function.extend e F (fun _ => (1 : RankTest))
  have hG (j : J) : G (e j) = F j := e.injective.extend_apply _ _ _
  have ht' : ∀ i ∈ univ.map e, s.base i = i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact hs j
  have he := h.unmarked_limit ht _ ht' G
  simp only [Finset.prod_map,hG] at he
  refine he.congr fun N => ?_
  rw [jointLaw,finiteLaw_mean]
  rfl

/-- Total distance of all the lists in the sum norm. -/
def familyDistance (x y : J → UnitRanks) :=
  ∑ j, rankDistance (x j).val (y j).val

theorem familyDistance_limit {u : ℕ → J → UnitRanks} {x : J → UnitRanks}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum (f := fun j k => rankDistance (u k j).val (x j).val)
    (a := fun _ => (0 : ℝ)) univ
    (fun j _ => rankDistance_limit (tendsto_pi_nhds.mp hu j))
  simpa only [sum_const_zero,familyDistance] using hh

/-- The test may depend on all coordinates of all the ranked partitions
together. The conclusion uses a product probability of independent unit
partitions on the right and a common generator tuple on the left. -/
theorem Roots.joint_l1 (h : c.Roots len) (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (F : (J → UnitRanks) → ℝ) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C)
    (hc : ∀ (u : ℕ → J → UnitRanks) (x : J → UnitRanks),
      Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) →
        Tendsto (fun k => F (u k)) atTop (𝓝 (F x))) :
    Tendsto (fun N => uniformMean fun g => F (signedRanks ht len e N g)) atTop
      (𝓝 (∫ x, F x ∂Measure.pi (fun _ : J => (stickUnitLaw : Measure UnitRanks)))) := by
  have hf : Continuous F := continuous_iff_seqContinuous.mpr fun {u x} hu =>
    hc u x (familyDistance_limit hu)
  obtain ⟨C,hC⟩ := hb
  let G := BoundedContinuousFunction.ofNormedAddCommGroup F hf C (fun x => by
    rw [Real.norm_eq_abs]; exact hC x)
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.joint_unit ht e hs) G
  refine hu.congr fun N => ?_
  rw [jointLaw,finiteLaw_mean]
  rfl

end Circuits

end
end FerayNonpower.Joint
