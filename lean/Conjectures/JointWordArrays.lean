import Conjectures.JointWordSampleExpectation

/-! A compact joint state for ranked subpartitions and their residues.
Use the discrete topology on each finite ring of marks. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m] {J : Type} [Fintype J]

scoped instance residueSpace (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
scoped instance residueDiscrete (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩

abbrev Arrays (J : Type) (m : ℕ) := (J → CompactRanks) × (J → ℕ → ZMod m)
attribute [local instance] Circuits.compactRanks_space

local instance arrayBorel : BorelSpace (Arrays J m) := by
  have : BorelSpace (J → CompactRanks) := inferInstance
  have : BorelSpace (J → ℕ → ZMod m) := inferInstance
  have : SecondCountableTopology (J → CompactRanks) := inferInstance
  exact Prod.borelSpace

def arrayAt (j : J) (z : Arrays J m) : SlotState ℕ (ZMod m) := ((z.1 j).val,z.2 j)

omit [NeZero m] [Fintype J] in
theorem array_measurable (j : J) : Measurable (arrayAt (m := m) j) :=
  (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
    ((measurable_pi_apply j).comp measurable_snd)

def CompleteArray (z : Arrays J m) := ∀ j, GoodMass (arrayAt j z).1

theorem arrays_subseq (P : ℕ → ProbabilityMeasure (Arrays J m)) :
    ∃ μ : ProbabilityMeasure (Arrays J m), ∃ d : ℕ → ℕ, StrictMono d ∧
      Tendsto (P ∘ d) atTop (𝓝 μ) :=
  CompactSpace.tendsto_subseq P

omit [Fintype J] [NeZero m] in
theorem array_match {Z : ℕ → Arrays J m} {z : Arrays J m}
    (h : Tendsto Z atTop (𝓝 z)) (hz : CompleteArray z)
    (hg : ∀ n, CompleteArray (Z n)) (j : J) :
    Matches (fun n => arrayAt j (Z n)) (arrayAt j z) := by
  refine ⟨fun n => hg n j,hz j,fun i => ?_,fun i _ => ?_⟩
  · have hh : Tendsto (fun n => coord j (Z n).1) atTop (𝓝 (coord j z.1)) :=
      (((continuous_coord j).comp continuous_fst).tendsto z).comp h
    exact tendsto_pi_nhds.mp hh i
  · have H : Tendsto (fun n => (Z n).2) atTop (𝓝 z.2) :=
      (continuous_snd.tendsto z).comp h
    have H' : Tendsto (fun n => (Z n).2 j) atTop (𝓝 (z.2 j)) := tendsto_pi_nhds.mp H j
    have hh : Tendsto (fun n => (Z n).2 j i) atTop (𝓝 (z.2 j i)) :=
      tendsto_pi_nhds.mp H' i
    exact hh.eventually ((isOpen_discrete {z.2 j i}).mem_nhds (Set.mem_singleton _))


end
end FerayNonpower.Joint
