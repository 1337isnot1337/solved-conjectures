import Conjectures.JointWordObservationSpan

/-! Test an entire list of output partitions. It is enough to
represent a separating collection of functions by finite readings
of the roots. The exponents may use overlapping subsets of roots. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop} {e : J ↪ I} {Y : Outputs J K m}

def onWords (Y : Outputs J K m) (len : I → ℕ) (e : J ↪ I) (N : ℕ) (g : Inputs target N) :=
  Y.actual N (fun j => walk ht g (e j) (len (e j)))

def outputLaw (Y : Outputs J K m) (len : I → ℕ) (e : J ↪ I)
    (E : (N : ℕ) → Inputs target N → Prop) (N : ℕ) : ProbabilityMeasure (K → UnitRanks) :=
  finiteLaw (fun x : Copies (E N) => onWords ht Y len e N (sampleOf (E N) x))

def referenceInputs (J : Type) [Fintype J] (m : ℕ) [NeZero m] :
    ProbabilityMeasure (J → MarkedRoot m) := ⟨independentRoots J m,inferInstance⟩

def idealLaw (Y : Outputs J K m) : ProbabilityMeasure (K → UnitRanks) :=
  (referenceInputs J m).map Y.ideal

theorem Roots.output_limit (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hy : Determines Y) :
    Tendsto (outputLaw ht Y len e E) atTop (𝓝 (idealLaw Y)) := by
  apply lift_unit_convergence
  refine observed_convergence _ _ (observations Y) hy ?_
  intro f hf
  obtain ⟨k,M,H,hM,hH,ha,hb⟩ := (show Observable Y f from hf)
  have hv := (f.continuous.comp inducing_unitFamily.continuous).aestronglyMeasurable
    (μ := (idealLaw Y : Measure (K → UnitRanks)))
  have hq : (∫ z, f z ∂((idealLaw Y).map unitFamily : Measure (K → CompactRanks))) =
      ∏ j, freshMean (H j) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map
      inducing_unitFamily.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    unfold idealLaw at hv ⊢
    rw [ProbabilityMeasure.toMeasure_map] at hv ⊢
    refine (integral_map Y.measurable.aemeasurable hv).trans ?_
    refine Eq.trans ?_ (fresh_integrals (zero_le_one.trans hM) hH)
    exact integral_congr_ae (Eventually.of_forall hb)
  unfold tracks
  rw [hq]
  refine (h.biased_samples ht he e hs hM hH).congr fun N => ?_
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    inducing_unitFamily.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    outputLaw,finiteLaw_mean]
  apply congrArg uniformMean
  funext x
  simp only [onWords,ha,wordDraw,Function.iterate_zero_apply,sample_slots,onTagged]

end Circuits

end
end FerayNonpower.Joint
