import Conjectures.NonpowerWordUnitMass
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Construct the law on the compact product cube before extraction. Push
a convergent subsequence back to unrestricted real sequences, so the tests
agree with the original ranked-cycle statement. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {I X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace X]

def finiteLaw (p : I → X) : ProbabilityMeasure X :=
  ⟨(Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (p i), by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

theorem finiteLaw_mean [MeasurableSingletonClass X] (p : I → X) (f : X → ℝ) :
    (∫ x, f x ∂(finiteLaw p : Measure X)) = uniformMean (fun i => f (p i)) := by
  change (∫ x, f x ∂((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (p i))) = _
  have hi (i : I) (_ : i ∈ univ) : Integrable f (Measure.dirac (p i)) :=
    integrable_dirac (by finiteness)
  rw [integral_smul_measure,integral_finsetSum_measure hi]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, uniformMean, div_eq_mul_inv,mul_comm]

variable {n : ℕ} [NeZero n]

def rankPoint (w : Fin n → Bool) (N : ℕ) (g : Bool → Perm (Fin (N+1))) : ↥rankCube :=
  ⟨rankedCycles N (prefixPerm w g n),subPartition_cube (ranked_subPartition _)⟩

def rankMeasure (w : Fin n → Bool) (N : ℕ) : ProbabilityMeasure (↥rankCube) :=
  finiteLaw (rankPoint w N)

theorem rankMeasure_eval (w : Fin n → Bool) (N : ℕ)
    (F : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    (∫ x, F x ∂((rankMeasure w N).map Subtype.val : Measure (ℕ → ℝ))) = wordRanks w F N := by
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_subtype_coe.aemeasurable
    F.continuous.aestronglyMeasurable, rankMeasure, finiteLaw_mean]
  rfl

/-- Every sequence of degrees has a subsequence whose full ranked law
converges. The compactness step requires no hypothesis on the word. -/
theorem rankLaw_subsequence (w : Fin n → Bool) (d : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure (ℕ → ℝ), RankLaw w (d ∘ φ) μ := by
  let _ : CompactSpace (↥rankCube) := isCompact_iff_compactSpace.mp compact_rankCube
  obtain ⟨ν,φ,hφ,hν⟩ := CompactSpace.tendsto_subseq (rankMeasure w ∘ d)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
    (continuous_subtype_val (p := fun x => x ∈ rankCube))
  refine ⟨φ,hφ,ν.map Subtype.val,?_⟩
  intro F
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht F).congr ?_
  intro j
  exact rankMeasure_eval w (d (φ j)) F

end
end FerayNonpower
