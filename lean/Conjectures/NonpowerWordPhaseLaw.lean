import Conjectures.NonpowerWordLawAction

/-! Use genuine probability measures for the phases of a periodic law.
Their mean is a stationary unit-mass law for one step, including when
the letter multiplicities have a common divisor. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {μ : Measure RankSpace} {r : ℕ}

theorem iterLaw_unit (hm : ∀ᵐ x ∂μ, massPartition x) (k : ℕ) :
    ∀ᵐ x ∂(nextLaw^[k] μ), massPartition x := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact nextLaw_unit ih

def phaseLaw (r : ℕ) (μ : Measure RankSpace) :=
  (r : ℝ≥0∞)⁻¹ • Measure.sum (fun k : Fin r => nextLaw^[k.val] μ)

theorem phaseLaw_unit (hm : ∀ᵐ x ∂μ, massPartition x) (r : ℕ) :
    ∀ᵐ x ∂phaseLaw r μ, massPartition x :=
  Measure.ae_smul_measure (Measure.ae_sum_iff.mpr fun _ => iterLaw_unit hm _) _

variable [IsProbabilityMeasure μ]

theorem iterLaw_probability (hm : ∀ᵐ x ∂μ, massPartition x) (k : ℕ) :
    IsProbabilityMeasure (nextLaw^[k] μ) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact nextLaw_probability (iterLaw_unit hm k)

theorem iterLaw_integral (hm : ∀ᵐ x ∂μ, massPartition x) (k : ℕ) (F : RankTest) :
    (∫ y, F y ∂(nextLaw^[k] μ)) = ∫ x, (splitMerge^[k] F) x ∂μ := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    have := iterLaw_probability hm k
    rw [Function.iterate_succ_apply',nextLaw_integral (iterLaw_unit hm k),
      ih,Function.iterate_succ_apply]

theorem InvariantPower.return_law (h : InvariantPower μ r)
    (hm : ∀ᵐ x ∂μ, massPartition x) : nextLaw^[r] μ = μ := by
  have := iterLaw_probability hm r
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun F =>
    (iterLaw_integral hm r F).trans (h F)

theorem phaseLaw_probability (hm : ∀ᵐ x ∂μ, massPartition x) (hr : 0 < r) :
    IsProbabilityMeasure (phaseLaw r μ) := by
  constructor
  have he (k : ℕ) : (nextLaw^[k] μ) Set.univ = 1 := (iterLaw_probability hm k).measure_univ
  rw [phaseLaw,Measure.smul_apply,smul_eq_mul,Measure.sum_fintype,Measure.finsetSum_apply]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

theorem phaseLaw_integral (hm : ∀ᵐ x ∂μ, massPartition x) (r : ℕ) (F : RankTest) :
    (∫ x, F x ∂phaseLaw r μ) =
      (∑ k ∈ range r, ∫ x, (splitMerge^[k] F) x ∂μ) / r := by
  have hi (k : Fin r) (_ : k ∈ univ) : Integrable F (nextLaw^[k.val] μ) := by
    have := iterLaw_probability hm k.val
    exact F.integrable _
  rw [phaseLaw,Measure.sum_fintype,integral_smul_measure,integral_finsetSum_measure hi,
    ← Fin.sum_univ_eq_sum_range,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    div_eq_mul_inv,mul_comm]
  simp only [iterLaw_integral hm]

theorem phaseLaw_invariant (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r) :
    InvariantPower (phaseLaw r μ) 1 := by
  intro F
  rw [Function.iterate_one,phaseLaw_integral hm,phaseLaw_integral hm]
  let f (k : ℕ) := ∫ x, (splitMerge^[k] F) x ∂μ
  have h : f r = f 0 := hp F
  have he := (sum_range_succ' f r).symm.trans (sum_range_succ f r)
  rw [h,add_left_inj] at he
  exact congrArg (· / (r : ℝ)) he

end
end FerayNonpower
