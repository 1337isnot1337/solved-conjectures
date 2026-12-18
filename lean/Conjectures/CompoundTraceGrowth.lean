import Conjectures.CompoundTraceMatchPower
import Conjectures.CompoundTraceEstimate
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}

open scoped Matrix.Norms.Operator Topology NNReal
open Filter

omit [DecidableEq I] in
theorem mass_nn (h : ∀ i j, 0 ≤ A i j) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _

theorem radius_mass (h : ∀ i j, 0 ≤ A i j) : radius A ≤ mass A := by
  simpa only [scaledSum,mass,inv_one,one_mul] using
    scaled_le h (d := fun _ => 1) (fun _ => zero_lt_one)

theorem mass_norm (A : Matrix I I ℝ) : mass A ≤ (Fintype.card I + 1 : ℝ) * ‖complex A‖ := by
  calc
    _ ≤ ∑ _i : I, ‖complex A‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [Matrix.linfty_opNorm_def]
      have hl := le_sup (s := univ) (f := fun k => ∑ j, ‖complex A k j‖₊) (mem_univ i)
      refine le_trans ?_ (NNReal.coe_le_coe.mpr hl)
      rw [NNReal.coe_sum]
      refine sum_le_sum fun j _ => ?_
      change A i j ≤ ‖(A i j : ℂ)‖
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem gelfand (A : Matrix I I ℝ) :
    Tendsto (fun t : ℕ => ‖complex A ^ t‖ ^ (1 / t : ℝ)) atTop (𝓝 (radius A)) := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (complex A)
  rw [root_value] at h
  have he := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (radius_nn A),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using he

end
end CompoundTrace
