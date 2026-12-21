import Conjectures.MooreDetBasic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MooreGap.Det
open Polynomial Finset Real
noncomputable section

variable {p : ℤ[X]} {S : Finset ℝ}

theorem logarithm (h : Factor.Record p S) (nz : ∀ x ∈ S, x ≠ 0) :
    0 ≤ ∑ x ∈ S, log |x| := by
  have e := h.splits.eval_eq_prod_roots_of_monic (h.monic.map _) 0
  rw [← coeff_zero_eq_eval_zero,coeff_map,h.roots] at e
  change (p.coeff 0:ℝ) = ∏ x ∈ S, (0 - x) at e
  have a : |(p.coeff 0:ℝ)| = ∏ x ∈ S, |x| := by
    rw [e,abs_prod]
    simp
  have pos : 0 < |(p.coeff 0:ℝ)| := by
    rw [a]
    exact prod_pos fun x hx => abs_pos.mpr (nz x hx)
  have ne : p.coeff 0 ≠ 0 := by
    intro h0
    rw [h0,Int.cast_zero,abs_zero] at pos
    exact (lt_irrefl _ pos)
  have le : 1 ≤ |(p.coeff 0:ℝ)| := by
    rw [← Int.cast_abs,← Int.cast_one,Int.cast_le]
    exact Int.one_le_abs ne
  rw [← log_prod (fun x hx => abs_ne_zero.mpr (nz x hx)),← a]
  exact log_nonneg le

def term (q : ℚ[X]) (x : ℝ) := if aeval x q ≠ 0 then log |x| else 0

theorem restricted_sum (h : Factor.Record p S) {q : ℚ[X]} (q0 : aeval (0:ℝ) q = 0) :
    0 ≤ ∑ x ∈ S, term q x := by
  rcases dichotomy h q with yes|no
  · have nz : ∀ x ∈ S, x ≠ 0 := by
      rintro x hx rfl
      exact yes _ hx q0
    exact (logarithm h nz).trans_eq (sum_congr rfl fun x hx => (ite_eq_left (yes x hx)).symm)
  · apply le_of_eq
    exact (sum_eq_zero (fun x hx => ite_eq_right (not_not.mpr (no x hx)))).symm

end
end MooreGap.Det
