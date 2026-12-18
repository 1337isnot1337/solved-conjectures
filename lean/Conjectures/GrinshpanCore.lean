import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def Major (f : PowerSeries ℂ) (F : PowerSeries ℝ) :=
  ∀ n, ‖coeff n f‖ ≤ coeff n F

theorem Major.nn (h : Major f F) (n : ℕ) : 0 ≤ coeff n F :=
  (norm_nonneg _).trans (h n)

theorem Major.add (h : Major f F) (h' : Major g G) : Major (f+g) (F+G) := by
  intro n
  rw [map_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add (h n) (h' n))

theorem Major.mul (h : Major f F) (h' : Major g G) : Major (f*g) (F*G) := by
  intro n
  rw [coeff_mul,coeff_mul]
  refine norm_sum_le_of_le _ fun ij _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h _) (h' _) (norm_nonneg _) (h.nn _)

theorem Major.scale {c : ℂ} {r : ℝ} (h : Major f F) (hc : ‖c‖ ≤ r) :
    Major (C c * f) (C r * F) := by
  intro n
  rw [coeff_C_mul,coeff_C_mul,norm_mul]
  exact mul_le_mul hc (h _) (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem Major.pow (h : Major f F) (k : ℕ) : Major (f ^ k) (F ^ k) := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero,pow_zero,coeff_one,coeff_one]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem major_X : Major X X := by
  intro n
  rw [coeff_X,coeff_X]
  split <;> simp

theorem major_sum {ι : Type} {s : Finset ι} {f : ι → PowerSeries ℂ}
    {F : ι → PowerSeries ℝ} (h : ∀ i ∈ s, Major (f i) (F i)) :
    Major (∑ i ∈ s, f i) (∑ i ∈ s, F i) := by
  intro n
  rw [map_sum,map_sum]
  exact norm_sum_le_of_le _ fun i hi => h i hi _

end
end Grinshpan
