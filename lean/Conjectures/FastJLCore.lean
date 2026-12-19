import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite real vectors for the fast Johnson–Lindenstrauss construction

All norms and pairings below are Euclidean. We use explicit finite sums
so that a linear circuit can use its native coordinate representation.
-/
namespace FastJL
open Finset Real
noncomputable section

abbrev V (I : Type) := I → ℝ
abbrev Lin (I J : Type) := V I →ₗ[ℝ] V J

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def ip (x y : V I) := ∑ i, x i * y i
def en (x : V I) := ∑ i, x i ^ 2
def len (x : V I) := √(en x)
def l1 (x : V I) := ∑ i, |x i|

theorem ip_comm (x y : V I) : ip x y = ip y x := by simp [ip,mul_comm]
theorem ip_add (x y z : V I) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,add_mul,sum_add_distrib]
theorem ip_add' (x y z : V I) : ip x (y+z) = ip x y + ip x z := by
  simp [ip,mul_add,sum_add_distrib]
theorem ip_sub (x y z : V I) : ip (x-y) z = ip x z - ip y z := by
  simp [ip,sub_mul,sum_sub_distrib]
theorem ip_smul (t : ℝ) (x y : V I) : ip (t • x) y = t * ip x y := by
  simp [ip,mul_assoc,mul_sum]
theorem ip_smul' (t : ℝ) (x y : V I) : ip x (t • y) = t * ip x y := by
  rw [ip_comm,ip_smul,ip_comm]
@[simp] theorem ip_self (x : V I) : ip x x = en x := by simp [ip,en,sq]
@[simp] theorem ip_zero (x : V I) : ip x 0 = 0 := by simp [ip]
@[simp] theorem zero_ip (x : V I) : ip 0 x = 0 := by simp [ip]
@[simp] theorem en_zero : en (0 : V I) = 0 := by simp [en]
theorem en_nn (x : V I) : 0 ≤ en x := sum_nonneg fun _ _ => sq_nonneg _
theorem en_eq_zero {x : V I} : en x = 0 ↔ x = 0 := by
  simp only [en,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),mem_univ,
    forall_const,sq_eq_zero_iff,funext_iff,Pi.zero_apply]

theorem en_add (x y : V I) : en (x+y) = en x + en y + 2 * ip x y := by
  rw [← ip_self,ip_add,ip_add',ip_add',ip_self,ip_self,ip_comm y x]
  ring

theorem en_smul (t : ℝ) (x : V I) : en (t • x) = t^2 * en x := by
  simp [en,mul_pow,mul_sum]

theorem len_nn (x : V I) : 0 ≤ len x := sqrt_nonneg _
@[simp] theorem len_sq (x : V I) : len x ^ 2 = en x := sq_sqrt (en_nn _)
@[simp] theorem len_zero : len (0 : V I) = 0 := by simp [len]
theorem len_eq_zero {x : V I} : len x = 0 ↔ x = 0 :=
  (Real.sqrt_eq_zero (en_nn _)).trans en_eq_zero

theorem len_smul (t : ℝ) (x : V I) : len (t • x) = |t| * len x := by
  rw [len,en_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem len_le {x : V I} {r : ℝ} (hr : 0 ≤ r) : len x ≤ r ↔ en x ≤ r^2 :=
  Real.sqrt_le_iff.trans (and_iff_right hr)

theorem len_mono {x : V I} {y : V J} (h : en x ≤ en y) : len x ≤ len y :=
  sqrt_le_sqrt h

theorem cs (x y : V I) : |ip x y| ≤ len x * len y := by
  rw [len,len,← Real.sqrt_mul (en_nn x), ← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem len_add (x y : V I) : len (x+y) ≤ len x + len y := by
  rw [len_le (add_nonneg (len_nn x) (len_nn y)),en_add]
  nlinarith [len_sq x, len_sq y,(le_abs_self _).trans (cs x y)]

theorem coord_le (x : V I) (i : I) : |x i| ≤ len x := by
  rw [len,← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (single_le_sum (f:=fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem en_prod (x : V (I × J)) : en x = ∑ i, en (fun j => x (i,j)) :=
  Fintype.sum_prod_type _

theorem l1_nn (x : V I) : 0 ≤ l1 x := sum_nonneg fun _ _ => abs_nonneg _

theorem en_l1 (x : V I) {u : ℝ} (h : ∀ i, |x i| ≤ u) : en x ≤ u * l1 x := by
  rw [l1,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem unit_form (x : V I) : ∃ y : V I, len y ≤ 1 ∧ x = len x • y ∧
    ∀ i, x i = 0 → y i = 0 := by
  by_cases h : x = 0
  · exact ⟨0,by simp,by simp [h],fun _ _ => rfl⟩
  have hp := lt_of_le_of_ne (len_nn x) (Ne.symm (mt len_eq_zero.mp h))
  refine ⟨(len x)⁻¹ • x,?_,(smul_inv_smul₀ hp.ne' x).symm,?_⟩
  · rw [len_smul,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  intro i hi
  simp [hi]

end
end FastJL
