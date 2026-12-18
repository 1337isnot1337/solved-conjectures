import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

def act (W : I → J → ℤ) (x : J → ℤ) (i : I) : ℤ := ∑ j, W i j*x j

def ran (W : I → J → ℤ) (x : J → ℝ) (i : I) : ℝ := ∑ j, (W i j:ℝ)*x j

def re (x : J → ℤ) := fun j => (x j:ℝ)

omit [Fintype I] in
theorem ran_int (W : I → J → ℤ) (x : J → ℤ) :
    ran W (re x) = re (act W x) := by
  ext i
  simp [ran,act,re]

omit [Fintype I] in
theorem act_sub (W : I → J → ℤ) (x y : J → ℤ) :
    act W (x-y) = act W x - act W y := by
  ext i
  simp [act,mul_sub,sum_sub_distrib]

omit [Fintype I] in
theorem ran_add (W : I → J → ℤ) (x y : J → ℝ) :
    ran W (x+y) = ran W x + ran W y := by
  ext i
  simp [ran,mul_add,sum_add_distrib]

omit [Fintype I] in
theorem ran_sub (W : I → J → ℤ) (x y : J → ℝ) :
    ran W (x-y) = ran W x - ran W y := by
  ext i
  simp [ran,mul_sub,sum_sub_distrib]

omit [Fintype I] in
theorem ran_smul (W : I → J → ℤ) (c : ℝ) (x : J → ℝ) :
    ran W (c • x) = c • ran W x := by
  ext i
  simp only [ran,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An integer numerator for a two-sided inverse. -/
structure Inverts (W : I → J → ℤ) (U : J → I → ℤ) (d : ℕ) : Prop where
  pos : 0 < d
  left : ∀ x : J → ℝ, ran U (ran W x) = (d:ℝ) • x
  right : ∀ y : I → ℝ, ran W (ran U y) = (d:ℝ) • y

def Regular (W : I → J → ℤ) := ∃ U d, Inverts W U d

def norm (W : I → J → ℤ) := ∑ i, ∑ j, (W i j).natAbs

theorem ran_bound (W : I → J → ℤ) {x : J → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, |x j| ≤ c) (i : I) :
    |ran W x i| ≤ norm W * c := by
  calc
    _ ≤ ∑ j, |(W i j:ℝ)*x j| := abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |(W i j:ℝ)|)*c := by
      rw [sum_mul]
      exact sum_le_sum fun j _ => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hc
      have ht := single_le_sum (s:=univ) (f:=fun i => ∑ j, (W i j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      simpa [norm] using (Nat.cast_le (α:=ℝ)).mpr ht

end
end Postage
