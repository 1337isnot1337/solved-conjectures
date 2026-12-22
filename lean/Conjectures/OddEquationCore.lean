import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Weighted solutions in an integer interval

The coordinate indexed by `j : Fin n` stands for the integer `j.val + 1`.
A finite Laurent polynomial records a distribution on integral linear forms.
-/
namespace OddEquation
open Finset AddMonoidAlgebra
noncomputable section

abbrev Series := AddMonoidAlgebra ℝ ℤ

def atom (u : ℤ) : Series := single u 1

@[simp] theorem atom_mul (u v : ℤ) : atom u * atom v = atom (u+v) := by
  simp [atom,single_mul_single]
@[simp] theorem atom_zero : atom 0 = 1 := one_def.symm

def readAt (G : ℤ → ℝ) : Series →ₗ[ℝ] ℝ :=
  (Finsupp.lift ℝ ℝ ℤ G).comp (coeffLinearEquiv ℝ).toLinearMap

@[simp] theorem read_atom (G : ℤ → ℝ) (u : ℤ) : readAt G (atom u) = G u := by
  change Finsupp.lift ℝ ℝ ℤ G (Finsupp.single u 1) = _
  simp [Finsupp.lift_apply]

variable {I : Type} {n : ℕ}

theorem prod_atoms (s : Finset I) (u : I → ℤ) : ∏ i ∈ s, atom (u i) = atom (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [prod_insert h, sum_insert h, ih, atom_mul]

def series (a : ℤ) (f : Fin n → ℝ) : Series :=
  ∑ j, f j • atom (a * ((j.val:ℤ)+1))

variable [Fintype I]

def value (a : I → ℤ) (x : I → Fin n) : ℤ := ∑ i, a i * ((x i).val+1:ℤ)

/-- All ordered tuples, including those with coincident coordinates. -/
def count [DecidableEq I] (a : I → ℤ) (f : Fin n → ℝ) : ℝ :=
  ∑ x : I → Fin n, if value a x = 0 then ∏ i, f (x i) else 0

def delta (s : ℤ) : ℝ := if s = 0 then 1 else 0

theorem read_count [DecidableEq I] (a : I → ℤ) (f : Fin n → ℝ) :
    readAt delta (∏ i, series (a i) f) = count a f := by
  classical
  unfold series count
  rw [Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_smul,prod_atoms,map_smul,read_atom]
  simp only [value,delta,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rfl

end
end OddEquation
