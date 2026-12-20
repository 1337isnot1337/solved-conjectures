import Conjectures.FourierVariationBasic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A coset formulation of the entropy argument in Section 7.
The potential is the negative entropy of the coset of a random point. -/

namespace FourierDim.Info.Shift
open Finset Real
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

def mass (p : G → ℝ) (D : Submodule (ZMod 2) G) (x : G) :=
  ∑ y, if y-x ∈ D then p y else 0

def potential (p : G → ℝ) (D : Submodule (ZMod 2) G) :=
  ∑ x, p x * log (mass p D x)

variable {p : G → ℝ} (hp : Law p) (D : Submodule (ZMod 2) G) (x : G)

theorem mass_bot (p : G → ℝ) : mass p ⊥ x = p x := by
  simp [mass,sub_eq_zero]

include hp

theorem point_le : p x ≤ mass p D x := by
  have h (y : G) : 0 ≤ if y-x ∈ D then p y else 0 := by
    split
    · exact hp.nn y
    · exact le_rfl
  have b := single_le_sum (s:=univ) (fun y _ => h y) (mem_univ x)
  rw [sub_self,ite_eq_left D.zero_mem] at b
  exact b

theorem mass_le : mass p D x ≤ 1 := by
  apply le_trans _ hp.mass.le
  refine sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  · exact hp.nn y

theorem potential_le : potential p D ≤ 0 := by
  apply sum_nonpos
  intro y _
  exact mul_nonpos_of_nonneg_of_nonpos (hp.nn y)
    (log_nonpos ((hp.nn y).trans (point_le hp D y)) (mass_le hp D y))

end
end FourierDim.Info.Shift
