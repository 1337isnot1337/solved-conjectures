import Conjectures.FourierInfoIdentity

/-! Uniform reference law and the observation at time zero. -/

namespace FourierDim.Info
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

theorem uniform_pos [Nonempty X] : 0 < (Fintype.card X : ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast (Fintype.card_pos (α:=X)))

theorem uniform_law [Nonempty X] : Law (fun _ : X => (Fintype.card X : ℝ)⁻¹) := by
  refine ⟨fun _ => (uniform_pos (X:=X)).le,?_⟩
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
  exact (inv_pos.mp (uniform_pos (X:=X))).ne'

def start (x y : X) : ℝ := if x = y then 1 else 0

theorem start_law (x : X) : Law (start x) := by
  refine ⟨fun y => ?_,?_⟩
  · unfold start
    split <;> norm_num
  simp [start]

end
end FourierDim.Info
