import Conjectures.FourierProjectBasic

namespace FourierDim.Project
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

private theorem bit_add (u v : ZMod 2) :
    (if u+v = 0 then (1:ℝ) else -1) =
      (if u = 0 then (1:ℝ) else -1) * (if v = 0 then (1:ℝ) else -1) := by
  have cases' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases' u with rfl|rfl <;> rcases cases' v with rfl|rfl <;>
    simp [show (1:ZMod 2) + 1 = 0 by decide]

theorem sign_add (x : Input G) (a b : G) : sign x (a+b) = sign x a * sign x b := by
  simp only [sign,map_add]
  exact bit_add _ _

theorem add_sign (x y : Input G) (a : G) : sign (x+y) a = sign x a * sign y a := by
  exact bit_add _ _

theorem sign_mul (x : Input G) (a : G) : sign x a * sign x a = 1 := by
  unfold sign
  split <;> norm_num

theorem sign_ne (x : Input G) (a : G) : sign x a ≠ 0 := by
  unfold sign
  split <;> norm_num

theorem twist_square (f : G → ℝ) (x : Input G) (a : G) : twist f x a ^ 2 = f a ^ 2 := by
  rw [twist,mul_pow,sq (sign x a),sign_mul,mul_one]

end
end FourierDim.Project
