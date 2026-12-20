import Conjectures.FourierListFill

namespace FourierDim
open Finset
noncomputable section

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem K_sum {q : ℕ} (hq : 0 < q) (y : Y) : ∑ w, K q y w = 1 := by
  let : Nonempty Y := ⟨y⟩
  have hn : 0 < (Fintype.card (Fin q → Y) : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=Fin q → Y))
  have eq := K_apply q y (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at eq
  rw [eq,mul_comm (q : ℝ),inv_mul_cancel₀ (by positivity)]

theorem K_transfer (q : ℕ) {G : Type} [AddCommGroup G] (e : Y → G) (x y : Y) (f : G → ℝ) :
    ∑ w, K q y w * f (e x + ∑ i, e (w i)) =
    ∑ w, K q x w * f (e y + ∑ i, e (w i)) := by
  rw [K_apply q y (fun w => f (e x + ∑ i, e (w i))),
      K_apply q x (fun w => f (e y + ∑ i, e (w i)))]
  refine congrArg (_ * ·) (sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_)
  have rest (z : Y) : ∑ j, e (Function.update w i z j) =
      e z + ∑ j ∈ univ.erase i, e (w j) := by
    rw [← add_sum_erase _ _ (mem_univ i),Function.update_self]
    exact congrArg (e z + ·) (sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [rest,rest,add_left_comm]

end
end FourierDim
