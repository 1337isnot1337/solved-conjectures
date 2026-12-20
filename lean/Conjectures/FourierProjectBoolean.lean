import Conjectures.FourierProjectLaw

/-! The coefficient of the square at a nonzero frequency vanishes for a sign. -/

namespace FourierDim.Project
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem eval_sign_sum [Fintype (Input G)] (f : G → ℝ) (a : G) :
    ∑ x, eval f x * sign x a = (Fintype.card (Input G):ℝ) * f a := by
  classical
  simp only [eval,sum_mul,mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem a (mem_univ _)]
  · simp [sign_mul]
  · intro b _ ne
    rw [← mul_sum,orthogonal ne,mul_zero]

theorem square_sum [Fintype (Input G)] (f : G → ℝ) (t : G) :
    ∑ x, eval f x ^ 2 * sign x t =
      (Fintype.card (Input G):ℝ) * ∑ a, f a * f (a+t) := by
  have at_input (x : Input G) :
      eval f x ^ 2 * sign x t = ∑ a, f a * (eval f x * sign x (a+t)) := by
    rw [sq]
    nth_rw 1 [eval]
    simp only [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [sign_add]
    ring
  simp_rw [at_input]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum,eval_sign_sum,mul_left_comm]

theorem boolean_corr {f : G → ℝ} (boolean : ∀ x, eval f x = 1 ∨ eval f x = -1) :
    ∀ t : G, t ≠ 0 → ∑ a, f a * f (a+t) = 0 := by
  let _ := inputs G
  intro t ht
  have one (x) : eval f x ^ 2 = 1 := by rcases boolean x with eq|eq <;> norm_num [eq]
  have nz : (Fintype.card (Input G):ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Input G)
  apply (mul_eq_zero.mp ?_).resolve_left nz
  rw [← square_sum]
  simp only [one,one_mul]
  simpa only [show ∀ x : Input G, sign x 0 = 1 from by simp [sign],mul_one] using orthogonal ht

end
end FourierDim.Project
