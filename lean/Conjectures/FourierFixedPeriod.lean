import Conjectures.FourierSignInvert

/-! Periods of the function are precisely the inputs annihilating its spectrum. -/

namespace FourierDim.Fixed
open Finset Project
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem eval_twist (f : G → ℝ) (x y : Input G) :
    eval (twist f x) y = eval f (x+y) := by
  simp only [eval,twist,add_sign,mul_assoc]

theorem period_iff (f : G → ℝ) (x : Input G) :
    (∀ y : Input G, eval f (x+y) = eval f y) ↔ ∀ a ∈ Pairs.support f, x a = 0 := by
  constructor
  · intro period a ha
    let _ := inputs G
    have same : eval (twist f x) = eval f := by
      funext y
      exact (eval_twist f x y).trans (period y)
    have eq : twist f x = f := by rw [← recover (twist f x),same,recover]
    have he := congrFun eq a
    have ne : f a ≠ 0 := (mem_filter.mp ha).2
    by_contra hx
    rw [twist,sign,ite_eq_right hx,mul_neg_one] at he
    exact ne (by linarith only [he])
  · intro vanish y
    rw [← eval_twist]
    have eq : twist f x = f := by
      funext a
      by_cases h : f a = 0
      · simp [twist,h]
      · rw [twist,sign,ite_eq_left (vanish a (mem_filter.mpr ⟨mem_univ _,h⟩)),mul_one]
    rw [eq]

end
end FourierDim.Fixed
