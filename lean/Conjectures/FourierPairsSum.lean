import Conjectures.FourierPairsEstimate

/-! Pushing coefficients forward along an additive map groups the
autocorrelation by the same fibers. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G H : Type} [Fintype G] [DecidableEq H]

def push (p : G → H) (f : G → ℝ) (a : H) :=
  ∑ x ∈ univ.filter (fun x => p x = a), f x

theorem push_sum [Fintype H] (p : G → H) (f : G → ℝ) (g : H → ℝ) :
    (∑ a, push p f a * g a) = ∑ x, f x * g (p x) := by
  simp only [push,sum_mul,sum_filter]
  rw [sum_comm]
  simp

variable [AddCommGroup G] [AddCommGroup H] {p : G → H}

theorem translate_push (add : ∀ x y, p (x+y) = p x + p y) (f : G → ℝ) (x : G) (a : H) :
    push p f (p x+a) = ∑ t ∈ univ.filter (fun t => p t = a), f (x+t) := by
  rw [push,sum_filter,sum_filter,← (Equiv.addLeft x).sum_comp]
  simp only [Equiv.coe_addLeft,add,add_right_inj]
  exact fun _ _ => mem_univ _

variable [Fintype H]

theorem push_identity (add : ∀ x y, p (x+y) = p x + p y) (f : G → ℝ) (a : H) :
    (∑ u, push p f u * push p f (u+a)) =
      ∑ t ∈ univ.filter (fun t => p t = a), ∑ x, f x * f (x+t) := by
  rw [push_sum p f (fun u => push p f (u+a))]
  simp_rw [translate_push add,mul_sum]
  rw [sum_comm]

theorem push_corr (add : ∀ x y, p (x+y) = p x + p y) {f : G → ℝ}
    (corr : ∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) :
    ∀ a : H, a ≠ 0 → ∑ u, push p f u * push p f (u+a) = 0 := by
  intro a ha
  rw [push_identity add]
  apply sum_eq_zero
  intro t ht
  apply corr t
  rintro rfl
  have zero : p 0 = 0 := add_left_cancel (by simpa only [zero_add,add_zero] using (add 0 0).symm :
    p 0 + p 0 = p 0 + 0)
  exact ha ((mem_filter.mp ht).2.symm.trans zero)

end
end FourierDim.Pairs
