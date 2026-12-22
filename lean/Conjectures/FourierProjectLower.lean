import Conjectures.FourierProjectParseval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A class of k nonzero coefficients survives on at least one in k inputs. -/

namespace FourierDim.Project
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

theorem class_upper (f : G → ℝ) (T : Finset G) (x : Input G) :
    (∑ a ∈ T, twist f x a)^2 ≤ (T.card:ℝ) * ∑ a ∈ T, (f a)^2 := by
  simpa only [one_mul,one_pow,twist_square,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (twist f x)

variable [Fintype (Input G)]

theorem nonzero_count (f : G → ℝ) (T : Finset G) (live : ∃ a ∈ T, f a ≠ 0) :
    Fintype.card (Input G) ≤ T.card *
      (univ.filter fun x : Input G => ∑ a ∈ T, twist f x a ≠ 0).card := by
  let N := univ.filter fun x : Input G => ∑ a ∈ T, twist f x a ≠ 0
  let m := ∑ a ∈ T, (f a)^2
  obtain ⟨a,ha,ne⟩ := live
  have pos : 0 < m := sum_pos' (fun _ _ => sq_nonneg _) ⟨a,ha,sq_pos_of_ne_zero ne⟩
  have upper : (Fintype.card (Input G):ℝ) * m ≤ (T.card:ℝ) * N.card * m := calc
    _ = ∑ x : Input G, (∑ b ∈ T, twist f x b)^2 := (parseval f T).symm
    _ = ∑ x ∈ N, (∑ b ∈ T, twist f x b)^2 := by
      symm
      apply sum_subset (subset_univ _)
      intro x hx out
      have zero : ∑ b ∈ T, twist f x b = 0 := by
        by_contra h
        exact out (mem_filter.mpr ⟨hx,h⟩)
      rw [zero]
      norm_num
    _ ≤ ∑ _x ∈ N, (T.card:ℝ) * m := sum_le_sum fun x _ => class_upper f T x
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  exact_mod_cast (le_of_mul_le_mul_right upper pos)

end
end FourierDim.Project
