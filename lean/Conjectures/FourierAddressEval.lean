import Conjectures.FourierAddressSupport

namespace FourierDim.Address
open Finset Project
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

def index (x : Input (Space A)) : Input A :=
  x.comp (LinearMap.inl (ZMod 2) A (Input A → ZMod 2))

theorem sign_row (x : Input (Space A)) (a : A) (t : Input A) :
    sign x (row (a,t)) = sign (index x) a * sign x (row (0,t)) := by
  have eq : row (a,t) = ((a,0) : Space A) + row (0,t) := by
    ext <;> simp [row]
  rw [eq,sign_add]
  rfl

variable [Fintype A] [Fintype (Input A)]

theorem eval_eq (x : Input (Space A)) :
    eval coeff x = sign x (row (0,index x)) := by
  have body (a : A) (t : Input A) :
      coeff (row (a,t)) * sign x (row (a,t)) =
        (sign t a * sign (index x) a) * (sign x (row (0,t)) / Fintype.card A) := by
    rw [coeff_row,sign_row]
    ring
  calc
    eval coeff x = ∑ z ∈ Pairs.support coeff, coeff z * sign x z := by
      symm
      apply sum_subset (subset_univ _)
      intro z hz out
      have zero : coeff z = 0 := by
        by_contra ne
        exact out (mem_filter.mpr ⟨hz,ne⟩)
      rw [zero,zero_mul]
    _ = ∑ t : Input A, (∑ a, sign t a * sign (index x) a) *
        (sign x (row (0,t)) / Fintype.card A) := by
      rw [support_eq, sum_image row_injective.injOn, Fintype.sum_prod_type_right]
      simp only [body,sum_mul]
    _ = _ := by
      rw [sum_eq_single_of_mem (index x) (mem_univ _)]
      · have pos : (Fintype.card A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        simp only [Project.sign_mul,sum_const,card_univ,nsmul_eq_mul,mul_one]
        field_simp
      intro t _ ne
      rw [dual_orthogonal ne,zero_mul]

theorem boolean (x : Input (Space A)) : eval coeff x = 1 ∨ eval coeff x = -1 := by
  rw [eval_eq]
  unfold sign
  split <;> simp

end
end FourierDim.Address
