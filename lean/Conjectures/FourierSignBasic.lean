import Conjectures.FourierProjectSpace

/-! Character orthogonality on the frequency side. Both orthogonality
relations compute the same total sum and hence identify the cardinalities. -/

namespace FourierDim.Project
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem dual_orthogonal {x y : Input G} (h : x ≠ y) : ∑ a : G, sign x a * sign y a = 0 := by
  obtain ⟨b,hb⟩ : ∃ b : G, x b ≠ y b := by
    by_contra! eq
    exact h (LinearMap.ext eq)
  have neg : sign x b * sign y b = -1 := by
    have cases' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    unfold sign
    rcases cases' (x b) with hx|hx <;> rcases cases' (y b) with hy|hy <;>
      simp [hx,hy] at hb ⊢
  have turn (a : G) : sign x (a+b) * sign y (a+b) = -(sign x a * sign y a) := by
    rw [sign_add,sign_add,mul_mul_mul_comm,neg,mul_neg_one]
  have eq := Equiv.sum_comp (Equiv.addRight b) (fun a => sign x a * sign y a)
  simp only [Equiv.coe_addRight,turn,sum_neg_distrib] at eq
  linarith

theorem input_card (G : Type) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    [Fintype (Input G)] : Fintype.card (Input G) = Fintype.card G := by
  classical
  have row : ∑ a : G, ∑ x : Input G, sign x a = (Fintype.card (Input G) : ℝ) := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [sign]
    intro a _ ha
    simpa only [show ∀ x : Input G, sign x 0 = 1 from by simp [sign],mul_one]
      using orthogonal ha
  have col : ∑ x : Input G, ∑ a : G, sign x a = (Fintype.card G : ℝ) := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [sign]
    intro x _ hx
    simpa only [show ∀ a : G, sign (0 : Input G) a = 1 from by simp [sign],mul_one]
      using dual_orthogonal hx
  rw [sum_comm,col] at row
  exact_mod_cast row.symm

end
end FourierDim.Project
