import Conjectures.FourierProjectCharacter
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Orthogonality on the linear dual by translating by a separating coordinate. -/

namespace FourierDim.Project
open Finset Module
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

theorem separates {a b : G} (h : a ≠ b) : ∃ t : Input G, t a ≠ t b := by
  let B := Free.chooseBasis (ZMod 2) G
  by_contra! same
  apply h
  exact B.ext_elem (fun i => same (B.coord i))

theorem opposite {a b : G} {t : Input G} (h : t a ≠ t b) :
    sign t a * sign t b = -1 := by
  have cases' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  unfold sign
  rcases cases' (t a) with h₁|h₁ <;> rcases cases' (t b) with h₂|h₂ <;>
    simp [h₁,h₂] at h ⊢

variable [Fintype (Input G)]

theorem orthogonal {a b : G} (h : a ≠ b) : ∑ x : Input G, sign x a * sign x b = 0 := by
  obtain ⟨t,ht⟩ := separates h
  have turn (x : Input G) : sign (x+t) a * sign (x+t) b = -(sign x a * sign x b) := by
    rw [add_sign,add_sign,mul_mul_mul_comm,opposite ht,mul_neg_one]
  have eq := Equiv.sum_comp (Equiv.addRight t) (fun x => sign x a * sign x b)
  simp only [Equiv.coe_addRight,turn,sum_neg_distrib] at eq
  linarith

end
end FourierDim.Project
