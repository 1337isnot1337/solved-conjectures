import Conjectures.MooreRootsPair

/-! The two correction terms for the five path roots. -/

namespace MooreGap.Series
open Roots
noncomputable section

def A (x : ℝ) := x*(4-x^2)/32
def B (x : ℝ) := 5*(x^2-1)*(x^2-4)/324
def W (x : ℝ) := (4-x^2)/12

theorem weight_eq (i : Fin 5) : weight i = W (alpha i) := by
  have h := weight_cos i
  norm_num at h
  unfold W
  linarith

theorem shape (x : ℝ) : p 5 x = x*(x^2-1)*(x^2-3) := by
  norm_num [p,P]
  ring

theorem alpha_sq (i : Fin 5) :
    alpha i ^ 2 = 0 ∨ alpha i ^ 2 = 1 ∨ alpha i ^ 2 = 3 := by
  have h := root i
  rw [shape,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero] at h
  rcases h with (eq|eq)|eq
  · exact .inl (by rw [eq]; norm_num)
  · exact .inr (.inl eq)
  · exact .inr (.inr eq)

theorem weight_integral (i : Fin 5) : ∃ m : ℤ, 12*weight i = (m:ℝ) := by
  rw [weight_eq,W]
  rcases alpha_sq i with h|h|h
  · exact ⟨4,by norm_num [h]⟩
  · exact ⟨3,by norm_num [h]⟩
  · exact ⟨1,by norm_num [h]⟩

theorem A_rev (i : Fin 5) : A (alpha i.rev) = -A (alpha i) := by
  rw [A,A,alpha_rev i]
  ring

end
end MooreGap.Series
