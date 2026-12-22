import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pointwise sign inequality for the three perfect matchings on four vertices. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

def edgeSign (x : ℝ) : ℝ := if x < 0 then -1 else if x = 0 then 0 else 1

theorem sign_cases (x : ℝ) : (edgeSign x = -1 ∧ x < 0) ∨
    (edgeSign x = 0 ∧ x = 0) ∨ (edgeSign x = 1 ∧ 0 < x) := by
  rcases lt_trichotomy x 0 with e|e|e
  · exact Or.inl ⟨ite_eq_left e,e⟩
  · exact Or.inr (Or.inl ⟨by simp [e,edgeSign],e⟩)
  exact Or.inr (Or.inr ⟨by simp [edgeSign,e.not_gt,e.ne'],e⟩)

theorem sign_sq (x : ℝ) : edgeSign x ^ 2 = if x ≠ 0 then 1 else 0 := by
  rcases sign_cases x with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · norm_num [a,b.ne]
  · norm_num [a,b,edgeSign]
  · norm_num [a,b.ne']

theorem sign_mul (x y : ℝ) : edgeSign (x*y) = edgeSign x * edgeSign y := by
  rcases sign_cases x with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases sign_cases y with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;> rw [a,c]
  · have h := mul_pos_of_neg_of_neg b d
    simp [edgeSign,h.not_gt,h.ne']
  · simp [d,edgeSign]
  · simp [edgeSign,mul_neg_of_neg_of_pos b d]
  · simp [b,edgeSign]
  · simp [b,edgeSign]
  · simp [b,edgeSign]
  · simp [edgeSign,mul_neg_of_pos_of_neg b d]
  · simp [d,edgeSign]
  · have h := mul_pos b d
    simp [edgeSign,h.not_gt,h.ne']

def mark (x y z : ℝ) :=
  edgeSign x ^ 2 + edgeSign y ^ 2 + edgeSign z ^ 2 +
    3*(edgeSign x * edgeSign y + edgeSign x * edgeSign z + edgeSign y * edgeSign z)

theorem mark_bound (x y z : ℝ) : mark x y z ≤ if x+y+z ≠ 0 then 12 else 0 := by
  unfold mark
  rcases sign_cases x with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases sign_cases y with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
    rcases sign_cases z with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;>
    rw [a,c,e] <;> split <;> norm_num
  all_goals rename_i h
  all_goals simp only [ne_eq,not_not] at h
  all_goals linarith

end
end FourierDim
