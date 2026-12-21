import Conjectures.MooreRootsOrder

/-! Doubling a spectral angle acts on 2 cos(2θ) by the map x ↦ x² − 2.
The endpoint at angle zero is included when doubling leaves the path spectrum. -/

namespace MooreGap.Double
open Roots Real
noncomputable section

variable {k : ℕ}

def beta (i : Fin k) : ℝ := (alpha i)^2 - 2

def values : Option (Fin k) → ℝ
  | none => 2
  | some i => beta i

theorem cosine (i : Fin k) : beta i = 2*cos (2*theta i) := by
  rw [beta,alpha,cos_two_mul]
  ring

theorem twice (i : Fin k) : beta i ^ 2 - 2 = 2*cos (2*(2*theta i)) := by
  rw [cosine,cos_two_mul (2*theta i)]
  ring

theorem below (i : Fin k) (h : 2*(i.val+1) ≤ k+1) :
    ∃ j : Option (Fin k), values j = beta i^2-2 := by
  rw [twice]
  rcases h.eq_or_lt with eq|lt
  · have half : 2*theta i = π := by
      have he : 2*((i.val:ℝ)+1) = (k:ℝ)+1 := by exact_mod_cast eq
      rw [theta,← mul_div_assoc,← mul_assoc,he,mul_div_cancel_left₀ _ (by positivity)]
    refine ⟨none,?_⟩
    rw [values,half,cos_two_pi,mul_one]
  let j : Fin k := ⟨2*i.val+1,by omega⟩
  have angle : theta j = 2*theta i := by
    dsimp [theta,j]
    push_cast
    ring
  exact ⟨some j,(cosine j).trans (by rw [angle])⟩

theorem closed (i : Option (Fin k)) : ∃ j : Option (Fin k), values j = values i^2-2 := by
  rcases i with _|i
  · exact ⟨none,by norm_num [values]⟩
  by_cases h : 2*(i.val+1) ≤ k+1
  · exact below i h
  rw [values,show beta i = beta i.rev by rw [beta,beta,alpha_rev,neg_sq]]
  exact below i.rev (by rw [Fin.val_rev]; omega)

theorem between (hk : 6 ≤ k) :
    1 < beta (⟨0,by omega⟩:Fin k) ∧ beta (⟨0,by omega⟩:Fin k) < 2 := by
  let i : Fin k := ⟨0,by omega⟩
  have pos : 0 < 2*theta i := mul_pos (by norm_num) (theta_pos i)
  have small : 2*theta i < π/3 := by
    dsimp [theta,i]
    simp only [Nat.cast_zero,zero_add,one_mul]
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
    have seven : (7:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hk
    linarith [mul_le_mul_of_nonneg_left seven pi_pos.le,pi_pos]
  have u := cos_lt_cos_of_nonneg_of_le_pi pos.le (show π/3 ≤ π by linarith [pi_pos]) small
  have v := cos_lt_cos_of_nonneg_of_le_pi (le_refl _) (show 2*theta i ≤ π by linarith [pi_pos]) pos
  rw [cos_pi_div_three] at u
  rw [cos_zero] at v
  change 1 < beta i ∧ beta i < 2
  rw [cosine]
  constructor <;> linarith

end
end MooreGap.Double
