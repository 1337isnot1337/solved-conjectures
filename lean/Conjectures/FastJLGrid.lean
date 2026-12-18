import Conjectures.FastJLDraw

/-! Only a fixed geometric grid of orders is needed. -/
namespace FastJL
open Real
noncomputable section

variable {B p k d : ℕ} {C D L ε U : ℝ}

theorem on_grid (hb : 1 < B) (hu : 1 < U) :
    ∃ p : ℕ, 0 < p ∧ U ≤ (↑(B^p : ℕ) : ℝ) ∧ (↑(B^p : ℕ) : ℝ) ≤ B * U := by
  have hb' : 1 < (B:ℝ) := by exact_mod_cast hb
  have h : ∃ n : ℕ, U < (B:ℝ)^n := pow_unbounded_of_one_lt U hb'
  have h₁ := Nat.find_spec h
  have h₂ := @Nat.find_min' _ _ h
  generalize Nat.find h = j at h₁ h₂
  cases j with
  | zero => rw [pow_zero] at h₁; linarith
  | succ j =>
    refine ⟨j+1,by omega,by simpa using h₁.le,?_⟩
    have hs : (B:ℝ)^j ≤ U := le_of_not_gt (fun ht => Nat.not_succ_le_self _ (h₂ ht))
    rw [Nat.cast_pow,pow_succ',mul_comm (B:ℝ)]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (mul_comm _ _)

theorem grid_target (hb : 1 < B) (hC : 0 < C) (hL : 1 ≤ L)
    (he : 0 < ε) (he₁ : ε ≤ 1) :
    ∃ p : ℕ, 0 < p ∧ 5*L ≤ ε^2/(32*(C/(↑(B^p : ℕ)))) ∧
      (↑(B^p : ℕ) : ℝ) ≤ (B:ℝ)*(160*C+2)*(L/ε^2) := by
  have hL₀ : 0 < L := by linarith
  have hu : 1 < (160*C+2)*L/ε^2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hC hL₀]
  obtain ⟨p,hp,h₁,h₂⟩ := on_grid hb hu
  have hb₀ : 0 < B := by omega
  refine ⟨p,hp,?_,h₂.trans_eq (by ring)⟩
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith

theorem exp_slack {u : ℝ} (hL : 1 ≤ L) (hu : u ≤ exp L) :
    u * (2 * exp (-(5 * L))) ≤ 1/6 := by
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have h : 12 ≤ exp (4*L) := by
    calc
      (12:ℝ) ≤ 2^4 := by norm_num
      _ ≤ exp 1 ^ 4 := by gcongr
      _ = exp (4:ℝ) := by rw [show (4:ℝ) = ↑(4:ℕ)*1 by norm_num,exp_nat_mul]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  calc
    _ ≤ exp L * (2 * exp (-(5 * L))) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 2 / exp (4*L) := by rw [mul_left_comm,← exp_add,show L + -(5*L) = -(4*L) by ring,exp_neg,div_eq_mul_inv]
    _ ≤ _ := by rw [div_le_iff₀ (exp_pos _)]; linarith

theorem cap_dimension (hk : (k:ℝ) ≤ C * L) (hC : 1 ≤ D) (h : C ≤ D) (hL : 0 ≤ L) :
    (↑(min d k):ℝ) ≤ D * min (d:ℝ) L := by
  have hD : 0 ≤ D := by linarith
  rw [Nat.cast_min,mul_min_of_nonneg _ _ hD]
  exact le_min ((min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) hC))
    ((min_le_right _ _).trans (hk.trans (mul_le_mul_of_nonneg_right h hL)))

end
end FastJL
