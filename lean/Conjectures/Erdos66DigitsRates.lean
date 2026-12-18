module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsRates.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTolerance

/-! Verifying the scalar hypotheses for the finite deviation estimate. -/

@[expose] public section
open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c β L P ε W : ℝ} {D z κ : ℕ}

theorem energy (h : Scale c L P ε W D z κ) : c*(64*L) ≤ rate c * L := by
  have H : 64*c ≤ rate c := by unfold rate; linarith [h.positive]
  linarith [mul_le_mul_of_nonneg_right H h.L_pos.le]

theorem energy_nonneg (h : Scale c L P ε W D z κ) : 0 ≤ c*(64*L) :=
  mul_nonneg h.positive.le (mul_nonneg (by norm_num) h.L_pos.le)

theorem total (h : Scale c L P ε W D z κ) :
    (1+ε)^z * ((1+1/(D:ℝ))^2 * (2*(c*(64*L)))) ≤ rate c * L := by
  have hu := h.one_over_D
  have hp : (1+1/(D:ℝ))^2 ≤ 4 := by
    have h₀ : 0 ≤ 1/(D:ℝ) := by positivity
    nlinarith
  have hE := h.energy_nonneg
  refine (mul_le_mul h.upper_two
    (mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*(c*(64*L)) by positivity))
    (by positivity) (by norm_num)).trans ?_
  unfold rate
  linarith [h.L_pos]

theorem second (h : Scale c L P ε W D z κ) :
    3*(rate c * L)*exp (-R D L) ≤ exp (-(R D L/2)) := by
  have hm : 3*(rate c * L) ≤ exp (R D L/2) := by
    linarith [h.multiplication,mul_nonneg h.rate_pos.le h.L_pos.le]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem k_pos (h : Scale c L P ε W D z κ) : (0:ℝ) < κ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (by exact_mod_cast h.k_ge_two)

theorem small (h : Scale c L P ε W D z κ) :
    (1+ε)^z * (c*(64*L)/κ) ≤ exp (-R D L) := by
  have hm : 2*(c*(64*L)) ≤ exp (R D L/2) := by
    linarith [h.energy,h.multiplication,h.energy_nonneg]
  rw [← mul_div_assoc, div_le_iff₀ h.k_pos]
  refine le_trans ((mul_le_mul_of_nonneg_right h.upper_two h.energy_nonneg).trans hm) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.k_big (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith [h.R_pos]

theorem degree (h : Scale c L P ε W D z κ) :
    2*(P*√(c*(64*L)/κ)) ≤ exp (-R D L) := by
  have hm : 4*(P^2*(c*(64*L))) ≤ exp (R D L/2)*exp (R D L/2) := by
    have h₁ := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) h.L_pos.le
    have hp : 4*P^2 ≤ exp (R D L/2) := by
      linarith [h.growth,h.multiplication,h.L_pos]
    have he : c*(64*L) ≤ exp (R D L/2) := by
      linarith [h.energy,h.multiplication,h.energy_nonneg]
    rw [← mul_assoc]
    exact mul_le_mul hp he h.energy_nonneg (exp_pos _).le
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow, mul_pow, sq_sqrt (div_nonneg h.energy_nonneg (Nat.cast_nonneg _)),
    show (2:ℝ)^2 = 4 by norm_num, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ h.k_pos]
  refine hm.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.k_big (sq_nonneg _))
  rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [h.R_pos]

theorem weight (h : Scale c L P ε W D z κ) : (((2^16)^z : ℕ):ℝ) ≤ G D := by
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, G]
  exact pow_le_pow_right₀ (by norm_num) (by have := h.positions; omega)

theorem param_mem (hc : 0 < c) (hβ : 0 < β) (hβ' : β ≤ 1) :
    param c β ∈ Set.Icc (0:ℝ) 1 := by
  have hr := rate_ge_one hc
  unfold param
  exact ⟨div_nonneg hβ.le (by linarith),
    (div_le_one (by linarith : 0 < 2*rate c)).mpr (by linarith)⟩

theorem valid (h : Scale c L P ε W D z κ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hD : rate c ≤ β*D) :
    (trial c β L ε D z).Valid ε P (c*(64*L)) z κ := by
  have ht := h.tol_nonneg
  have hp := h.L_pos
  refine ⟨h.small_tol, h.k_ge_two, ?_, ?_, h.weight, h.total, ?_, h.small, h.degree, h.second,
    param_mem h.positive hβ hβ', ?_, ?_, ?_, ?_⟩
  · change (0:ℝ) ≤ 1/D
    positivity
  · change (2:ℝ) ≤ 1/D*κ
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h.D_pos]
    exact h.k_le
  · change z*ε*(1+ε)^z * _ ≤ z*ε*(rate c*L)
    rw [mul_assoc ((z:ℝ)*ε)]
    exact mul_le_mul_of_nonneg_left h.total (by positivity)
  · exact mul_nonneg (by norm_num) (G_pos D).le
  · exact mul_nonneg hβ.le hp.le
  · exact mul_nonneg hβ.le hp.le
  · change exp (2*G D) * (z*ε*(rate c*L)) ≤ β*L
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    refine (mul_le_mul_of_nonneg_right h.tilt_small h.rate_pos.le).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h.D_pos]
    exact hD

end Erdos66.Digit.Scale
