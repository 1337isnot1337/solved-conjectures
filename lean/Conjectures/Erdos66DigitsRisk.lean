module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsRisk.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsRates

/-! The exponential rate and the first admissible D depend on the
requested accuracy. The preassigned lower bound on L at each D
depends only on c and D. -/

@[expose] public section
open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c β L P ε W : ℝ} {D z κ : ℕ}

theorem loss_le (h : Scale c L P ε W D z κ) (hD : rate c ≤ β*D) :
    (trial c β L ε D z).loss ε P (c*(64*L)) z κ ≤ 20*β*L := by
  have h₁ : rate c * L / D ≤ β*L := by
    rw [div_le_iff₀ h.D_pos]
    linarith [mul_le_mul_of_nonneg_right hD h.L_pos.le]
  have h₂ : L/D ≤ β*L := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)) h₁
    exact le_mul_of_one_le_left h.L_pos.le (rate_ge_one h.positive)
  have h₃ : 16*(1/(D:ℝ)) * (c*(64*L)) ≤ β*L := by
    refine le_trans ?_ h₁
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
    unfold rate
    linarith [h.L_pos]
  have hr := (mul_le_mul_of_nonneg_right h.relative h.energy_nonneg).trans h₃
  have h₄ := exp_le_one_iff.mpr (show -R D L ≤ 0 by linarith [h.R_pos])
  have h₅ := exp_le_one_iff.mpr (show -(R D L/2) ≤ 0 by linarith [h.R_pos])
  have h₆ := mul_le_mul_of_nonneg_left h₅ (G_pos D).le
  have h₇ : 0 ≤ hits D * G D := mul_nonneg (hits_pos D).le (G_pos D).le
  change (relError ((1-ε)^z) ((1+ε)^z) (1/D) + 2*(1+ε)^z/κ) * (c*(64*L)) +
    4 * (((((t D+1 : ℕ):ℝ) * (hits D * G D) + β*L) + β*L) +
    G D * exp (-(R D L/2))) + (P + 2 * hits D * G D + exp (-R D L)) ≤ _
  linarith only [h.truncation,h.target_size,h.bound,h₂,hr,h₄,h₆,h₇]

theorem exponent_pos (hc : 0 < c) (hβ : 0 < β) : 0 < exponent c β := by
  have hr := zero_lt_one.trans_le (rate_ge_one hc)
  unfold exponent param
  positivity

theorem exponent_le (hc : 0 < c) (hβ : 0 < β) (hβ' : β ≤ 1) : 8*exponent c β ≤ β := by
  have h := mul_le_mul_of_nonneg_right (param_mem hc hβ hβ').2 hβ.le
  unfold exponent
  linarith

theorem light_exponent (hc : 0 < c) (β L : ℝ) :
    (param c β)^2*(rate c*L) - param c β*(β*L) = -4*exponent c β*L := by
  have hr := zero_lt_one.trans_le (rate_ge_one hc)
  unfold exponent param
  field_simp
  ring

theorem heavy_exponent (h : Scale c L P ε W D z κ) (hβ : 0 < β) :
    (1-2*G D)*(β*L/G D) ≤ -(β*L) := by
  have hG := G_pos D
  have h₀ := mul_pos hβ h.L_pos
  have h₁ : 1-2*G D ≤ -G D := by linarith [G_lower D,h.D_pos]
  exact (mul_le_mul_of_nonneg_right h₁ (div_pos h₀ hG).le).trans_eq (by field_simp)

theorem many_exponent (h : Scale c L P ε W D z κ) :
    2048*L ≤ ((t D+1 : ℕ):ℝ)*R D L := by
  rw [R, ← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) h.D_pos), t]
  push_cast
  linarith [h.L_pos]

theorem entropy (h : Scale c L P ε W D z κ) {γ : ℝ} (hD : 8192 ≤ γ*D) :
    128*W ≤ γ*L := by
  apply (mul_le_mul_iff_right₀ h.D_pos).mp
  linarith [mul_le_mul_of_nonneg_right hD h.L_pos.le,h.step_high]

theorem risk_arithmetic {B N K A G J X Y : ℝ}
    (h₁ : K*X ≤ B) (h₂ : K*(N*Y) ≤ B) (h₃ : K*A ≤ B)
    (h₄ : K*G ≤ B) (h₅ : J*Y ≤ B) :
    2 * (K * (X + N*(3*Y) + (2*A + G))) + J * (3*Y) ≤ 17*B := by
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem risk_le (h : Scale c L P ε W D z κ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hD : 8192 ≤ exponent c β*D) :
    (trial c β L ε D z).risk L W ≤ exp (-exponent c β * L) := by
  let γ := exponent c β
  have hγ : 0 < γ := exponent_pos h.positive hβ
  have hβγ : 8*γ ≤ β := exponent_le h.positive hβ hβ'
  have hγL := mul_le_mul_of_nonneg_right hβγ h.L_pos.le
  have hβL := mul_le_mul_of_nonneg_right hβ' h.L_pos.le
  have hE : 128*W ≤ γ*L := h.entropy hD
  have hW : 0 ≤ W := by linarith [h.W_bound,h.R_pos]
  have hm := h.many_exponent
  have hfac : 17*exp (-2*γ*L) ≤ exp (-γ*L) := by
    have ht : 17 ≤ exp (γ*L) :=
      le_trans (by linarith [hD,mul_le_mul_of_nonneg_left h.L_ge_D hγ.le]) (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  refine le_trans ?_ hfac
  unfold Trial.risk ColumnTest.failure
  simp only [trial]
  apply risk_arithmetic
  · rw [← exp_add, exp_le_exp]
    linarith
  · rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  · rw [light_exponent h.positive, ← exp_add, exp_le_exp]
    linarith
  · rw [← exp_add, exp_le_exp]
    linarith [h.heavy_exponent hβ]
  · rw [← exp_add, exp_le_exp]
    linarith

end Erdos66.Digit.Scale
