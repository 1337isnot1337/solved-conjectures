module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTolerance.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsConstants

/-! The same tolerance pays for the heavy-edge exponential tilt and
for the deterministic nonuniformity of the two lower supports. -/

@[expose] public section
open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c L P ε W : ℝ} {D z κ : ℕ}

theorem tol_eq (D : ℕ) : (2:ℝ)^(512*D) = (G D)^2 := by
  rw [G, ← pow_mul, show 256*D*2 = 512*D by omega]

theorem G_lower (D : ℕ) : 1 + 256*(D:ℝ) ≤ G D := by
  have H := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) (256*D)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, mul_one, show (1:ℝ)+1=2 by norm_num] at H
  exact H

theorem tilt_small (h : Scale c L P ε W D z κ) :
    exp (2*G D) * (z*ε) ≤ 1/D := by
  have hz : (z:ℝ) ≤ 16*D := by exact_mod_cast h.positions
  have hd := h.D_pos
  have hd' := h.cast_many
  have he : 16*(D:ℝ)^2 ≤ exp ((G D)^2 - 2*G D) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [show G D ^ 2 - 2*G D + 1 = (G D - 1)^2 by ring]
    have H := pow_le_pow_left₀ (show 0 ≤ 4*(D:ℝ) by positivity)
      (show 4*(D:ℝ) ≤ G D-1 by linarith [G_lower D]) 2
    linarith
  have hε := h.tol
  rw [tol_eq] at hε
  calc
    _ ≤ exp (2*G D) * (16*D * exp (-(G D)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hz hε h.tol_nonneg (by positivity)) (exp_pos _).le
    _ = 16*(D:ℝ) / exp ((G D)^2 - 2*G D) := by
      rw [div_eq_mul_inv, ← exp_neg, neg_sub, sub_eq_add_neg, exp_add]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hd]
      linarith

theorem z_tol (h : Scale c L P ε W D z κ) : z*ε ≤ 1/(D:ℝ) := by
  have h₀ := h.tol_nonneg
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_exp_iff.mpr (show 0 ≤ 2*G D by linarith [G_pos D]))).trans h.tilt_small

theorem one_over_D (h : Scale c L P ε W D z κ) : 1/(D:ℝ) ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) h.cast_many

theorem small_tol (h : Scale c L P ε W D z κ) : ε ≤ 1 :=
  h.tol.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem lower (h : Scale c L P ε W D z κ) : 1 - 1/(D:ℝ) ≤ (1-ε)^z := by
  have H := one_add_mul_le_pow (show -2 ≤ -ε by linarith [h.small_tol]) z
  rw [sub_eq_add_neg]
  exact le_trans (by linarith [h.z_tol]) H

theorem upper (h : Scale c L P ε W D z κ) : (1+ε)^z ≤ 1 + 2*(1/(D:ℝ)) := by
  let x := (z:ℝ)*ε
  have hx : x ≤ 1/2 := h.z_tol.trans h.one_over_D
  have h₀ := h.tol_nonneg
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have H : exp x ≤ 1 + 2*x := by
    rw [← neg_neg x, exp_neg]
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    have he := add_one_le_exp (-x)
    have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ 1 + 2*x by positivity)
    nlinarith
  refine le_trans ?_ (H.trans (by linarith [show x ≤ 1/(D:ℝ) from h.z_tol]))
  unfold x
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ε]) _

theorem upper_two (h : Scale c L P ε W D z κ) : (1+ε)^z ≤ 2 := by
  linarith [h.upper,h.one_over_D]

theorem relative (h : Scale c L P ε W D z κ) :
    relError ((1-ε)^z) ((1+ε)^z) (1/D) + 2*(1+ε)^z/κ ≤ 16*(1/(D:ℝ)) := by
  let x := 1/(D:ℝ)
  have hx : x ≤ 1/2 := h.one_over_D
  have h₀ : 0 ≤ x := by unfold x; positivity
  have hs : (1+x)^2 ≤ 1+3*x := by nlinarith
  have hε := h.tol_nonneg
  have hm := mul_le_mul h.upper hs (sq_nonneg _) (show 0 ≤ 1+2*x by positivity)
  have hk : (0:ℝ) < κ := by linarith [h.k_le,h.D_pos]
  have hc : 2*(1+ε)^z/κ ≤ 2*x := by
    unfold x
    rw [← mul_div_assoc, div_le_div_iff₀ hk h.D_pos]
    have H := mul_le_mul_of_nonneg_right h.upper_two h.D_pos.le
    linarith [h.k_le]
  change (1+ε)^z * (1+x)^2 - (1-ε)^z + 2*(1+ε)^z/κ ≤ 16*x
  have hl : 1-x ≤ (1-ε)^z := h.lower
  change (1+ε)^z * (1+x)^2 ≤ (1+2*x) * (1+3*x) at hm
  nlinarith

end Erdos66.Digit.Scale
