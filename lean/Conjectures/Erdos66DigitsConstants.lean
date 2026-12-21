module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsConstants.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTrial

/-! A choice of parameters with truncation order proportional to the
number of digits. The threshold does not depend on the requested
accuracy, the digit construction constants, or the target. -/

@[expose] public section
open Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Scale

def rate (c : ℝ) := 1 + 1024*c

def G (D : ℕ) := (2:ℝ)^(256*D)

def t (D : ℕ) := 1048576*D

def hits (D : ℕ) := ((2*(t D+1)^2 : ℕ):ℝ)

def R (D : ℕ) (L : ℝ) := L/(512*D)

def param (c β : ℝ) := β/(2*rate c)

def exponent (c β : ℝ) := param c β * β / 8

def trial (c β L ε : ℝ) (D z : ℕ) : Trial where
  G := G D
  M := rate c * L
  H := z * ε * (rate c * L)
  R := R D L
  D := R D L / 2
  η := 1/D
  a := param c β
  u := 2 * G D
  x := β*L
  y := β*L
  t := t D

end Scale

open Scale in
def threshold (c : ℝ) (D : ℕ) :=
  max (8 * Scale.rate c * (2048*D)^2)
    ((D:ℝ) * ((((t D+1 : ℕ) : ℝ)+2) * (hits D * G D) + G D))

/-- All hypotheses used in the scalar estimates. -/
structure Scale (c L P ε W : ℝ) (D z κ : ℕ) : Prop where
  positive : 0 < c
  many : 2 ≤ D
  length : threshold c D ≤ L
  growth : P^2 ≤ L
  bound : 1 ≤ P
  positions : z ≤ 16*D
  tol_nonneg : 0 ≤ ε
  tol : ε ≤ exp (-((2:ℝ)^(512*D)))
  step_low : L ≤ 64 * D * W
  step_high : D * W ≤ 64 * L
  start : W ≤ log κ

namespace Scale
variable {c L P ε W : ℝ} {D z κ : ℕ}

theorem G_pos (D : ℕ) : 0 < G D := by unfold G; positivity

theorem hits_pos (D : ℕ) : 0 < hits D := by unfold hits; positivity

theorem rate_ge_one (hc : 0 < c) : 1 ≤ rate c := by unfold rate; linarith

theorem cast_many (h : Scale c L P ε W D z κ) : (2:ℝ) ≤ D := by exact_mod_cast h.many

theorem D_pos (h : Scale c L P ε W D z κ) : (0:ℝ) < D := by linarith [h.cast_many]

theorem rate_pos (h : Scale c L P ε W D z κ) : 0 < rate c :=
  zero_lt_one.trans_le (rate_ge_one h.positive)

theorem L_bound (h : Scale c L P ε W D z κ) :
    8 * rate c * (2048*D)^2 ≤ L :=
  (le_max_left _ _).trans h.length

theorem L_large (h : Scale c L P ε W D z κ) : (D:ℝ)^2 ≤ L := by
  have H := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) (sq_nonneg (2048*(D:ℝ)))
  nlinarith [h.L_bound, sq_nonneg (D:ℝ)]

theorem L_ge_D (h : Scale c L P ε W D z κ) : (D:ℝ) ≤ L := by
  nlinarith [h.cast_many, h.L_large]

theorem L_pos (h : Scale c L P ε W D z κ) : 0 < L := h.D_pos.trans_le h.L_ge_D

theorem R_pos (h : Scale c L P ε W D z κ) : 0 < R D L :=
  div_pos h.L_pos (mul_pos (by norm_num) h.D_pos)

theorem W_bound (h : Scale c L P ε W D z κ) : 8*R D L ≤ W := by
  rw [R, ← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) h.D_pos)]
  linarith [h.step_low]

theorem truncation (h : Scale c L P ε W D z κ) :
    (((t D+1 : ℕ) : ℝ)+2) * (hits D * G D) + G D ≤ L/D := by
  rw [le_div_iff₀ h.D_pos, mul_comm]
  exact (le_max_right _ _).trans h.length

theorem target_size (h : Scale c L P ε W D z κ) : P ≤ L/D := by
  rw [le_div_iff₀ h.D_pos]
  nlinarith [sq_nonneg (P-(D:ℝ)), h.L_large, h.growth]

theorem multiplication (h : Scale c L P ε W D z κ) :
    8 * rate c * L ≤ exp (R D L / 2) := by
  have hd := h.D_pos
  have hr := h.R_pos
  have he : R D L / 4 ≤ exp (R D L / 4) := by linarith [add_one_le_exp (R D L / 4)]
  rw [show R D L / 2 = R D L / 4 + R D L / 4 by ring, exp_add, ← sq]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [R, div_div, show 512*(D:ℝ)*4 = 2048*D by ring, div_pow,
    le_div_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_right h.L_bound h.L_pos.le
  linarith

theorem k_big (h : Scale c L P ε W D z κ) : exp (8*R D L) ≤ κ := by
  have hκ : 0 < κ := by
    by_contra! hκ
    have h' := h.start
    rw [Nat.eq_zero_of_le_zero hκ, Nat.cast_zero, log_zero] at h'
    linarith [h.W_bound, h.R_pos]
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr hκ)).mp (h.W_bound.trans h.start)

theorem k_le (h : Scale c L P ε W D z κ) : 2*(D:ℝ) ≤ κ := by
  have h₁ := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) h.L_pos.le
  have h₂ := exp_le_exp.mpr (show R D L / 2 ≤ 8*R D L by linarith [h.R_pos])
  linarith [h.L_ge_D,h.D_pos,h.multiplication,h.k_big]

theorem k_ge_two (h : Scale c L P ε W D z κ) : 2 ≤ κ := by
  exact_mod_cast (show (2:ℝ) ≤ κ by linarith [h.k_le,h.cast_many])

end Scale
end Erdos66.Digit
