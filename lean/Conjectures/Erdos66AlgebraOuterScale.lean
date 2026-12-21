module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraOuterScale.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraDensity

/-! Section 4.2. Normalize the inner estimates and absorb upper and lower errors. -/

@[expose] public section

namespace Erdos66.Digit

open Finset Cut

namespace Cut.Normalized

variable {θ r I f μ δ R : ℝ}

theorem flat (h : Normalized θ r (I * f ^ 33) μ)
    (hθ : θ = δ / 1000) (hI : 0 ≤ I) (hf0 : 0 ≤ f) (hf : 1 ≤ θ * f)
    (hlo : (r - 2) * ((1 - θ) ^ 16 * I * (f - 1) ^ 33) ≤ R)
    (hhi : R ≤ (r + 2) * ((1 + θ) ^ 16 * I * (f + 1) ^ 33)) :
    |R - μ| ≤ δ * μ := by
  have hl := h.scale_low.trans ((h.margin.scaled_low h.size h.r0 hI hf hf0).trans hlo)
  have hu := hhi.trans ((h.margin.scaled_high h.size h.r0 hI hf hf0).trans h.scale_high)
  have hm := mul_nonneg h.margin.pos.le (zero_le_one.trans h.lo)
  have hd : δ = 1000 * θ := by linarith only [hθ]
  rw [hd, abs_le]
  constructor <;> nlinarith only [hl, hu, hm]

theorem bad (h : Normalized θ r (I * f ^ 33) μ)
    (hθ : θ = δ / 1000) (hI : 0 ≤ I) (hf0 : 0 ≤ f) (hf : 1 ≤ θ * f)
    (hhi : R ≤ (r + 2) * (16 * θ * ((1 + θ) ^ 16 * I * (f + 1) ^ 33))) :
    R ≤ δ * μ := by
  have hμ := zero_le_one.trans h.lo
  have hm : 0 ≤ 16 * θ := mul_nonneg (by norm_num) h.margin.pos.le
  have hu := (h.margin.scaled_high h.size h.r0 hI hf hf0).trans h.scale_high
  have hh : (1 + 110 * θ) * μ ≤ 2 * μ :=
    mul_le_mul_of_nonneg_right (by linarith [h.margin.small]) hμ
  rw [mul_left_comm] at hhi
  refine (hhi.trans (mul_le_mul_of_nonneg_left (hu.trans hh) hm)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hθ, h.margin.pos]) hμ

end Cut.Normalized

namespace Encoding

variable {m : Fin 16 → ℕ} {p Q B K : ℕ} [Fact p.Prime] (E : Encoding m p)
    {θ : ℝ}

theorem norm_scale (hθ : Margin θ) (hm : ∀ i, 2 ≤ m i)
    (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p) (hB : 1 ≤ θ * B) (hQ : B * E.q ≤ Q)
    (hcard : (E.D E.q).card = I m * E.f ^ 33 * ∏ i, (p + m i - 2))
    (hq : E.q = I m * E.f ^ 33 * p ^ 32) :
    Normalized θ ((Q : ℝ) / E.q) ((I m : ℝ) * (E.f : ℝ) ^ 33)
      (((E.D Q).card : ℝ) ^ 2 / Q) := by
  have hq0 : 0 < (E.q : ℝ) := Nat.cast_pos.mpr E.q_pos
  have hB0 : 0 < B := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.cast_zero, mul_zero] at hB
    exact not_le.mpr zero_lt_one hB)
  have hQ0 : 0 < (Q : ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos hB0 E.q_pos).trans_le hQ)
  have hr : (B : ℝ) ≤ (Q : ℝ) / E.q := (le_div_iff₀ hq0).mpr (by exact_mod_cast hQ)
  have hb : 1 ≤ (I m : ℝ) * (E.f : ℝ) ^ 33 := by
    exact_mod_cast (show 1 ≤ I m * E.f ^ 33 from Nat.mul_pos E.I_pos (pow_pos E.f_pos _))
  obtain ⟨hl, hu⟩ := support_product hm hp
  obtain ⟨hlo, hhi⟩ := E.outer_card Q
  apply normalized (y := (p : ℝ) ^ 16) hθ (by positivity)
    (hB.trans (mul_le_mul_of_nonneg_left hr hθ.pos.le)) hb (by positivity) hQ0 _ _ _ hlo hhi
  · have he : (E.q : ℝ) = (I m : ℝ) * (E.f : ℝ) ^ 33 * ((p : ℝ) ^ 16) ^ 2 := by
      rw [hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rw [mul_assoc, ← he, div_mul_cancel₀ _ hq0.ne']
  · rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_left_comm ((1 + θ) ^ 16)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem scale_upper (hK : Q ≤ K * E.q) :
    (Q : ℝ) / E.q ≤ K := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr E.q_pos : 0 < (E.q : ℝ))]
  exact_mod_cast hK

end Encoding

end Erdos66.Digit
