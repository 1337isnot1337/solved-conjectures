import Conjectures.EdgePolytopeEhrhart.Analysis
import Conjectures.EdgePolytopeEhrhart.Check
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The linear coefficient for large cliques
-/

namespace EdgePolytopeEhrhart

open Polynomial

theorem lin_sub (d : ℕ) (S T : ℚ[X]) : lin d (S - T) = lin d S - lin d T := by
  have h := lin_add d (S - T) T
  rw [sub_add_cancel] at h
  linarith

section Main

variable {a b e d : ℕ}

theorem main_expand (a b e : ℕ) :
    (1 + X : ℚ[X]) ^ e * ((1 + X) ^ a - X * (C (a : ℚ) + C (b : ℚ) * X)) ^ 4 =
      (1 + X) ^ (4 * a + e) - C 4 * mono 1 1 (3 * a + e) a b + C 6 * mono 2 2 (2 * a + e) a b -
        C 4 * mono 3 3 (a + e) a b + mono 4 4 e a b := by
  have h4 : (C 4 : ℚ[X]) = 4 := rfl
  have h6 : (C 6 : ℚ[X]) = 6 := rfl
  simp only [mono, h4, h6]
  ring

theorem half_bound {M n : ℕ} (h : n ≤ 2 * (M + 1)) (hn : 0 < n) : (1 : ℝ) / (M + 1) ≤ 2 / n := by
  have h' : (n : ℝ) ≤ 2 * (M + 1) := by exact_mod_cast h
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) this]
  linarith

/-- The three middle terms are lower order. -/
theorem main_error (ha : 4 ≤ a) (hb : b ≤ a) (he : e ≤ 1) (hd : d + 1 = 4 * a + e) {L : ℝ}
    (hL : 0 < L) :
    |(lin d ((1 + X) ^ e * ((1 + X) ^ a - X * (C (a : ℚ) + C (b : ℚ) * X)) ^ 4) : ℝ) -
      harmonic d - lin d (mono 4 4 e a b)| ≤
      8 * a * (3 * a + 2) / (5 * a - 3) + 6 * a ^ 2 / (3 * a - 2) +
        2 * a ^ 3 * (4 * L / ((7 * a - 7) * (7 * a - 5)) + 2 / ((7 * a - 7) * L)) := by
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hA : (0 : ℝ) ≤ a := by positivity
  have hα : |((a : ℚ) : ℝ)| ≤ a := by simp
  have hβ : |((b : ℚ) : ℝ)| ≤ a := by simpa using hb
  have h1 := lin_mono_one (d := d) (q := 1) (m := 3 * a + e) (M := (5 * a - 4) / 2) hA hα hβ (by omega)
  have h2 := lin_mono_even (d := d) (k := 0) (q := 2) (m := 2 * a + e) (M := 3 * a - 3) hA hα hβ
    (by omega)
  have h3 := lin_mono_odd (d := d) (k := 0) (q := 3) (m := a + e) (M := (7 * a - 8) / 2) hA hα hβ hL
    (by omega)
  have g1 := half_bound (M := (5 * a - 4) / 2) (n := 5 * a - 3) (by omega) (by omega)
  have g3 := half_bound (M := (7 * a - 8) / 2) (n := 7 * a - 7) (by omega) (by omega)
  have g4 := half_bound (M := (7 * a - 8) / 2 + 1) (n := 7 * a - 5) (by omega) (by omega)
  rw [beta_zero] at h2 h3
  rw [zero_add, beta_one] at h3
  push_cast [Nat.cast_sub (show 3 ≤ 5 * a by omega), Nat.cast_sub (show 7 ≤ 7 * a by omega),
    Nat.cast_sub (show 5 ≤ 7 * a by omega), Nat.cast_sub (show 3 ≤ 3 * a by omega)]
    at h1 h2 h3 g1 g3 g4
  have heR : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have b1 : |(lin d (mono 1 1 (3 * a + e) a b) : ℝ)| ≤ 2 * a * (3 * a + 2) / (5 * a - 3) := by
    refine h1.trans ?_
    calc _ = ((3 * (a : ℝ) + (e + 1)) * a) * (1 / ((((5 * a - 4) / 2 : ℕ) : ℝ) + 1)) := by ring
      _ ≤ ((3 * a + 2) * a) * (2 / (5 * a - 3)) := by
        gcongr
        linarith
      _ = _ := by ring
  have b2 : |(lin d (mono 2 2 (2 * a + e) a b) : ℝ)| ≤ a ^ 2 / (3 * a - 2) := by
    refine h2.trans (le_of_eq ?_)
    rw [show (3 * a - 3 + 1 : ℝ) = 3 * a - 2 by ring]; ring
  have b3 : |(lin d (mono 3 3 (a + e) a b) : ℝ)| ≤
      a ^ 3 * ((4 * L / ((7 * a - 7) * (7 * a - 5)) + 2 / ((7 * a - 7) * L)) / 2) := by
    refine h3.trans ?_
    have p1 : (0 : ℝ) < 7 * a - 7 := by linarith
    have p2 : (0 : ℝ) < 7 * a - 5 := by linarith
    have g5 : 1 / (((((7 * a - 8) / 2 : ℕ) : ℝ) + 1) * ((((7 * a - 8) / 2 : ℕ) : ℝ) + 2)) ≤
        2 / (7 * a - 7) * (2 / (7 * a - 5)) := by
      rw [show ∀ x y : ℝ, 1 / (x * y) = 1 / x * (1 / y) from fun x y => by
        rw [one_div, mul_inv, one_div, one_div]]
      rw [show ((((7 * a - 8) / 2 : ℕ) : ℝ) + 1 + 1) = (((7 * a - 8) / 2 : ℕ) : ℝ) + 2 by ring] at g4
      gcongr
    calc _ ≤ (a : ℝ) ^ 3 * ((L * (2 / (7 * a - 7) * (2 / (7 * a - 5))) + 2 / (7 * a - 7) / L) / 2) := by
          gcongr
      _ = _ := by congr 2; field_simp; ring
  rw [main_expand, ← hd]
  simp only [lin_add, lin_sub, lin_C_mul, lin_main]
  push_cast
  rw [show ∀ h x y z w : ℝ, h - 4 * x + 6 * y - 4 * z + w - h - w = -(4 * x) + 6 * y + -(4 * z) by
    intros; ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc _ ≤ 4 * (2 * a * (3 * a + 2) / (5 * a - 3)) + 6 * ((a : ℝ) ^ 2 / (3 * a - 2)) + 4 * ((a : ℝ) ^ 3 *
        ((4 * L / ((7 * a - 7) * (7 * a - 5)) + 2 / ((7 * a - 7) * L)) / 2)) := by
        gcongr
    _ = _ := by ring

theorem wt_one (h : 2 ≤ d) : (wt d 1 : ℝ) = 1 / (d * (d - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [wt, show k + 2 - (1 + 1) = k by omega, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast
  rw [show (k + 2 - 1 : ℝ) = k + 1 by ring, Nat.factorial_one]
  field_simp; ring

theorem wt_two (h : 3 ≤ d) : (wt d 2 : ℝ) = 2 / (d * (d - 1) * (d - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [wt, show k + 3 - (2 + 1) = k by omega, Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1),
    Nat.factorial_succ k]
  push_cast
  rw [show (k + 3 - 1 : ℝ) = k + 2 by ring, show (k + 3 - 2 : ℝ) = k + 1 by ring, Nat.factorial_two]
  field_simp; ring

theorem wt_three (h : 4 ≤ d) : (wt d 3 : ℝ) = 6 / (d * (d - 1) * (d - 2) * (d - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [wt, show k + 4 - (3 + 1) = k by omega, Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2),
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast
  rw [show (k + 4 - 1 : ℝ) = k + 3 by ring, show (k + 4 - 2 : ℝ) = k + 2 by ring,
    show (k + 4 - 3 : ℝ) = k + 1 by ring, show Nat.factorial 3 = 6 from rfl]
  field_simp; ring

theorem lin_quartic (hd : 4 ≤ d) (he : e = 0 ∨ e = 1) :
    ∃ c3 c4 : ℝ, 0 ≤ c3 ∧ 0 ≤ c4 ∧ (b ≤ a → c3 ≤ 10 * a ^ 4 ∧ c4 ≤ 5 * a ^ 4) ∧
    (lin d (mono 4 4 e a b) : ℝ) = -(a : ℝ) ^ 4 * wt d 1 + c3 * wt d 2 - c4 * wt d 3 := by
  have h1 := lin_X_pow_even (d := d) (j := 1) (by omega)
  have h2 := lin_X_pow_even (d := d) (j := 2) (by omega)
  have h3 := lin_X_pow_even (d := d) (j := 3) (by omega)
  have o2 := lin_X_pow_odd d 2
  have o3 := lin_X_pow_odd d 3
  have o4 := lin_X_pow_odd d 4
  norm_num at h1 h2 h3 o2 o3 o4
  have mon : b ≤ a → (b : ℝ) ≤ a := fun h => by exact_mod_cast h
  rcases he with rfl | rfl
  · refine ⟨6 * a ^ 2 * b ^ 2, b ^ 4, by positivity, by positivity, fun h => ⟨?_, ?_⟩, ?_⟩
    · have := mon h
      calc 6 * (a : ℝ) ^ 2 * b ^ 2 ≤ 6 * a ^ 2 * a ^ 2 := by gcongr
        _ ≤ _ := by have : (0 : ℝ) ≤ a ^ 4 := by positivity
                    linarith
    · have := mon h
      calc (b : ℝ) ^ 4 ≤ a ^ 4 := by gcongr
        _ ≤ _ := by have : (0 : ℝ) ≤ a ^ 4 := by positivity
                    linarith
    · have : mono 4 4 0 a b = C ((a : ℚ) ^ 4) * X ^ 4 + C (4 * (a : ℚ) ^ 3 * b) * X ^ 5 +
          C (6 * (a : ℚ) ^ 2 * b ^ 2) * X ^ 6 + C (4 * (a : ℚ) * b ^ 3) * X ^ 7 +
          C ((b : ℚ) ^ 4) * X ^ 8 := by
        have h4 : (C 4 : ℚ[X]) = 4 := rfl
        have h6 : (C 6 : ℚ[X]) = 6 := rfl
        simp only [mono, map_mul, map_pow, h4, h6]; ring
      rw [this]
      simp only [lin_add, lin_C_mul, h1, h2, h3, o2, o3]
      push_cast; ring
  · refine ⟨6 * a ^ 2 * b ^ 2 + 4 * a ^ 3 * b, b ^ 4 + 4 * a * b ^ 3, by positivity, by positivity,
      fun h => ⟨?_, ?_⟩, ?_⟩
    · have := mon h
      calc 6 * (a : ℝ) ^ 2 * b ^ 2 + 4 * a ^ 3 * b ≤ 6 * a ^ 2 * a ^ 2 + 4 * a ^ 3 * a := by gcongr
        _ = _ := by ring
    · have := mon h
      calc (b : ℝ) ^ 4 + 4 * a * b ^ 3 ≤ a ^ 4 + 4 * a * a ^ 3 := by gcongr
        _ = _ := by ring
    · have : mono 4 4 1 a b = C ((a : ℚ) ^ 4) * X ^ 4 + C (4 * (a : ℚ) ^ 3 * b + a ^ 4) * X ^ 5 +
          C (6 * (a : ℚ) ^ 2 * b ^ 2 + 4 * a ^ 3 * b) * X ^ 6 +
          C (4 * (a : ℚ) * b ^ 3 + 6 * a ^ 2 * b ^ 2) * X ^ 7 +
          C ((b : ℚ) ^ 4 + 4 * a * b ^ 3) * X ^ 8 + C ((b : ℚ) ^ 4) * X ^ 9 := by
        have h4 : (C 4 : ℚ[X]) = 4 := rfl
        have h6 : (C 6 : ℚ[X]) = 6 := rfl
        simp only [mono, map_mul, map_pow, map_add, h4, h6]; ring
      rw [this]
      simp only [lin_add, lin_C_mul, h1, h2, h3, o2, o3, o4]
      push_cast; ring

end Main

section Hub

theorem hub_expand (b : ℕ) :
    X * ((1 + X : ℚ[X]) * ((1 + X) ^ b - C (b : ℚ) * X) ^ 4) =
      mono 1 0 (4 * b + 1) 0 0 - C (4 * b : ℚ) * mono 2 0 (3 * b + 1) 0 0 +
        C (6 * b ^ 2 : ℚ) * mono 3 0 (2 * b + 1) 0 0 - C (4 * b ^ 3 : ℚ) * mono 4 0 (b + 1) 0 0 +
        C (b ^ 4 : ℚ) * mono 5 0 1 0 0 := by
  have h4 : (C 4 : ℚ[X]) = 4 := rfl
  have h6 : (C 6 : ℚ[X]) = 6 := rfl
  simp only [mono, map_mul, map_pow, h4, h6]
  ring

theorem hub_error {b d : ℕ} (hb : 1 ≤ b) (hd : d = 4 * (b + 1)) {L : ℝ} (hL : 0 < L) :
    |(lin d (X * ((1 + X : ℚ[X]) * ((1 + X) ^ b - C (b : ℚ) * X) ^ 4)) : ℝ)| ≤
      4 + (L / 3 + b / L) + b / 3 + (L * b / 64 + b ^ 2 / (32 * L)) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hα : |((0 : ℚ) : ℝ)| ≤ 1 := by simp
  have h1 := lin_mono_one (d := d) (q := 0) (m := 4 * b + 1) (M := 2 * b + 3) zero_le_one hα hα
    (by omega)
  have h2 := lin_mono_even (d := d) (k := 0) (q := 0) (m := 3 * b + 1) (M := (5 * b + 5) / 2)
    zero_le_one hα hα (by omega)
  have h3 := lin_mono_odd (d := d) (k := 0) (q := 0) (m := 2 * b + 1) (M := 3 * b + 2) zero_le_one
    hα hα hL (by omega)
  have h4 := lin_mono_even (d := d) (k := 1) (q := 0) (m := b + 1) (M := (7 * b + 3) / 2)
    zero_le_one hα hα (by omega)
  have h5 := lin_mono_odd (d := d) (k := 1) (q := 0) (m := 1) (M := 4 * b + 1) zero_le_one
    hα hα hL (by omega)
  have g2 := half_bound (M := (5 * b + 5) / 2) (n := 5 * b + 6) (by omega) (by omega)
  have g4 := half_bound (M := (7 * b + 3) / 2) (n := 7 * b + 4) (by omega) (by omega)
  have g5 := half_bound (M := (7 * b + 3) / 2 + 1) (n := 7 * b + 6) (by omega) (by omega)
  norm_num [beta_zero, beta_one, beta_two] at h1 h2 h3 h4 h5
  push_cast at g2 g4 g5
  have b1 : |(lin d (mono 1 0 (4 * b + 1) 0 0) : ℝ)| ≤ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have b2 : 4 * (b : ℝ) * |(lin d (mono 2 0 (3 * b + 1) 0 0) : ℝ)| ≤ 2 := by
    rw [one_div] at g2
    calc _ ≤ 4 * (b : ℝ) * (2 / (5 * b + 6)) := by gcongr; exact h2.trans g2
      _ ≤ 2 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have b3 : 6 * (b : ℝ) ^ 2 * |(lin d (mono 3 0 (2 * b + 1) 0 0) : ℝ)| ≤ L / 3 + b / L := by
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 6 * (b : ℝ) ^ 2 * ((L * ((3 * (b : ℝ))⁻¹ * (3 * (b : ℝ))⁻¹) + (3 * (b : ℝ))⁻¹ / L) / 2) := by
        have : (3 * b : ℝ) ≤ 3 * b + 2 + 1 := by linarith
        have : (3 * b : ℝ) ≤ 3 * b + 2 + 2 := by linarith
        gcongr
      _ = _ := by field_simp; ring
  have b4 : 4 * (b : ℝ) ^ 3 * |(lin d (mono 4 0 (b + 1) 0 0) : ℝ)| ≤ b / 3 := by
    rw [one_div] at g4 g5
    rw [show ((((7 * b + 3) / 2 : ℕ) : ℝ) + 1 + 1) = (((7 * b + 3) / 2 : ℕ) : ℝ) + 2 by ring] at g5
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 4 * (b : ℝ) ^ 3 * (2 / (7 * b + 6) * (2 / (7 * b + 4))) := by gcongr
      _ ≤ 4 * (b : ℝ) ^ 3 * (2 / (7 * (b : ℝ)) * (2 / (7 * (b : ℝ)))) := by
        gcongr <;> linarith
      _ = 16 / 49 * b := by field_simp; ring
      _ ≤ _ := by linarith
  have b5 : (b : ℝ) ^ 4 * |(lin d (mono 5 0 1 0 0) : ℝ)| ≤ L * b / 64 + b ^ 2 / (32 * L) := by
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ (b : ℝ) ^ 4 * ((L * (2 / (4 * b * (4 * b) * (4 * b))) +
          ((4 * (b : ℝ))⁻¹ * (4 * (b : ℝ))⁻¹) / L) / 2) := by
        have : (4 * b : ℝ) ≤ 4 * b + 1 + 1 := by linarith
        have : (4 * b : ℝ) ≤ 4 * b + 1 + 2 := by linarith
        have : (4 * b : ℝ) ≤ 4 * b + 1 + 3 := by linarith
        gcongr
      _ = _ := by field_simp; ring
  rw [hub_expand]
  simp only [lin_add, lin_sub, lin_C_mul]
  push_cast
  have tri : ∀ x y z w v : ℝ, |x - y + z - w + v| ≤ |x| + |y| + |z| + |w| + |v| := by
    intro x y z w v
    have := abs_add_le (x - y + z - w) v
    have := abs_sub (x - y + z) w
    have := abs_add_le (x - y) z
    have := abs_sub x y
    linarith
  refine (tri _ _ _ _ _).trans ?_
  rw [abs_mul (4 * (b : ℝ)), abs_mul (6 * (b : ℝ) ^ 2), abs_mul (4 * (b : ℝ) ^ 3),
    abs_mul ((b : ℝ) ^ 4), abs_of_nonneg (by positivity : 0 ≤ 4 * (b : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 6 * (b : ℝ) ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ 4 * (b : ℝ) ^ 3), abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) ^ 4)]
  linarith

end Hub

end EdgePolytopeEhrhart
