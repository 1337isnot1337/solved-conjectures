import Conjectures.EdgePolytopeEhrhart.Tail
import Conjectures.EdgePolytopeEhrhart.RangeDisjoint
import Conjectures.EdgePolytopeEhrhart.RangeHub

/-!
# The sign and the growth of the linear coefficient

The parameters below `320` are settled by the verified kernel checker; the remaining ones by the
integral bounds of `Tail`.
-/

namespace EdgePolytopeEhrhart

open Polynomial

theorem harmonic_le_line {n : ℕ} (hn : 0 < n) : (harmonic n : ℝ) ≤ 6.94 + n / 1024 := by
  have h1 := harmonic_le_one_add_log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 1024 by positivity)
  rw [Real.log_div hn'.ne' (by norm_num), show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  norm_num at h2 ⊢
  linarith

theorem harmonic_le_self' (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    have : ((n + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ n := by positivity
                                                            linarith)
    push_cast
    linarith

variable {a b e d : ℕ}

theorem quartic_upper (ha : 4 ≤ a) (hb : b ≤ a) (he : e ≤ 1) (hd : d + 1 = 4 * a + e) :
    (lin d (mono 4 4 e a b) : ℝ) ≤ -(a : ℝ) ^ 2 / 16 +
      20 * a ^ 4 / ((4 * a - 1) * (4 * a - 2) * (4 * a - 3)) := by
  obtain ⟨c3, c4, h3, h4, h5, h⟩ := lin_quartic (a := a) (b := b) (d := d) (e := e) (by omega)
    (by omega)
  obtain ⟨h5, h6⟩ := h5 hb
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hdR : (d : ℝ) + 1 = 4 * a + e := by exact_mod_cast hd
  have heR : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have heR0 : (0 : ℝ) ≤ e := by positivity
  have hw : (0 : ℝ) ≤ wt d 3 := by unfold wt; positivity
  rw [h, wt_one (by omega), wt_two (by omega)]
  have p0 : 0 < 4 * (a : ℝ) - 3 := by linarith
  have p1 : 0 < 4 * (a : ℝ) - 2 := by linarith
  have p2 : 0 < 4 * (a : ℝ) - 1 := by linarith
  have e1 : (a : ℝ) ^ 2 / 16 ≤ a ^ 4 * (1 / (d * (d - 1))) := by
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by apply mul_pos <;> linarith)]
    have : (d : ℝ) * (d - 1) ≤ 4 * a * (4 * a) := by gcongr <;> linarith
    calc (a : ℝ) ^ 2 * (d * (d - 1)) ≤ a ^ 2 * (4 * a * (4 * a)) := by gcongr
      _ = _ := by ring
  have e2 : c3 * (2 / (d * (d - 1) * (d - 2))) ≤
      20 * a ^ 4 / ((4 * a - 1) * (4 * a - 2) * (4 * a - 3)) := by
    calc c3 * (2 / (d * (d - 1) * (d - 2))) ≤
        10 * a ^ 4 * (2 / ((4 * a - 1) * (4 * a - 1 - 1) * (4 * a - 1 - 2))) := by
          have p3 : 0 < 4 * (a : ℝ) - 1 - 1 := by linarith
          have p4 : 0 < 4 * (a : ℝ) - 1 - 2 := by linarith
          have p5 : 4 * (a : ℝ) - 1 ≤ d := by linarith
          have q1 : 0 < (d : ℝ) - 2 := by linarith
          have q2 : 0 < (d : ℝ) - 1 := by linarith
          have q3 : 0 < (d : ℝ) := by linarith
          gcongr
      _ = _ := by
          rw [show 4 * (a : ℝ) - 1 - 1 = 4 * a - 2 by ring,
            show 4 * (a : ℝ) - 1 - 2 = 4 * a - 3 by ring]
          ring
  have e3 := mul_nonneg h4 hw
  linarith

/-- The main part of the linear coefficient for large cliques. -/
theorem main_upper (ha : 320 ≤ a) (hb : b ≤ a) (he : e ≤ 1) (hd : d + 1 = 4 * a + e) :
    (harmonic d : ℝ) +
      lin d ((1 + X) ^ e * ((1 + X) ^ a - X * (C (a : ℚ) + C (b : ℚ) * X)) ^ 4) ≤
      14 + 12.42 * a - 0.04458 * (a : ℝ) ^ 2 := by
  have h1 := (abs_le.1 (main_error (by omega) hb he hd (L := 32) (by norm_num))).2
  have h2 := quartic_upper (by omega) hb he hd
  have h3 := harmonic_le_line (n := d) (by omega)
  have haR : (320 : ℝ) ≤ a := by exact_mod_cast ha
  have hdR : (d : ℝ) ≤ 4 * a := by
    have : d ≤ 4 * a := by omega
    exact_mod_cast this
  have b1 : 8 * (a : ℝ) * (3 * a + 2) / (5 * a - 3) ≤ 4.82 * a := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have b2 : 6 * (a : ℝ) ^ 2 / (3 * a - 2) ≤ 2.01 * a := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have b3 : 2 * (a : ℝ) ^ 3 * (4 * 32 / ((7 * a - 7) * (7 * a - 5)) + 2 / ((7 * a - 7) * 32)) ≤
      5.26 * a + 0.01792 * a ^ 2 := by
    have p1 : 0 < 7 * (a : ℝ) - 7 := by linarith
    have p2 : 0 < 7 * (a : ℝ) - 5 := by linarith
    have c1 : 256 * (a : ℝ) ^ 3 / ((7 * a - 7) * (7 * a - 5)) ≤ 5.26 * a := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ (a : ℝ) * (1.74 * a ^ 2 - 441.84 * a + 184.1) := by
        apply mul_nonneg (by linarith); nlinarith
      nlinarith
    have c2 : (a : ℝ) ^ 3 / (8 * (7 * a - 7)) ≤ 0.01792 * a ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ (a : ℝ) ^ 2 * (0.00352 * a - 1.00352) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
    calc _ = 256 * (a : ℝ) ^ 3 / ((7 * a - 7) * (7 * a - 5)) + a ^ 3 / (8 * (7 * a - 7)) := by
          field_simp; ring
      _ ≤ _ := add_le_add c1 c2
  have b4 : 20 * (a : ℝ) ^ 4 / ((4 * a - 1) * (4 * a - 2) * (4 * a - 3)) ≤ 0.32 * a := by
    have p0 : 0 < 4 * (a : ℝ) - 3 := by linarith
    have p1 : 0 < 4 * (a : ℝ) - 2 := by linarith
    have p2 : 0 < 4 * (a : ℝ) - 1 := by linarith
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (a : ℝ) * (0.48 * a ^ 3 - 30.72 * a ^ 2 + 14.08 * a - 1.92) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ (a : ℝ) ^ 2 * (0.48 * a - 30.72) := by apply mul_nonneg <;> nlinarith
      nlinarith
    nlinarith
  norm_num at h1 b1 b2 b3 b4 h3 ⊢
  linarith

theorem numD_const (a : ℕ) : (numD fun _ : Fin 4 => a) =
    (1 + X) ^ 0 * ((1 + X) ^ a - X * (C (a : ℚ) + C (a : ℚ) * X)) ^ 4 := by
  simp [numD]

theorem numC_const (a : ℕ) : (numC fun _ : Fin 4 => a) =
    (1 + X) ^ 1 * ((1 + X) ^ a - X * (C (a : ℚ) + C ((a - 1 : ℕ) : ℚ) * X)) ^ 4 -
      X * ((1 + X) * ((1 + X) ^ (a - 1) - C ((a - 1 : ℕ) : ℚ) * X) ^ 4) := by
  simp only [numC, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem checkD_all {a : ℕ} (h1 : 14 ≤ a) (h2 : a < 320) : checkD a = true := by
  by_cases h120 : a < 120
  · exact checkRange_spec checkD_14 a (by omega) (by omega)
  by_cases h170 : a < 170
  · exact checkRange_spec checkD_120 a (by omega) (by omega)
  by_cases h205 : a < 205
  · exact checkRange_spec checkD_170 a (by omega) (by omega)
  by_cases h235 : a < 235
  · exact checkRange_spec checkD_205 a (by omega) (by omega)
  by_cases h260 : a < 260
  · exact checkRange_spec checkD_235 a (by omega) (by omega)
  by_cases h280 : a < 280
  · exact checkRange_spec checkD_260 a (by omega) (by omega)
  by_cases h300 : a < 300
  · exact checkRange_spec checkD_280 a (by omega) (by omega)
  exact checkRange_spec checkD_300 a (by omega) (by omega)

theorem checkC_all {a : ℕ} (h1 : 15 ≤ a) (h2 : a < 320) : checkC a = true := by
  by_cases h120 : a < 120
  · exact checkRange_spec checkC_15 a (by omega) (by omega)
  by_cases h170 : a < 170
  · exact checkRange_spec checkC_120 a (by omega) (by omega)
  by_cases h205 : a < 205
  · exact checkRange_spec checkC_170 a (by omega) (by omega)
  by_cases h235 : a < 235
  · exact checkRange_spec checkC_205 a (by omega) (by omega)
  by_cases h260 : a < 260
  · exact checkRange_spec checkC_235 a (by omega) (by omega)
  by_cases h280 : a < 280
  · exact checkRange_spec checkC_260 a (by omega) (by omega)
  by_cases h300 : a < 300
  · exact checkRange_spec checkC_280 a (by omega) (by omega)
  exact checkRange_spec checkC_300 a (by omega) (by omega)

/-- The linear coefficient for `4K_a` is negative for every `a ≥ 14`. -/
theorem linear_neg_disjoint (ha : 14 ≤ a) :
    harmonic (4 * a - 1) + lin (4 * a - 1) (numD fun _ : Fin 4 => a) < 0 := by
  by_cases h : a < 320
  · exact neg_of_checkD (by omega) (checkD_all ha h)
  · have h1 := main_upper (a := a) (b := a) (e := 0) (d := 4 * a - 1) (by omega) le_rfl
      (by omega) (by omega)
    have haR : (320 : ℝ) ≤ a := by exact_mod_cast not_lt.1 h
    rw [← numD_const] at h1
    have : (harmonic (4 * a - 1) : ℝ) + lin (4 * a - 1) (numD fun _ : Fin 4 => a) < 0 := by
      norm_num at h1 ⊢; nlinarith
    exact_mod_cast this

/-- The linear coefficient for the balanced hub graph is negative for every `a ≥ 15`. -/
theorem linear_neg_hub (ha : 15 ≤ a) :
    harmonic (4 * a) + lin (4 * a) (numC fun _ : Fin 4 => a) < 0 := by
  by_cases h : a < 320
  · exact neg_of_checkC (by omega) (checkC_all ha h)
  · have h1 := main_upper (a := a) (b := a - 1) (e := 1) (d := 4 * a) (by omega) (by omega)
      le_rfl rfl
    have h2 := (abs_le.1 (hub_error (b := a - 1) (d := 4 * a) (by omega) (by omega) (L := 32)
      (by norm_num))).1
    have haR : (320 : ℝ) ≤ a := by exact_mod_cast not_lt.1 h
    rw [numC_const, lin_sub]
    push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at h1 h2
    have : (harmonic (4 * a) : ℝ) + (lin (4 * a) ((1 + X) ^ 1 * ((1 + X) ^ a -
        X * (C (a : ℚ) + C ((a - 1 : ℕ) : ℚ) * X)) ^ 4) - lin (4 * a)
        (X * ((1 + X) * ((1 + X) ^ (a - 1) - C ((a - 1 : ℕ) : ℚ) * X) ^ 4)) : ℝ) < 0 := by
      push_cast [Nat.cast_sub (show 1 ≤ a by omega)]
      norm_num at h1 h2 ⊢; nlinarith
    exact_mod_cast this

/-- A two-sided estimate of the main part, with a free parameter. -/
theorem main_abs (ha : 8 ≤ a) (hb : b ≤ a) (he : e ≤ 1) (hd : d + 1 = 4 * a + e) {L : ℝ}
    (hL : 1 ≤ L) :
    |(harmonic d : ℝ) +
      lin d ((1 + X) ^ e * ((1 + X) ^ a - X * (C (a : ℚ) + C (b : ℚ) * X)) ^ 4) +
      (a : ℝ) ^ 2 / 16| ≤ 30 * (L * a) + a ^ 2 / L := by
  have h1 := main_error (by omega) hb he hd (L := L) (by linarith)
  obtain ⟨c3, c4, h3, h4, h5, h⟩ := lin_quartic (a := a) (b := b) (d := d) (e := e) (by omega)
    (by omega)
  obtain ⟨h5, h6⟩ := h5 hb
  have haR : (8 : ℝ) ≤ a := by exact_mod_cast ha
  have hdR : (d : ℝ) + 1 = 4 * a + e := by exact_mod_cast hd
  have heR : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have heR0 : (0 : ℝ) ≤ e := by positivity
  have hh := harmonic_le_self' d
  have hh0 : (0 : ℝ) ≤ harmonic d := by
    rw [harmonic]; push_cast; positivity
  have hLa : (a : ℝ) ≤ L * a := by nlinarith
  have p1 : 0 < 7 * (a : ℝ) - 7 := by linarith
  have p2 : 0 < 7 * (a : ℝ) - 5 := by linarith
  have b1 : 8 * (a : ℝ) * (3 * a + 2) / (5 * a - 3) ≤ 8 * a := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have b2 : 6 * (a : ℝ) ^ 2 / (3 * a - 2) ≤ 3 * a := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have b3 : 2 * (a : ℝ) ^ 3 * (4 * L / ((7 * a - 7) * (7 * a - 5)) + 2 / ((7 * a - 7) * L)) ≤
      L * a / 2 + a ^ 2 / L := by
    calc _ ≤ 2 * (a : ℝ) ^ 3 * (4 * L / (4 * a * (4 * a)) + 2 / (4 * a * L)) := by
          gcongr <;> linarith
      _ = _ := by field_simp; ring
  rw [wt_one (by omega), wt_two (by omega), wt_three (by omega)] at h
  have q0 : 0 < (d : ℝ) - 3 := by linarith
  have q1 : 0 < (d : ℝ) - 2 := by linarith
  have q2 : 0 < (d : ℝ) - 1 := by linarith
  have q3 : 0 < (d : ℝ) := by linarith
  have b4 : c3 * (2 / (d * (d - 1) * (d - 2))) ≤ 3 * a := by
    calc c3 * (2 / (d * (d - 1) * (d - 2))) ≤ 10 * a ^ 4 * (2 / (2 * a * (2 * a) * (2 * a))) := by
          gcongr <;> linarith
      _ = 2.5 * a := by field_simp; norm_num
      _ ≤ _ := by linarith
  have b5 : c4 * (6 / (d * (d - 1) * (d - 2) * (d - 3))) ≤ a := by
    calc c4 * (6 / (d * (d - 1) * (d - 2) * (d - 3))) ≤
        5 * a ^ 4 * (6 / (2 * a * (2 * a) * (2 * a) * (2 * a))) := by
          gcongr <;> linarith
      _ = 30 / 16 := by field_simp; norm_num
      _ ≤ _ := by linarith
  have b6 : 0 ≤ c3 * (2 / (d * (d - 1) * (d - 2))) := by positivity
  have b7 : 0 ≤ c4 * (6 / (d * (d - 1) * (d - 2) * (d - 3))) := by positivity
  have b8 : (a : ℝ) ^ 2 / 16 ≤ a ^ 4 * (1 / (d * (d - 1))) := by
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (d : ℝ) * (d - 1) ≤ 4 * a * (4 * a) := by gcongr <;> linarith
    calc (a : ℝ) ^ 2 * (d * (d - 1)) ≤ a ^ 2 * (4 * a * (4 * a)) := by gcongr
      _ = _ := by ring
  have b9 : (a : ℝ) ^ 4 * (1 / (d * (d - 1))) ≤ a ^ 2 / 16 + a := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : (4 * a - 1) * (4 * a - 2) ≤ (d : ℝ) * (d - 1) := by
      apply mul_le_mul <;> linarith
    calc (a : ℝ) ^ 4 ≤ (a ^ 2 / 16 + a) * ((4 * a - 1) * (4 * a - 2)) := by
          have : 0 ≤ (a : ℝ) * (15.25 * a ^ 2 - 11.875 * a + 2) := by
            apply mul_nonneg (by linarith); nlinarith
          nlinarith
      _ ≤ _ := by gcongr
  rw [h] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem growth_disjoint (ha : 8 ≤ a) :
    |(harmonic (4 * a - 1) : ℝ) + lin (4 * a - 1) (numD fun _ : Fin 4 => a) + (a : ℝ) ^ 2 / 16| ≤
      40 * (a * √a) := by
  have haR : (8 : ℝ) ≤ a := by exact_mod_cast ha
  have hs : 1 ≤ √(a : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have h := main_abs (a := a) (b := a) (e := 0) (d := 4 * a - 1) ha le_rfl (by omega) (by omega) hs
  rw [← numD_const] at h
  have hq : (a : ℝ) ^ 2 / √a = a * √a := by
    rw [div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
  rw [hq] at h
  have : 0 ≤ (a : ℝ) * √a := by positivity
  linarith

theorem growth_hub (ha : 8 ≤ a) :
    |(harmonic (4 * a) : ℝ) + lin (4 * a) (numC fun _ : Fin 4 => a) + (a : ℝ) ^ 2 / 16| ≤
      40 * (a * √a) := by
  have haR : (8 : ℝ) ≤ a := by exact_mod_cast ha
  have hs : 1 ≤ √(a : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have h := main_abs (a := a) (b := a - 1) (e := 1) (d := 4 * a) ha (by omega) le_rfl rfl hs
  have h2 := hub_error (b := a - 1) (d := 4 * a) (by omega) (by omega) (L := √a) (by positivity)
  have hq : (a : ℝ) ^ 2 / √a = a * √a := by
    rw [div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
  have hb : ((a - 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
  have hsa : √(a : ℝ) ≤ a * √a := by nlinarith
  have haa : (a : ℝ) ≤ a * √a := by nlinarith
  have h3 : 4 + (√a / 3 + ((a - 1 : ℕ) : ℝ) / √a) + ((a - 1 : ℕ) : ℝ) / 3 +
      (√a * ((a - 1 : ℕ) : ℝ) / 64 + ((a - 1 : ℕ) : ℝ) ^ 2 / (32 * √a)) ≤ 4 * (a * √a) := by
    have c1 : ((a - 1 : ℕ) : ℝ) / √a ≤ a := (div_le_self (by positivity) hs).trans hb
    have c2 : √a * ((a - 1 : ℕ) : ℝ) ≤ a * √a := by rw [mul_comm]; gcongr
    have c3 : ((a - 1 : ℕ) : ℝ) ^ 2 / (32 * √a) ≤ a * √a / 32 := by
      calc _ ≤ (a : ℝ) ^ 2 / (32 * √a) := by gcongr
        _ = (a : ℝ) ^ 2 / √a / 32 := by ring
        _ = _ := by rw [hq]
    linarith
  rw [numC_const, lin_sub]
  push_cast
  rw [hq] at h
  rw [abs_le] at h h2 ⊢
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

end EdgePolytopeEhrhart
