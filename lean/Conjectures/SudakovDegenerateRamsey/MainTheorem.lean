import Conjectures.SudakovDegenerateRamsey.CoreCase
import Conjectures.SudakovDegenerateRamsey.Logarithm

/-!
# The subquadratic exponent

If all degrees are at most `2^(300R)` with `R` of order `d²`, the bound (B) applies. Otherwise the
core argument applies. Both give the exponent `O(d^(3/2) log²(2d))`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

noncomputable section

variable {W : Type*} [Fintype W]

lemma pow_four_le {h : ℕ} (hh : 1 ≤ h) : h ^ 4 ≤ 50 * 2 ^ (h - 1) := by
  by_cases h6 : h < 6
  · obtain rfl | rfl | rfl | rfl | rfl : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
    all_goals norm_num
  · induction h, (not_lt.mp h6) using Nat.le_induction with
    | base => norm_num
    | succ h h6 ih =>
      have ih := ih (by omega) (by omega)
      have h1 : 6 * (h + 1) ≤ 7 * h := by omega
      have h2 := Nat.pow_le_pow_left h1 4
      rw [mul_pow, mul_pow] at h2
      have h3 : 2 ^ (h + 1 - 1) = 2 * 2 ^ (h - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h3]
      omega

/-- The parameters for the core argument, with exponent `200 t h`. -/
lemma exists_paramsC {d h τ : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hdh : d + 1 ≤ 2 ^ h)
    (h4 : h ^ 4 ≤ 50 * d) (hτ1 : 10 ^ 32 * d ^ 3 ≤ τ ^ 2) (hτ2 : τ ^ 2 ≤ 4 * 10 ^ 32 * d ^ 3) :
    ∃ g b Y k, ParamsC d h (h * τ) g b Y k (10 ^ 20 * d ^ 2) := by
  have hh4 : h ≤ 50 * d := (Nat.le_self_pow (by norm_num) h).trans h4
  have hτd : 10 ^ 16 * d ≤ τ := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).mp ?_
    calc (10 ^ 16 * d) ^ 2 = 10 ^ 32 * d ^ 2 := by ring
      _ ≤ 10 ^ 32 * d ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by norm_num))
      _ ≤ _ := hτ1
  have hth : h * τ * h ≤ 5 * 10 ^ 17 * d ^ 2 := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).mp ?_
    calc (h * τ * h) ^ 2 = h ^ 4 * τ ^ 2 := by ring
      _ ≤ 50 * d * (4 * 10 ^ 32 * d ^ 3) := Nat.mul_le_mul h4 hτ2
      _ = 200 * 10 ^ 32 * d ^ 4 := by ring
      _ ≤ 25 * 10 ^ 34 * d ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  set t := h * τ with ht
  have htτ : τ ≤ t := Nat.le_mul_of_pos_left _ hh
  have ht1 : 1 ≤ t := by omega
  have hht : t ≤ t * h := Nat.le_mul_of_pos_right _ hh
  set R := 10 ^ 20 * d ^ 2 with hR
  set Y := 15000 * (d * R) with hY
  set g := 10 ^ 5 * h with hg
  have hgt : 0 < g * t := by positivity
  have hL : groupLoss t h ≤ 46 * (t * h) := groupLoss_le ht1 hh
  have hb1 : Y ≤ t * (Y / t + 1) := (Nat.lt_mul_div_succ Y ht1).le
  have hb2 : t * (Y / t) ≤ Y := Nat.mul_div_le Y t
  have hk1 : 300 * R ≤ g * t * (300 * R / (g * t) + 1) := (Nat.lt_mul_div_succ _ hgt).le
  have hk2 : g * t * (300 * R / (g * t)) ≤ 300 * R := Nat.mul_div_le _ _
  have hYτ : 3 * 10 ^ 6 * Y ≤ τ ^ 2 := by
    calc 3 * 10 ^ 6 * Y = 45 * 10 ^ 29 * d ^ 3 := by rw [hY, hR]; ring
      _ ≤ 10 ^ 32 * d ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := hτ1
  refine ⟨g, Y / t + 1, Y, 300 * R / (g * t) + 1, ⟨⟨hd, hdh, ht1, by omega, Nat.succ_pos _, ?_, ?_⟩,
    hh, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩⟩
  · generalize Y / t = q at hb2 ⊢
    have h1 : 3 * 10 ^ 6 * h ^ 2 * q ≤ t := by
      refine Nat.le_of_mul_le_mul_left
        (?_ : t * (3 * 10 ^ 6 * h ^ 2 * q) ≤ t * t) ht1
      calc t * (3 * 10 ^ 6 * h ^ 2 * q) = 3 * 10 ^ 6 * h ^ 2 * (t * q) := by ring
        _ ≤ 3 * 10 ^ 6 * h ^ 2 * Y := Nat.mul_le_mul_left _ hb2
        _ = h ^ 2 * (3 * 10 ^ 6 * Y) := by ring
        _ ≤ h ^ 2 * τ ^ 2 := Nat.mul_le_mul_left _ hYτ
        _ = t * t := by rw [ht]; ring
    have h2 : 10 ^ 7 * h ^ 2 ≤ t := by
      calc 10 ^ 7 * h ^ 2 = h * (10 ^ 7 * h) := by ring
        _ ≤ h * τ := Nat.mul_le_mul_left _ (by omega)
    have h3 : h ≤ h ^ 2 := Nat.le_self_pow (by norm_num) h
    calc g * (15 * h * (q + 1) + 2) = (3 * 10 ^ 6 * h ^ 2 * q) / 2 +
          (15 * 10 ^ 5 * h ^ 2 + 2 * 10 ^ 5 * h) := by
          rw [show 3 * 10 ^ 6 * h ^ 2 * q = 15 * 10 ^ 5 * h ^ 2 * q * 2 by ring,
            Nat.mul_div_cancel _ (by norm_num), hg]; ring
      _ ≤ t := by omega
  · generalize Y / t = q at hb1 ⊢
    have h1 : 15 * h * (q + 1) + h + 6 ≤ t * (q + 1) := by
      have h2 : 15 * h + h + 6 ≤ t := by omega
      calc _ ≤ (15 * h + h + 6) * (q + 1) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    calc Y + 15 * h * (q + 1) + h + 6 ≤ t * (q + 1) + t * (q + 1) := by omega
      _ = _ := by ring
  · exact (show 32 * d ≤ t by omega).trans Nat.lt_two_pow_self.le
  · calc (15 * h + 1) * d ≤ 16 * h * d := Nat.mul_le_mul_right _ (by omega)
      _ = h * (16 * d) := by ring
      _ ≤ h * τ := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 * t := by omega
  · calc 2 * groupLoss t h ≤ 92 * h * t := by linarith
      _ ≤ g * t := Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by norm_num)
  · generalize 300 * R / (g * t) = k at hk2 ⊢
    have h1 : 10 ^ 5 * (t * h * k) ≤ 300 * R := by
      calc 10 ^ 5 * (t * h * k) = g * t * k := by rw [hg]; ring
        _ ≤ _ := hk2
    have h2 : groupLoss t h * (k + 1) ≤ 46 * (t * h) * (k + 1) := Nat.mul_le_mul_right _ hL
    have h3 : 46 * (t * h) * (k + 1) = 46 * (t * h * k) + 46 * (t * h) := by ring
    have h5 : 200 * (t * h) ≤ R := by
      calc 200 * (t * h) ≤ 200 * (5 * 10 ^ 17 * d ^ 2) := Nat.mul_le_mul_left _ hth
        _ = _ := by rw [hR]; ring
    omega
  · rw [mul_comm (_ + 1)]; exact hk1

/-- The main theorem with an integer exponent. -/
theorem ramsey_le_subquadratic_nat {H : SimpleGraph W} {d h τ : ℕ} (hH : DegenerateLE H d)
    (hn : 1 ≤ Fintype.card W) (hd : 1 ≤ d) (hh : 1 ≤ h) (hdh : d + 1 ≤ 2 ^ h)
    (h4 : h ^ 4 ≤ 50 * d) (hτ1 : 10 ^ 32 * d ^ 3 ≤ τ ^ 2) (hτ2 : τ ^ 2 ≤ 4 * 10 ^ 32 * d ^ 3) :
    ramsey H ≤ Fintype.card W * 2 ^ (20000 * (h * τ) * h) := by
  by_cases hhigh : ∃ v, 2 ^ (300 * (10 ^ 20 * d ^ 2)) < #(nb H v univ)
  · obtain ⟨g, b, Y, k, hp⟩ := exists_paramsC hd hh hdh h4 hτ1 hτ2
    refine (ramsey_le (N := Fintype.card W * 2 ^ (200 * (h * τ) * h)) fun G => embeds_core hH hp hhigh G (by simp)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))))
  · push Not at hhigh
    refine (ramsey_le_of_degree (X := 300 * (10 ^ 20 * d ^ 2)) (t := 100 * (h * τ)) hH hhigh hd hh
      hdh hn ?_ ?_).trans (le_of_eq ?_)
    · have h1 : 10 ^ 4 * d * h ^ 2 ≤ τ := by
        refine (Nat.pow_le_pow_iff_left two_ne_zero).mp ?_
        calc (10 ^ 4 * d * h ^ 2) ^ 2 = 10 ^ 8 * d ^ 2 * h ^ 4 := by ring
          _ ≤ 10 ^ 8 * d ^ 2 * (50 * d) := Nat.mul_le_mul_left _ h4
          _ = 50 * 10 ^ 8 * d ^ 3 := by ring
          _ ≤ 10 ^ 32 * d ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ _ := hτ1
      calc 10 ^ 6 * (d * h ^ 3) = 100 * (h * (10 ^ 4 * d * h ^ 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    · calc 10 ^ 12 * (h ^ 2 * (d * (300 * (10 ^ 20 * d ^ 2)))) =
            3 * 10 ^ 34 * d ^ 3 * h ^ 2 := by ring
        _ ≤ 10 ^ 36 * d ^ 3 * h ^ 2 := by gcongr; norm_num
        _ = 10 ^ 4 * h ^ 2 * (10 ^ 32 * d ^ 3) := by ring
        _ ≤ 10 ^ 4 * h ^ 2 * τ ^ 2 := Nat.mul_le_mul_left _ hτ1
        _ = _ := by ring
    · congr 2; ring

/-- **The main theorem**, explicit form. For `d ≥ 1` and a nonempty `d`-degenerate graph on `n`
vertices, with `h = ⌈log₂ (d + 1)⌉`, the Ramsey number is at most `n 2^(4·10²⁰ d^(3/2) h²)`. -/
theorem ramsey_le_subquadratic_clog [Nonempty W] {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d)
    (hH : DegenerateLE H d) :
    (ramsey H : ℝ) ≤ Fintype.card W *
      (2 : ℝ) ^ (4 * 10 ^ 20 * ((d : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (d + 1) : ℝ) ^ 2)) := by
  set h := Nat.clog 2 (d + 1)
  have hh : 1 ≤ h := clog_pos_of_pos hd
  have h4 : h ^ 4 ≤ 50 * d := by
    refine (pow_four_le hh).trans (Nat.mul_le_mul_left _ ?_)
    have h1 : 2 ^ (h - 1) < d + 1 := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    omega
  have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  set s := Nat.sqrt (10 ^ 32 * d ^ 3)
  have hs1 : s ^ 2 ≤ 10 ^ 32 * d ^ 3 := Nat.sqrt_le' _
  have hs2 : 10 ^ 32 * d ^ 3 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hs3 : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    rw [this] at hs2; omega
  have hτ2 : (s + 1) ^ 2 ≤ 4 * 10 ^ 32 * d ^ 3 := by nlinarith
  refine cast_le_rpow (ramsey_le_subquadratic_nat hH Fintype.card_pos hd hh
    (Nat.le_pow_clog (by norm_num) _) h4 hs2.le hτ2) ?_
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h5 : ((s + 1 : ℕ) : ℝ) ≤ 2 * 10 ^ 16 * (d : ℝ) ^ (3 / 2 : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h6 : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0, ← Real.rpow_natCast]; norm_num
    rw [mul_pow, h6]
    calc ((s + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * 10 ^ 32 * (d : ℝ) ^ 3 := by exact_mod_cast hτ2
      _ = _ := by ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  calc ((20000 : ℕ) : ℝ) * (h * (s + 1 : ℕ)) * h ≤
        20000 * (h * (2 * 10 ^ 16 * (d : ℝ) ^ (3 / 2 : ℝ))) * h := by push_cast at h5 ⊢; gcongr
    _ = _ := by ring

/-- **The main theorem.** For `d ≥ 1` and a nonempty `d`-degenerate graph on `n` vertices, the Ramsey
number is at most `n 2^(1.6·10²¹ d^(3/2) (log₂ (2d))²)`. -/
theorem ramsey_le_subquadratic [Nonempty W] {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d)
    (hH : DegenerateLE H d) :
    (ramsey H : ℝ) ≤ Fintype.card W *
      (2 : ℝ) ^ (16 * 10 ^ 20 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.logb 2 (2 * d) ^ 2)) := by
  refine (ramsey_le_subquadratic_clog hd hH).trans ?_
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ Real.logb 2 (2 * d) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; linarith
  have h2 : (Nat.clog 2 (d + 1) : ℝ) ≤ 2 * Real.logb 2 (2 * d) := by
    linarith [clog_le_one_add hd]
  have h3 : 4 * 10 ^ 20 * ((d : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (d + 1) : ℝ) ^ 2) ≤
      16 * 10 ^ 20 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.logb 2 (2 * d) ^ 2) := by
    calc _ ≤ 4 * 10 ^ 20 * ((d : ℝ) ^ (3 / 2 : ℝ) * (2 * Real.logb 2 (2 * d)) ^ 2) := by gcongr
      _ = _ := by ring
  gcongr
  norm_num

/-- **The main theorem**, with one absolute constant. There is a constant `C` such that for every
positive integer `d` every `d`-degenerate graph `H` on `n ≥ 1` vertices satisfies
`r(H, H) ≤ n 2^(C d^(3/2) (log₂ (2d))²)`. -/
theorem exists_subquadratic_bound : ∃ C : ℝ, 0 < C ∧ ∀ (W : Type*) [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (d : ℕ), 1 ≤ d → DegenerateLE H d →
    (ramsey H : ℝ) ≤ Fintype.card W *
      (2 : ℝ) ^ (C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.logb 2 (2 * d) ^ 2)) :=
  ⟨16 * 10 ^ 20, by norm_num, fun _ _ _ _ _ hd hH => ramsey_le_subquadratic hd hH⟩

end

end SudakovDegenerateRamsey
