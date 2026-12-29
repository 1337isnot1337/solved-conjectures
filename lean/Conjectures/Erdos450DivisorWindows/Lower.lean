import Conjectures.Erdos450DivisorWindows.Scale
import Conjectures.Erdos450DivisorWindows.LocalBound

/-!
# The lower bound of (1) at the origin

`lower_bound`: from Ford's Corollary 2 with `x = y` and `y = n`, the open window `(0, y)`
has density at least `c F(H)` once `log H ≥ ℓ₁`.  Integers `m ≤ y` with a divisor in
`(n, 2n]` but none in `(n, 2n)` are multiples of `2n`, and `m = y` is removed as well; both
losses are `O(y/H)`, which is absorbed for large `H`.  The scale `H + 3` in Ford's statement
is compared with `H` by `log(H+3) ≤ 2 log H` and `log log(H+3) ≤ 2 log log H`.
-/

namespace Erdos450DivisorWindows

open Finset

theorem fordH_le_open (n y : ℕ) (hn : 0 < n) :
    (fordH y n (2 * n) : ℝ) ≤
      (Set.ncard {m : ℕ | 0 < m ∧ m < 0 + y ∧ Marked n m} : ℝ) + ((y : ℝ) / (2 * n) + 1) + 1 := by
  classical
  set A := (Finset.Icc 1 ⌊(y : ℝ)⌋₊).filter
    (fun m => ∃ d : ℕ, d ∈ m.divisors ∧ (n : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (n : ℝ)) with hA
  set Bo := (Finset.Ioo 0 y).filter (Marked n) with hBo
  set M := (Finset.Ioc 0 (0 + y)).filter (2 * n ∣ ·) with hM
  have hfl : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast y
  have hsub : A ⊆ Bo ∪ M ∪ {y} := by
    intro m hm
    rw [hA, Finset.mem_filter, Finset.mem_Icc, hfl] at hm
    obtain ⟨⟨hm1, hmy⟩, d, hd, hnd, hd2⟩ := hm
    have hdm := (Nat.mem_divisors.1 hd).1
    have hnd' : n < d := by exact_mod_cast hnd
    have hd2' : d ≤ 2 * n := by exact_mod_cast hd2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
    rcases eq_or_lt_of_le hmy with h | h
    · exact Or.inr h
    rcases eq_or_lt_of_le hd2' with h2 | h2
    · refine Or.inl (Or.inr ?_)
      rw [hM, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, h2 ▸ hdm⟩
    · refine Or.inl (Or.inl ?_)
      rw [hBo, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by omega, h⟩, d, hnd', h2, hdm⟩
  have hset : {m : ℕ | 0 < m ∧ m < 0 + y ∧ Marked n m} = ↑Bo := by
    ext m
    simp only [Set.mem_ofPred_eq, hBo, Finset.coe_filter, Finset.mem_Ioo, zero_add]
    tauto
  have hcard : A.card ≤ Bo.card + M.card + 1 := by
    calc A.card ≤ (Bo ∪ M ∪ {y}).card := Finset.card_le_card hsub
      _ ≤ (Bo ∪ M).card + ({y} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ Bo.card + M.card + 1 := by
          rw [Finset.card_singleton]; gcongr; exact Finset.card_union_le _ _
  have hMc := card_multiples_le 0 y (2 * n) (by omega)
  rw [hset, Set.ncard_coe_finset]
  unfold fordH
  have : (A.card : ℝ) ≤ Bo.card + M.card + 1 := by exact_mod_cast hcard
  push_cast at hMc ⊢
  rw [← hA]
  linarith

theorem err_le {c ℓ H : ℝ} (hc : 0 < c) (hℓ1 : 1 < ℓ) (hℓc : 768 / c ≤ ℓ)
    (hHexp : Real.exp ℓ = H) : 3 / H ≤ c / 16 * Fl ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hH0 : 0 < H := by rw [← hHexp]; exact Real.exp_pos ℓ
  have h2 : ℓ ^ 2 / 4 ≤ H := by
    rw [← hHexp]
    have e : Real.exp ℓ = Real.exp (ℓ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    have h := Real.add_one_le_exp (ℓ / 2)
    have h' : (ℓ / 2 + 1) ^ 2 ≤ Real.exp (ℓ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  have h3 : 3 / H ≤ 12 / ℓ ^ 2 := by
    rw [div_le_div_iff₀ hH0 (by positivity)]; linarith
  have h4 := inv_le_four_F hℓ1
  have h5 : 12 / ℓ ^ 2 ≤ (48 / ℓ) * Fl ℓ := by
    calc 12 / ℓ ^ 2 = (12 / ℓ) * (1 / ℓ) := by field_simp
      _ ≤ (12 / ℓ) * (4 * Fl ℓ) := by gcongr
      _ = (48 / ℓ) * Fl ℓ := by ring
  have h6 : 48 / ℓ ≤ c / 16 := by
    rw [div_le_iff₀ hc] at hℓc
    rw [div_le_iff₀ hℓ0]
    linarith
  have hF0 := (Fl_pos hℓ1).le
  calc 3 / H ≤ 12 / ℓ ^ 2 := h3
    _ ≤ (48 / ℓ) * Fl ℓ := h5
    _ ≤ c / 16 * Fl ℓ := mul_le_mul_of_nonneg_right h6 hF0

theorem den_le {H ℓ : ℝ} (hℓ6 : 6 ≤ ℓ) (hHexp : Real.exp ℓ = H) :
    0 < Real.log (H + 3) ^ fordDelta * Real.log (Real.log (H + 3)) ^ ((3 : ℝ) / 2) ∧
    Real.log (H + 3) ^ fordDelta * Real.log (Real.log (H + 3)) ^ ((3 : ℝ) / 2) ≤
      8 * (ℓ ^ fordDelta * Real.log ℓ ^ ((3 : ℝ) / 2)) := by
  have hℓ1 : 1 < ℓ := by linarith
  have hH0 : 0 < H := by rw [← hHexp]; exact Real.exp_pos ℓ
  have hlogH : Real.log H = ℓ := by rw [← hHexp, Real.log_exp]
  have hH6 : 6 ≤ H := by
    rw [← hHexp]; have := Real.add_one_le_exp ℓ; linarith
  have hlH3 : Real.log (H + 3) ≤ 2 * ℓ := by
    have : H + 3 ≤ H ^ 2 := by nlinarith
    calc Real.log (H + 3) ≤ Real.log (H ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * ℓ := by rw [Real.log_pow, hlogH]; norm_num
  have hlH3' : ℓ ≤ Real.log (H + 3) := by
    rw [← hlogH]; exact Real.log_le_log hH0 (by linarith)
  have hlog6 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by linarith)
  have hll : Real.log (Real.log (H + 3)) ≤ 2 * Real.log ℓ := by
    calc Real.log (Real.log (H + 3)) ≤ Real.log (2 * ℓ) := Real.log_le_log (by linarith) hlH3
      _ = Real.log 2 + Real.log ℓ := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 2 * Real.log ℓ := by linarith
  have hlℓ : 0 < Real.log ℓ := Real.log_pos hℓ1
  have hll0 : 0 < Real.log (Real.log (H + 3)) := Real.log_pos (by linarith)
  have hD1 : Real.log (H + 3) ^ fordDelta ≤ 2 * ℓ ^ fordDelta := by
    calc Real.log (H + 3) ^ fordDelta ≤ (2 * ℓ) ^ fordDelta :=
          Real.rpow_le_rpow (by linarith) hlH3 fordDelta_pos.le
      _ = 2 ^ fordDelta * ℓ ^ fordDelta := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * ℓ ^ fordDelta := by
          gcongr
          calc (2 : ℝ) ^ fordDelta ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) fordDelta_lt_one.le
            _ = 2 := Real.rpow_one 2
  have hD2 : Real.log (Real.log (H + 3)) ^ ((3 : ℝ) / 2) ≤ 4 * Real.log ℓ ^ ((3 : ℝ) / 2) := by
    calc Real.log (Real.log (H + 3)) ^ ((3 : ℝ) / 2) ≤ (2 * Real.log ℓ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hll0.le hll (by norm_num)
      _ = 2 ^ ((3 : ℝ) / 2) * Real.log ℓ ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hlℓ.le
      _ ≤ 4 * Real.log ℓ ^ ((3 : ℝ) / 2) := by
          gcongr
          calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
  have hl3 : 0 < Real.log (H + 3) := by linarith
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul hD1 hD2 (by positivity) (by positivity)
  linarith

theorem lower_bound (hL : FordCorollary2Lower) : ∃ c ℓ1 : ℝ, 0 < c ∧ 6 ≤ ℓ1 ∧
    ∀ n y : ℕ, 0 < n → 0 < y → ℓ1 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ openDensity n 0 y := by
  obtain ⟨c, hc, hford⟩ := hL
  refine ⟨c / 16, max 6 (768 / c), by positivity, le_max_left _ _, ?_⟩
  intro n y hn hy hℓ
  have hℓ6 : 6 ≤ Real.log (windowScale n y) := le_trans (le_max_left _ _) hℓ
  have hℓc : 768 / c ≤ Real.log (windowScale n y) := le_trans (le_max_right _ _) hℓ
  have hℓ1 : 1 < Real.log (windowScale n y) := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hH0 : 0 < windowScale n y := lt_min hnR (div_pos hyR hnR)
  have hHexp : Real.exp (Real.log (windowScale n y)) = windowScale n y := Real.exp_log hH0
  have hHn : windowScale n y ≤ n := min_le_left _ _
  have hHy : windowScale n y ≤ (y : ℝ) / n := min_le_right _ _
  have hnHy : (n : ℝ) * windowScale n y ≤ y := by rw [le_div_iff₀ hnR] at hHy; linarith
  have hH6 : 6 ≤ windowScale n y := by
    rw [← hHexp]; have := Real.add_one_le_exp (Real.log (windowScale n y)); linarith
  have hyH : windowScale n y ≤ y := by nlinarith
  -- Ford's lower bound
  have h2n : (n : ℝ) ≤ (y : ℝ) / 2 := by
    rw [le_div_iff₀ two_pos]; nlinarith
  have hF := hford y n hn1 h2n
  have hmin : min (n : ℝ) ((y : ℝ) / n) = windowScale n y := rfl
  rw [hmin] at hF
  have hcount := fordH_le_open n y hn
  obtain ⟨hDEN0, hDENle⟩ := den_le hℓ6 hHexp
  have hmain : c / 8 * Fl (Real.log (windowScale n y)) ≤
      c / (Real.log (windowScale n y + 3) ^ fordDelta *
        Real.log (Real.log (windowScale n y + 3)) ^ ((3 : ℝ) / 2)) := by
    have hDl : 0 < Real.log (windowScale n y) ^ fordDelta *
        Real.log (Real.log (windowScale n y)) ^ ((3 : ℝ) / 2) := by
      have : 0 < Real.log (Real.log (windowScale n y)) := Real.log_pos hℓ1
      have : 0 < Real.log (windowScale n y) := by linarith
      positivity
    unfold Fl
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hDEN0]
    nlinarith
  -- the error terms
  have herr : 1 / (2 * (n : ℝ)) + 2 / y ≤ c / 16 * Fl (Real.log (windowScale n y)) := by
    have a1 : 1 / (2 * (n : ℝ)) ≤ 1 / windowScale n y := by
      apply one_div_le_one_div_of_le hH0; linarith
    have a2 : 2 / (y : ℝ) ≤ 2 / windowScale n y :=
      div_le_div_of_nonneg_left (by norm_num) hH0 hyH
    have a3 := err_le hc hℓ1 hℓc hHexp
    have : 1 / windowScale n y + 2 / windowScale n y = 3 / windowScale n y := by ring
    linarith
  -- assemble
  rw [densityOrder_eq]
  unfold openDensity
  rw [le_div_iff₀ hyR]
  have hF' : c / (Real.log (windowScale n y + 3) ^ fordDelta *
      Real.log (Real.log (windowScale n y + 3)) ^ ((3 : ℝ) / 2)) * y ≤
        (fordH y n (2 * n) : ℝ) := by
    rw [div_mul_eq_mul_div]; exact hF
  have hmain' := mul_le_mul_of_nonneg_right hmain hyR.le
  have herr' := mul_le_mul_of_nonneg_right herr hyR.le
  have e1 : (1 / (2 * (n : ℝ)) + 2 / y) * y = (y : ℝ) / (2 * n) + 2 := by
    rw [add_mul, div_mul_cancel₀ (2 : ℝ) hyR.ne']
    congr 1
    rw [one_div, inv_mul_eq_div]
  rw [e1] at herr'
  have : c / 8 * Fl (Real.log (windowScale n y)) * y =
      c / 16 * Fl (Real.log (windowScale n y)) * y +
        c / 16 * Fl (Real.log (windowScale n y)) * y := by ring
  linarith

end Erdos450DivisorWindows
