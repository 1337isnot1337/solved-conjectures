import Conjectures.Erdos423Hofstadter.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős 423: the omission theorem

If every sufficiently large element of a set `A` of positive integers is a sum of at least
two consecutive smaller elements of `A`, then for all large `X` the number of positive
integers up to `X` missing from `A` is at least `(1/600) log X / log log X`.  The proof uses
the short-interval prime hypothesis `ShortIntervalPrimes 23`.
-/

open Finset Filter Asymptotics
open scoped Classical

namespace Erdos423Hofstadter

lemma asymp (M : ℝ) : ∃ L0 : ℝ, ∀ L ≥ L0, M ≤ L ∧ M * L ^ 44 ≤ Real.exp (L / 100) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 44 (by norm_num : (0 : ℝ) < 1 / 100))
  have hb := h.bound (show (0 : ℝ) < 1 / (|M| + 1) by positivity)
  rw [Filter.eventually_atTop] at hb
  obtain ⟨L1, hL1⟩ := hb
  refine ⟨max L1 (max M 0), fun L hL => ⟨le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL), ?_⟩⟩
  have hL1' := hL1 L (le_trans (le_max_left _ _) hL)
  have hL0 : 0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)] at hL1'
  have he : Real.exp (1 / 100 * L) = Real.exp (L / 100) := by ring_nf
  rw [he] at hL1'
  have hM1 : 0 < |M| + 1 := by positivity
  have : (|M| + 1) * L ^ 44 ≤ Real.exp (L / 100) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM1] at hL1'
    linarith
  calc M * L ^ 44 ≤ (|M| + 1) * L ^ 44 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [le_abs_self M]
    _ ≤ _ := this

/-! ## Steps of the proof as separate lemmas -/

lemma exp_div_pow (L : ℝ) (n : ℕ) (a : ℝ) : Real.exp (L / a) ^ n = Real.exp (n * L / a) := by
  rw [← Real.exp_nat_mul]; ring_nf

lemma first_hole_real (A : Set ℕ) (h0A : (0 : ℕ) ∉ A) (N0 : ℕ)
    (hN0 : ∀ n ∈ A, N0 ≤ n → Represented A n) (L : ℝ) (hN0e : (N0 : ℝ) ≤ Real.exp (L / 20))
    (h6400 : (6400 : ℝ) ≤ Real.exp (L / 20)) :
    ∃ h0 : ℕ, Real.exp (L / 20) ≤ h0 ∧ (h0 : ℝ) ≤ Real.exp (L / 4) ∧ h0 ∉ A := by
  set e20 := Real.exp (L / 20) with he20
  have he20pos : 0 < e20 := Real.exp_pos _
  set Y := ⌈e20⌉₊ with hYdef
  have hY1 : e20 ≤ Y := Nat.le_ceil _
  have hY2 : (Y : ℝ) < e20 + 1 := Nat.ceil_lt_add_one he20pos.le
  have hYpos : 1 ≤ Y := by
    have : (1 : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hYpos
  have hYN : N0 ≤ 100 * Y ^ 4 := by
    have h1 : (N0 : ℝ) ≤ Y := by linarith
    have h3 : (1 : ℝ) ≤ (Y : ℝ) ^ 3 := one_le_pow₀ hYR
    have h2 : (Y : ℝ) ≤ 100 * Y ^ 4 := by
      have : (Y : ℝ) ^ 4 = Y * Y ^ 3 := by ring
      rw [this]; nlinarith
    exact_mod_cast (h1.trans h2)
  obtain ⟨h0, hYh0, hh0le, hh0A⟩ := first_hole A h0A N0 hN0 Y hYpos hYN
  refine ⟨h0, ?_, ?_, hh0A⟩
  · have : (Y : ℝ) < h0 := by exact_mod_cast hYh0
    linarith
  · have h1 : (h0 : ℝ) ≤ 400 * (Y : ℝ) ^ 4 := by exact_mod_cast hh0le
    have h2 : (Y : ℝ) ≤ 2 * e20 := by linarith
    have h3 : (Y : ℝ) ^ 4 ≤ (2 * e20) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : Real.exp (L / 4) = e20 ^ 4 * e20 := by
      rw [he20, ← pow_succ, exp_div_pow]; ring_nf
    rw [h4]
    have h6 : (0 : ℝ) ≤ e20 ^ 4 := by positivity
    have h7 : 400 * (2 * e20) ^ 4 = 6400 * e20 ^ 4 := by ring
    nlinarith

lemma choose_d (h : ℕ) (L : ℝ) (hh : (1 : ℝ) ≤ h) (hL : 1 ≤ L) :
    ∃ f : ℕ, (h : ℝ) * L ^ 22 < 2 ^ (f + 1) ∧ (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22 := by
  have hL22 : (1 : ℝ) ≤ L ^ 22 := one_le_pow₀ hL
  set x : ℝ := 2 * h * L ^ 22 with hxdef
  have hx2 : (2 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ h * L ^ 22 := one_le_mul_of_one_le_of_one_le hh hL22
    linarith
  set m := ⌊x⌋₊ with hmdef
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hx2)
  set e := Nat.log 2 m with hedef
  have h2e : 2 ^ e ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2e' : m < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmx' : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdlo : h * L ^ 22 < (2 : ℝ) ^ e := by
    have : (m : ℝ) + 1 ≤ 2 ^ (e + 1) := by exact_mod_cast h2e'
    rw [pow_succ] at this
    linarith
  have hdhi : (2 : ℝ) ^ e ≤ 2 * h * L ^ 22 := by
    have : ((2 ^ e : ℕ) : ℝ) ≤ m := by exact_mod_cast h2e
    push_cast at this; linarith
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · exfalso; rw [he0, pow_zero] at hdlo
      have : (1 : ℝ) ≤ h * L ^ 22 := one_le_mul_of_one_le_of_one_le hh hL22
      linarith
    · exact he0
  refine ⟨e - 1, ?_, ?_⟩
  · rw [show e - 1 + 1 = e by omega]; exact hdlo
  · rw [show e - 1 + 1 = e by omega]; exact hdhi

lemma primes_lower (c x0 : ℝ) (hc : 0 < c)
    (hx0 : ∀ x : ℝ, x0 ≤ x → c * x / Real.log x ^ (23 + 1) ≤
      (((Icc 1 ⌊x + x / Real.log x ^ 23⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ))).card : ℝ))
    (f h : ℕ) (L : ℝ) (hL : 3 * 20 ^ 23 < L) (hx0h : x0 ≤ h)
    (hd1 : (h : ℝ) * L ^ 22 < 2 ^ (f + 1)) (hd2 : (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22)
    (hlo : Real.exp (L / 20) ≤ h) (hX : 3 * h * L ^ 22 ≤ Real.exp L) :
    c * h / L ^ 2 ≤ ((testPrimes f h).card : ℝ) := by
  have hL1 : 1 ≤ L := by linarith
  have hL22 : (1 : ℝ) ≤ L ^ 22 := one_le_pow₀ hL1
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le (Real.exp_pos _) hlo
  set dR : ℝ := (2 : ℝ) ^ (f + 1) with hdR
  set x' : ℝ := dR + h with hx'def
  have hx'lo : h * L ^ 22 < x' := by linarith
  have hx'hi : x' ≤ 3 * h * L ^ 22 := by
    have : (h : ℝ) ≤ h * L ^ 22 := le_mul_of_one_le_right hhpos.le hL22
    linarith
  have hx'0 : x0 ≤ x' := by linarith [hdR ▸ (by positivity : (0 : ℝ) < dR)]
  have hx'pos : 0 < x' := by positivity
  have hlogx'lo : L / 20 ≤ Real.log x' := by
    rw [Real.le_log_iff_exp_le hx'pos]
    have : (h : ℝ) ≤ x' := by linarith [(by positivity : (0 : ℝ) < dR)]
    linarith
  have hlogx'hi : Real.log x' ≤ L := by
    have := Real.log_le_log hx'pos (hx'hi.trans hX)
    rwa [Real.log_exp] at this
  have hlogx'pos : 0 < Real.log x' := by
    have : 0 < L / 20 := by positivity
    linarith
  have hshort : x' / Real.log x' ^ 23 < h := by
    have h1 : (L / 20) ^ 23 ≤ Real.log x' ^ 23 := pow_le_pow_left₀ (by positivity) hlogx'lo 23
    rw [div_lt_iff₀ (by positivity)]
    calc x' ≤ 3 * h * L ^ 22 := hx'hi
      _ < h * (L / 20) ^ 23 := by
          have e1 : (L / 20) ^ 23 = L ^ 22 * (L / 20 ^ 23) := by ring
          rw [e1]
          have h3 : 3 < L / 20 ^ 23 := by rw [lt_div_iff₀ (by positivity)]; linarith
          have h4 : 0 < h * L ^ 22 := by positivity
          have : 3 * h * L ^ 22 = (h * L ^ 22) * 3 := by ring
          rw [this, show (h : ℝ) * (L ^ 22 * (L / 20 ^ 23)) = (h * L ^ 22) * (L / 20 ^ 23) by ring]
          exact mul_lt_mul_of_pos_left h3 h4
      _ ≤ h * Real.log x' ^ 23 := mul_le_mul_of_nonneg_left h1 hhpos.le
  have hPsub : (Icc 1 ⌊x' + x' / Real.log x' ^ 23⌋₊).filter (fun p : ℕ => p.Prime ∧ x' < (p : ℝ))
      ⊆ testPrimes f h := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hp2⟩, hpp, hpx⟩ := hp
    simp only [testPrimes, Finset.mem_filter, Finset.mem_Ioo]
    have hpR : (p : ℝ) ≤ x' + x' / Real.log x' ^ 23 :=
      (Nat.le_floor_iff (by positivity)).mp hp2
    refine ⟨⟨?_, ?_⟩, hpp⟩
    · have : ((2 ^ (f + 1) + h : ℕ) : ℝ) < p := by push_cast; rw [← hdR]; linarith
      exact_mod_cast this
    · have : (p : ℝ) < ((2 ^ (f + 1) + 2 * h : ℕ) : ℝ) := by push_cast; rw [← hdR]; linarith
      exact_mod_cast this
  have h1 := hx0 x' hx'0
  have h2 : ((Icc 1 ⌊x' + x' / Real.log x' ^ 23⌋₊).filter
      (fun p : ℕ => p.Prime ∧ x' < (p : ℝ))).card ≤ (testPrimes f h).card :=
    Finset.card_le_card hPsub
  have h3 : c * h / L ^ 2 ≤ c * x' / Real.log x' ^ (23 + 1) := by
    have h4 : Real.log x' ^ (23 + 1) ≤ L ^ 24 := pow_le_pow_left₀ hlogx'pos.le hlogx'hi _
    have h5 : c * h / L ^ 2 = c * (h * L ^ 22) / L ^ 24 := by field_simp
    rw [h5]
    calc c * (h * L ^ 22) / L ^ 24 ≤ c * x' / L ^ 24 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hx'lo.le hc.le
      _ ≤ c * x' / Real.log x' ^ (23 + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h4
  calc c * h / L ^ 2 ≤ _ := h3
    _ ≤ _ := h1
    _ ≤ _ := by exact_mod_cast h2

lemma nat_div_gt (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  have h3 : a < b * (a / b + 1) := by nlinarith
  have h4 : (a : ℝ) < b * (((a / b : ℕ) : ℝ) + 1) := by exact_mod_cast h3
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  linarith

lemma root_facts (h f : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hy300 : 300 ≤ (h : ℝ) ^ ((1 : ℝ) / 5)) (hy2L : 2 * L ^ 22 ≤ (h : ℝ) ^ ((1 : ℝ) / 5))
    (hd2 : (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22) (hhi : (h : ℝ) ≤ Real.exp (L / 3)) :
    ∃ z : ℕ, 1 ≤ z ∧ z ^ 4 ≤ 5 * h ^ 2 / 2 ^ (f + 1) ∧ 21 * h ^ 2 < z ^ 12 ∧
      21 * h ^ 2 < (z + 1) ^ 11 ∧ Real.log ((z ^ 4 : ℕ) : ℝ) ≤ L := by
  set y := (h : ℝ) ^ ((1 : ℝ) / 5) with hydef
  have hy0 : 0 ≤ y := by positivity
  have hy5 : y ^ 5 = (h : ℝ) := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hL22 : (1 : ℝ) ≤ L ^ 22 := one_le_pow₀ hL
  set z := ⌊y⌋₊ with hzdef
  have hzy : (z : ℝ) ≤ y := Nat.floor_le hy0
  have hyz : y < (z : ℝ) + 1 := Nat.lt_floor_add_one y
  have hz1 : 1 ≤ z := Nat.le_floor (by norm_num; linarith)
  have hz2 : y / 2 ≤ z := by linarith
  have hh2 : (h : ℝ) ^ 2 = y ^ 10 := by rw [← hy5]; ring
  refine ⟨z, hz1, ?_, ?_, ?_, ?_⟩
  · -- z^4 ≤ 5 h^2 / d
    set T := 5 * h ^ 2 / 2 ^ (f + 1) with hT
    have hdpos : 0 < 2 ^ (f + 1) := by positivity
    have h1 := nat_div_gt (5 * h ^ 2) (2 ^ (f + 1)) hdpos
    rw [← hT] at h1
    push_cast at h1
    have hdR : (0 : ℝ) < 2 ^ (f + 1) := by positivity
    have h2 : 5 * (h : ℝ) / (2 * L ^ 22) ≤ 5 * (h : ℝ) ^ 2 / 2 ^ (f + 1) := by
      rw [div_le_div_iff₀ (by positivity) hdR]
      have : (0 : ℝ) ≤ 5 * h := by positivity
      nlinarith
    have h3 : y ^ 4 * (2 * L ^ 22) ≤ h := by
      rw [← hy5]
      have : y ^ 5 = y ^ 4 * y := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hy2L (by positivity)
    have h4 : y ^ 4 ≤ (h : ℝ) / (2 * L ^ 22) := by
      rw [le_div_iff₀ (by positivity)]; exact h3
    have h5 : (1 : ℝ) ≤ 2 * h / L ^ 22 := by
      rw [le_div_iff₀ (by positivity)]
      have : y ≤ y ^ 5 := by
        have : (1 : ℝ) ≤ y := by linarith
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ 5 := pow_le_pow_right₀ this (by norm_num)
      rw [← hy5]; nlinarith
    have h6 : (h : ℝ) / (2 * L ^ 22) + 2 * h / L ^ 22 = 5 * h / (2 * L ^ 22) := by
      field_simp; ring
    have h7 : (z : ℝ) ^ 4 < (T : ℝ) + 1 := by
      calc (z : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by positivity) hzy 4
        _ < (T : ℝ) + 1 := by linarith
    have h8 : ((z ^ 4 : ℕ) : ℝ) < ((T + 1 : ℕ) : ℝ) := by push_cast; exact h7
    have := (Nat.cast_lt (α := ℝ)).mp h8
    omega
  · have h1 : (y / 2) ^ 12 ≤ (z : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) hz2 12
    have h2 : 21 * (h : ℝ) ^ 2 < (y / 2) ^ 12 := by
      rw [hh2]
      have e1 : (y / 2) ^ 12 = y ^ 10 * (y ^ 2 / 4096) := by ring
      rw [e1]
      have h3 : (21 : ℝ) < y ^ 2 / 4096 := by
        rw [lt_div_iff₀ (by norm_num)]; nlinarith
      have h4 : 0 < y ^ 10 := by positivity
      nlinarith
    have : ((21 * h ^ 2 : ℕ) : ℝ) < ((z ^ 12 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h1 : y ^ 11 < ((z : ℝ) + 1) ^ 11 := pow_lt_pow_left₀ hyz hy0 (by norm_num)
    have h2 : 21 * (h : ℝ) ^ 2 ≤ y ^ 11 := by
      rw [hh2]
      have e1 : y ^ 11 = y ^ 10 * y := by ring
      rw [e1]
      have h4 : 0 ≤ y ^ 10 := by positivity
      nlinarith
    have : ((21 * h ^ 2 : ℕ) : ℝ) < (((z + 1) ^ 11 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have hz4pos : (0 : ℝ) < ((z ^ 4 : ℕ) : ℝ) := by
      have : 0 < z ^ 4 := by positivity
      exact_mod_cast this
    have h1 : ((z ^ 4 : ℕ) : ℝ) ≤ Real.exp (L / 3) := by
      push_cast
      calc (z : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by positivity) hzy 4
        _ ≤ y ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = h := hy5
        _ ≤ _ := hhi
    have := Real.log_le_log hz4pos h1
    rw [Real.log_exp] at this
    linarith

lemma log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma small_real (h f : ℕ) (z : ℕ) (L : ℝ) (hL : 100 ≤ L) (hh1 : (1 : ℝ) ≤ h)
    (hd1 : (h : ℝ) * L ^ 22 < 2 ^ (f + 1)) (hhi : (h : ℝ) ≤ Real.exp (L / 3))
    (hzlog : Real.log ((z ^ 4 : ℕ) : ℝ) ≤ L) :
    2 * ((Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 + 1) * 2 ^ 11 *
        (3 * ((5 * h ^ 2 / 2 ^ (f + 1) : ℕ) : ℝ)) * (1 + Real.log ((z ^ 4 : ℕ) : ℝ)) ^ 16)
      ≤ 360 * 2 ^ 27 * h / L ^ 5 := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hhpos : (0 : ℝ) < h := by linarith
  have hl2 := log_two_gt
  -- the logarithmic factor
  have a1 : Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 + 1 ≤ 3 * L := by
    have e1 : ((21 * h ^ 2 : ℕ) : ℝ) = 21 * (h : ℝ) ^ 2 := by push_cast; ring
    rw [e1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h21 : Real.log 21 ≤ 20 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21 by norm_num); linarith
    have hlh : Real.log h ≤ L / 3 := by
      have := Real.log_le_log hhpos hhi; rwa [Real.log_exp] at this
    have hnum : Real.log 21 + (2 : ℕ) * Real.log h ≤ 20 + 2 * L / 3 := by push_cast; linarith
    have hnum0 : 0 ≤ Real.log 21 + (2 : ℕ) * Real.log h := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 21 by norm_num)
      have := Real.log_nonneg hh1
      push_cast; linarith
    have : (Real.log 21 + (2 : ℕ) * Real.log h) / Real.log 2 ≤ (20 + 2 * L / 3) / 0.69 := by
      calc (Real.log 21 + (2 : ℕ) * Real.log h) / Real.log 2
          ≤ (20 + 2 * L / 3) / Real.log 2 := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (20 + 2 * L / 3) / 0.69 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2.le
    have : (20 + 2 * L / 3) / 0.69 + 1 ≤ 3 * L := by
      rw [div_add_one (by norm_num), div_le_iff₀ (by norm_num)]; linarith
    linarith
  have a10 : 0 ≤ Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 + 1 := by
    have := div_nonneg (Real.log_natCast_nonneg (21 * h ^ 2)) (Real.log_pos one_lt_two).le
    linarith
  -- the length of the shift range
  have a2 : ((5 * h ^ 2 / 2 ^ (f + 1) : ℕ) : ℝ) ≤ 5 * h / L ^ 22 := by
    calc ((5 * h ^ 2 / 2 ^ (f + 1) : ℕ) : ℝ) ≤ ((5 * h ^ 2 : ℕ) : ℝ) / ((2 ^ (f + 1) : ℕ) : ℝ) :=
          Nat.cast_div_le
      _ = 5 * (h : ℝ) ^ 2 / 2 ^ (f + 1) := by push_cast; ring
      _ ≤ 5 * (h : ℝ) ^ 2 / (h * L ^ 22) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd1.le
      _ = 5 * h / L ^ 22 := by field_simp
  have a20 : (0 : ℝ) ≤ ((5 * h ^ 2 / 2 ^ (f + 1) : ℕ) : ℝ) := by positivity
  have a3 : 1 + Real.log ((z ^ 4 : ℕ) : ℝ) ≤ 2 * L := by linarith
  have a30 : 0 ≤ 1 + Real.log ((z ^ 4 : ℕ) : ℝ) := by
    have := Real.log_natCast_nonneg (z ^ 4); linarith
  have a4 : (1 + Real.log ((z ^ 4 : ℕ) : ℝ)) ^ 16 ≤ (2 * L) ^ 16 := pow_le_pow_left₀ a30 a3 16
  calc 2 * ((Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 + 1) * 2 ^ 11 *
        (3 * ((5 * h ^ 2 / 2 ^ (f + 1) : ℕ) : ℝ)) * (1 + Real.log ((z ^ 4 : ℕ) : ℝ)) ^ 16)
      ≤ 2 * ((3 * L) * 2 ^ 11 * (3 * (5 * h / L ^ 22)) * (2 * L) ^ 16) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul _ a4 (by positivity) (by positivity)
        apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right a1 (by norm_num)
    _ = 90 * 2 ^ 27 * h / L ^ 5 := by field_simp; ring
    _ ≤ 360 * 2 ^ 27 * h / L ^ 5 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith

lemma large_real (h f : ℕ) (K L G : ℝ) (hL : 100 ≤ L) (hG : G = L ^ 50) (hK0 : 0 ≤ K)
    (hK : K ≤ L) (hd1 : (h : ℝ) * L ^ 22 < 2 ^ (f + 1)) (hd2 : (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22)
    (hdX : (2 : ℝ) ^ (f + 1) ≤ Real.exp L) (hhL : 10 ^ 6 * L ^ 44 ≤ (h : ℝ)) :
    ((((2 : ℝ) ^ (f + 1) * h + 2 * ((2 : ℝ) ^ (f + 1) * (2 ^ (f + 1) + 2 * h) / (h * G) + 2 * K) ^ 2)
          / (2 * (h * G))) + 1) +
      (2 * ((2 : ℝ) ^ (f + 1) * (2 ^ (f + 1) + 2 * h) / (h * G) + 2 * K) / 2 ^ (f + 1)) *
        ((f + 2) * (((2 : ℝ) ^ (f + 1) * h + 2 * ((2 : ℝ) ^ (f + 1) * (2 ^ (f + 1) + 2 * h) / (h * G)
          + 2 * K) ^ 2) / (2 * (h * G))) + 2 ^ (f + 2))
      ≤ 360 * 2 ^ 27 * h / L ^ 5 := by
  set dR : ℝ := (2 : ℝ) ^ (f + 1) with hdR
  set Λ : ℝ := dR * (dR + 2 * h) / (h * G) + 2 * K with hΛ
  set Δ : ℝ := (dR * h + 2 * Λ ^ 2) / (2 * (h * G)) with hΔ
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hL22 : (1 : ℝ) ≤ L ^ 22 := one_le_pow₀ hL1
  have hL44 : (1 : ℝ) ≤ L ^ 44 := one_le_pow₀ hL1
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hhL
  have hdpos : 0 < dR := by rw [hdR]; positivity
  have hGpos : 0 < G := by rw [hG]; positivity
  have hL7 : L ^ 7 ≤ L ^ 44 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL6h : L ^ 6 ≤ (h : ℝ) := by
    have : L ^ 6 ≤ L ^ 44 := pow_le_pow_right₀ hL1 (by norm_num)
    nlinarith
  -- Λ ≤ 9 h / L^6
  have hA : dR * (dR + 2 * h) ≤ 8 * (h : ℝ) ^ 2 * L ^ 44 := by
    have h1 : dR + 2 * h ≤ 4 * h * L ^ 22 := by
      have : (h : ℝ) ≤ h * L ^ 22 := le_mul_of_one_le_right hhpos.le hL22
      linarith
    calc dR * (dR + 2 * h) ≤ (2 * h * L ^ 22) * (4 * h * L ^ 22) :=
          mul_le_mul hd2 h1 (by positivity) (by positivity)
      _ = 8 * (h : ℝ) ^ 2 * L ^ 44 := by ring
  have hB : dR * (dR + 2 * h) / (h * G) ≤ 8 * h / L ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hG]
    calc dR * (dR + 2 * h) * L ^ 6 ≤ 8 * (h : ℝ) ^ 2 * L ^ 44 * L ^ 6 :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 8 * h * (h * L ^ 50) := by ring
  have hC : 2 * K ≤ h / L ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * K * L ^ 6 ≤ 2 * L * L ^ 6 := by nlinarith [pow_pos hLpos 6]
      _ = 2 * L ^ 7 := by ring
      _ ≤ h := by nlinarith
  have hΛle : Λ ≤ 9 * h / L ^ 6 := by
    rw [hΛ]
    have : 9 * (h : ℝ) / L ^ 6 = 8 * h / L ^ 6 + h / L ^ 6 := by ring
    linarith
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  -- Δ ≤ 2 h / L^28
  have hΛsq : Λ ^ 2 ≤ 81 * (h : ℝ) ^ 2 / L ^ 12 := by
    calc Λ ^ 2 ≤ (9 * h / L ^ 6) ^ 2 := pow_le_pow_left₀ hΛ0 hΛle 2
      _ = 81 * (h : ℝ) ^ 2 / L ^ 12 := by ring
  have hE : 162 * (h : ℝ) ^ 2 / L ^ 12 ≤ 2 * (h : ℝ) ^ 2 * L ^ 22 := by
    rw [div_le_iff₀ (by positivity)]
    have : (81 : ℝ) ≤ L ^ 34 := by
      have : L ≤ L ^ 34 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 34 := pow_le_pow_right₀ hL1 (by norm_num)
      linarith
    have : 2 * (h : ℝ) ^ 2 * L ^ 22 * L ^ 12 = 2 * (h : ℝ) ^ 2 * L ^ 34 := by ring
    rw [this]
    nlinarith [sq_nonneg (h : ℝ)]
  have hΔle : Δ ≤ 2 * h / L ^ 28 := by
    rw [hΔ, div_le_div_iff₀ (by positivity) (by positivity), hG]
    have h1 : dR * h ≤ 2 * (h : ℝ) ^ 2 * L ^ 22 := by
      calc dR * h ≤ (2 * h * L ^ 22) * h := mul_le_mul_of_nonneg_right hd2 hhpos.le
        _ = 2 * (h : ℝ) ^ 2 * L ^ 22 := by ring
    have e162 : 162 * (h : ℝ) ^ 2 / L ^ 12 = 2 * (81 * (h : ℝ) ^ 2 / L ^ 12) := by ring
    have h2 : dR * h + 2 * Λ ^ 2 ≤ 4 * (h : ℝ) ^ 2 * L ^ 22 := by linarith
    calc (dR * h + 2 * Λ ^ 2) * L ^ 28 ≤ 4 * (h : ℝ) ^ 2 * L ^ 22 * L ^ 28 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * h * (2 * (h * L ^ 50)) := by ring
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  -- f + 2 ≤ 3 L
  have hf : (f : ℝ) + 2 ≤ 3 * L := by
    have h1 : ((f + 1 : ℕ) : ℝ) * Real.log 2 ≤ L := by
      have := Real.log_le_log (by positivity) hdX
      rw [Real.log_exp, hdR, Real.log_pow] at this
      exact this
    have hl2 := log_two_gt
    push_cast at h1
    nlinarith
  have h2f : (2 : ℝ) ^ (f + 2) = 2 * dR := by rw [hdR]; ring
  -- the cross term
  have hX1 : 2 * Λ / dR * ((f + 2) * Δ + 2 ^ (f + 2)) = 2 * Λ * ((f + 2) * Δ) / dR + 4 * Λ := by
    rw [h2f]; field_simp; ring
  have hX2 : 2 * Λ * ((f + 2) * Δ) / dR ≤ 108 * h / L ^ 55 := by
    have hnum : 2 * Λ * ((f + 2) * Δ) ≤ 2 * (9 * h / L ^ 6) * ((3 * L) * (2 * h / L ^ 28)) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      exact mul_le_mul hf hΔle hΔ0 (by positivity)
    calc 2 * Λ * ((f + 2) * Δ) / dR ≤ 2 * (9 * h / L ^ 6) * ((3 * L) * (2 * h / L ^ 28)) / dR :=
          div_le_div_of_nonneg_right hnum hdpos.le
      _ ≤ 2 * (9 * h / L ^ 6) * ((3 * L) * (2 * h / L ^ 28)) / (h * L ^ 22) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd1.le
      _ = 108 * h / L ^ 55 := by field_simp; ring
  have hLL : ∀ n : ℕ, 2 ≤ n → (10000 : ℝ) ≤ L ^ n := by
    intro n hn
    have : L ^ 2 ≤ L ^ n := pow_le_pow_right₀ hL1 hn
    nlinarith
  have hY1 : 108 * (h : ℝ) / L ^ 55 ≤ h / L ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h49 := hLL 49 (by norm_num)
    have e : (h : ℝ) * L ^ 55 = (h * L ^ 6) * L ^ 49 := by ring
    rw [e]
    have h6 : 0 ≤ (h : ℝ) * L ^ 6 := by positivity
    calc 108 * (h : ℝ) * L ^ 6 = 108 * (h * L ^ 6) := by ring
      _ ≤ L ^ 49 * (h * L ^ 6) := mul_le_mul_of_nonneg_right (by linarith) h6
      _ = (h * L ^ 6) * L ^ 49 := by ring
  have hY2 : 2 * (h : ℝ) / L ^ 28 ≤ h / L ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h22 := hLL 22 (by norm_num)
    have e : (h : ℝ) * L ^ 28 = (h * L ^ 6) * L ^ 22 := by ring
    rw [e]
    have h6 : 0 ≤ (h : ℝ) * L ^ 6 := by positivity
    calc 2 * (h : ℝ) * L ^ 6 = 2 * (h * L ^ 6) := by ring
      _ ≤ L ^ 22 * (h * L ^ 6) := mul_le_mul_of_nonneg_right (by linarith) h6
      _ = (h * L ^ 6) * L ^ 22 := by ring
  have hY3 : (1 : ℝ) ≤ h / L ^ 6 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hY4 : 39 * (h : ℝ) / L ^ 6 ≤ 360 * 2 ^ 27 * h / L ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 360 * 2 ^ 27 * (h : ℝ) * L ^ 6 = (360 * 2 ^ 27 * L) * (h * L ^ 5) := by ring
    have e2 : 39 * (h : ℝ) * L ^ 5 = 39 * (h * L ^ 5) := by ring
    rw [e, e2]
    have h5 : (0 : ℝ) ≤ h * L ^ 5 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) h5
  rw [hX1]
  have : 4 * Λ ≤ 36 * h / L ^ 6 := by
    have : 36 * (h : ℝ) / L ^ 6 = 4 * (9 * h / L ^ 6) := by ring
    linarith
  have e3 : 39 * (h : ℝ) / L ^ 6 = h / L ^ 6 + h / L ^ 6 + h / L ^ 6 + 36 * h / L ^ 6 := by ring
  linarith

/-! ## Assembly -/

lemma hole_sum_le (A : Set ℕ) (X h₁ h₂ : ℕ) (h₁mem : h₁ ∈ holeSet A X) (h₂X : h₂ ≤ X) :
    ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x ≤ holeCount A X * h₂ := by
  have h1pos : 1 ≤ h₁ := (mem_Icc.mp (mem_filter.mp h₁mem).1).1
  have hsub : (Icc h₁ h₂).filter (· ∉ A) ⊆ holeSet A X := by
    intro x hx
    rw [mem_filter, mem_Icc] at hx
    unfold holeSet
    rw [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  calc ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x ≤ ((Icc h₁ h₂).filter (· ∉ A)).card • h₂ := by
        apply Finset.sum_le_card_nsmul
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        exact hx.1.2
    _ = ((Icc h₁ h₂).filter (· ∉ A)).card * h₂ := by rw [smul_eq_mul]
    _ ≤ holeCount A X * h₂ := by
        rw [← card_holeSet]
        exact Nat.mul_le_mul_right _ (card_le_card hsub)

lemma block_bound (A : Set ℕ) (X f h h₁ h₂ : ℕ) (L : ℝ)
    (hL : 100 ≤ L) (hk : (holeCount A X : ℝ) ≤ L)
    (hd1 : (h : ℝ) * L ^ 22 < 2 ^ (f + 1)) (hd2 : (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22)
    (hdX : (2 : ℝ) ^ (f + 1) ≤ Real.exp L)
    (hhL : 10 ^ 6 * L ^ 44 ≤ (h : ℝ)) (hhi : (h : ℝ) ≤ Real.exp (L / 3))
    (hy300 : 300 ≤ (h : ℝ) ^ ((1 : ℝ) / 5)) (hy2L : 2 * L ^ 22 ≤ (h : ℝ) ^ ((1 : ℝ) / 5))
    (hgap : ∀ n : ℕ, h < n → (n : ℝ) ≤ h * L ^ 50 → n ∈ A)
    (h₁mem : h₁ ∈ holeSet A X) (h₂mem : h₂ ∈ holeSet A X) :
    ((blockSet A f h h₁ h₂).card : ℝ) ≤ 360 * 2 ^ 27 * h / L ^ 5 := by
  set k := holeCount A X with hkdef
  have h₂X : h₂ ≤ X := (mem_Icc.mp (mem_filter.mp h₂mem).1).2
  have h₂A : h₂ ∉ A := (mem_filter.mp h₂mem).2
  have hD := hole_sum_le A X h₁ h₂ h₁mem h₂X
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL44 : (1 : ℝ) ≤ L ^ 44 := one_le_pow₀ hL1
  have hLL44 : L ≤ L ^ 44 := le_self_pow₀ hL1 (by norm_num)
  have hLL22 : L ^ 2 ≤ L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
  have hh1 : (1 : ℝ) ≤ h := by nlinarith
  have hhpos : (0 : ℝ) < h := by linarith
  have hhN : 1 ≤ h := by exact_mod_cast hh1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  by_cases hle : h₂ ≤ h
  · have hD' : ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x ≤ k * h :=
      le_trans hD (Nat.mul_le_mul_left k hle)
    have hD8 : 8 * (k * h) ≤ h ^ 2 := by
      have h8 : (8 : ℝ) * k ≤ h := by nlinarith
      have : ((8 * (k * h) : ℕ) : ℝ) ≤ ((h ^ 2 : ℕ) : ℝ) := by
        push_cast
        calc 8 * ((k : ℝ) * h) = (8 * k) * h := by ring
          _ ≤ (h : ℝ) * h := mul_le_mul_of_nonneg_right h8 hhpos.le
          _ = (h : ℝ) ^ 2 := by ring
      exact_mod_cast this
    have hDd : 2 * (k * h) < 2 ^ (f + 1) := by
      have h2 : (2 : ℝ) * k < L ^ 22 := by nlinarith
      have : ((2 * (k * h) : ℕ) : ℝ) < ((2 ^ (f + 1) : ℕ) : ℝ) := by
        push_cast
        calc 2 * ((k : ℝ) * h) = (2 * k) * h := by ring
          _ < L ^ 22 * h := mul_lt_mul_of_pos_right h2 hhpos
          _ = h * L ^ 22 := by ring
          _ < 2 ^ (f + 1) := hd1
      exact_mod_cast this
    obtain ⟨z, hz, hzT, h12, h11, hzlog⟩ := root_facts h f L hL1 hy300 hy2L hd2 hhi
    exact (small_block A f h h₁ h₂ (k * h) z hle hD' hD8 hDd hz hzT h12 h11).trans
      (small_real h f z L hL hh1 hd1 hhi hzlog)
  · rw [not_le] at hle
    have hw : (h : ℝ) * L ^ 50 < h₂ := by
      by_contra hc
      rw [not_lt] at hc
      exact h₂A (hgap h₂ hle hc)
    exact (large_block A f h h₁ h₂ k (L ^ 50) hhN (one_le_pow₀ hL1) hw hD).trans
      (large_real h f k L (L ^ 50) hL rfl hk0 hk hd1 hd2 hdX hhL)

lemma blocks_total (A : Set ℕ) (X f h : ℕ) (L : ℝ)
    (hL : 100 ≤ L) (hk : (holeCount A X : ℝ) ≤ L)
    (hd1 : (h : ℝ) * L ^ 22 < 2 ^ (f + 1)) (hd2 : (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22)
    (hdX : (2 : ℝ) ^ (f + 1) ≤ Real.exp L)
    (hhL : 10 ^ 6 * L ^ 44 ≤ (h : ℝ)) (hhi : (h : ℝ) ≤ Real.exp (L / 3))
    (hy300 : 300 ≤ (h : ℝ) ^ ((1 : ℝ) / 5)) (hy2L : 2 * L ^ 22 ≤ (h : ℝ) ^ ((1 : ℝ) / 5))
    (hgap : ∀ n : ℕ, h < n → (n : ℝ) ≤ h * L ^ 50 → n ∈ A) :
    ((∑ p ∈ holeSet A X ×ˢ holeSet A X, (blockSet A f h p.1 p.2).card : ℕ) : ℝ) ≤
      (holeCount A X : ℝ) ^ 2 * (360 * 2 ^ 27 * h / L ^ 5) := by
  push_cast
  calc ∑ p ∈ holeSet A X ×ˢ holeSet A X, ((blockSet A f h p.1 p.2).card : ℝ)
      ≤ (holeSet A X ×ˢ holeSet A X).card • (360 * 2 ^ 27 * h / L ^ 5) := by
        apply Finset.sum_le_card_nsmul
        intro p hp
        rw [mem_product] at hp
        exact block_bound A X f h p.1 p.2 L hL hk hd1 hd2 hdX hhL hhi hy300 hy2L hgap hp.1 hp.2
    _ = (holeCount A X : ℝ) ^ 2 * (360 * 2 ^ 27 * h / L ^ 5) := by
        rw [nsmul_eq_mul, card_product, card_holeSet]
        push_cast; ring

lemma final_contra (c h k L : ℝ) (hc : 0 < c) (hL : 100 ≤ L) (hk0 : 0 ≤ k) (hk : k ≤ L)
    (hLc : 2 * (360 * 2 ^ 27) / c ≤ L) (hh : L ^ 44 ≤ h)
    (hmain : c * h / L ^ 2 ≤ k + k ^ 2 * (360 * 2 ^ 27 * h / L ^ 5)) : False := by
  set C : ℝ := 360 * 2 ^ 27 with hC
  have hCpos : (1 : ℝ) ≤ C := by rw [hC]; norm_num
  have hLpos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have h4 : L ^ 4 ≤ L ^ 44 := pow_le_pow_right₀ hL1 (by norm_num)
  have hk2 : k ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hk0 hk 2
  have hterm : k ^ 2 * (C * h / L ^ 5) ≤ C * h / L ^ 3 := by
    calc k ^ 2 * (C * h / L ^ 5) ≤ L ^ 2 * (C * h / L ^ 5) :=
          mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ = C * h / L ^ 3 := by field_simp
  have h1 : c * h / L ^ 2 ≤ L + C * h / L ^ 3 := by linarith
  have h2 : c * h * L ≤ L ^ 4 + C * h := by
    have e1 : c * h / L ^ 2 * L ^ 3 = c * h * L := by field_simp
    have e2 : (L + C * h / L ^ 3) * L ^ 3 = L ^ 4 + C * h := by field_simp
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : 2 * C ≤ c * L := by
    rw [div_le_iff₀ hc] at hLc; linarith
  have h5 : 2 * C * h ≤ c * h * L := by
    have := mul_le_mul_of_nonneg_right h3 hhpos.le
    linarith
  have h6 : L ^ 4 < C * h := by
    have : L ^ 4 < h := by
      have : (0 : ℝ) < L ^ 4 := by positivity
      nlinarith
    nlinarith
  linarith

lemma root_lower (h : ℕ) (L : ℝ) (hlo : Real.exp (L / 20) ≤ h) :
    Real.exp (L / 100) ≤ (h : ℝ) ^ ((1 : ℝ) / 5) := by
  have e : Real.exp (L / 100) = Real.exp (L / 20) ^ ((1 : ℝ) / 5) := by
    rw [← Real.exp_mul]; ring_nf
  rw [e]
  exact Real.rpow_le_rpow (Real.exp_pos _).le hlo (by norm_num)

lemma test_le_X (f h q : ℕ) (L : ℝ) (hL : 1 ≤ L) (hq : q < 2 ^ (f + 1) + 2 * h)
    (hhd : (h : ℝ) < 2 ^ (f + 1)) (hd2 : (2 : ℝ) ^ (f + 1) ≤ 2 * h * L ^ 22)
    (hhi : (h : ℝ) ≤ Real.exp (L / 3)) (h6 : 6 * L ^ 44 ≤ Real.exp (L / 100)) :
    ((2 ^ f * q : ℕ) : ℝ) ≤ Real.exp L := by
  have hq' : (q : ℝ) < 2 ^ (f + 1) + 2 * h := by exact_mod_cast hq
  have hhpos : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  set d : ℝ := (2 : ℝ) ^ (f + 1) with hd
  have h2f : (2 : ℝ) ^ f * 2 = d := by rw [hd, pow_succ]
  have hdpos : 0 < d := by rw [hd]; positivity
  have hq3 : (q : ℝ) ≤ 3 * d := by linarith
  have hsq : d * d ≤ (2 * h * L ^ 22) * (2 * h * L ^ 22) := mul_le_mul hd2 hd2 hdpos.le (by linarith)
  have hh2 : (h : ℝ) * h ≤ Real.exp (L / 3) * Real.exp (L / 3) := mul_le_mul hhi hhi hhpos (by positivity)
  push_cast
  calc (2 : ℝ) ^ f * q ≤ 2 ^ f * (3 * d) := mul_le_mul_of_nonneg_left hq3 (by positivity)
    _ = 3 / 2 * (d * d) := by rw [← h2f]; ring
    _ ≤ 3 / 2 * ((2 * h * L ^ 22) * (2 * h * L ^ 22)) := by linarith
    _ = (6 * L ^ 44) * (h * h) := by ring
    _ ≤ Real.exp (L / 100) * (Real.exp (L / 3) * Real.exp (L / 3)) :=
        mul_le_mul h6 hh2 (by positivity) (by positivity)
    _ = Real.exp (L / 100 + L / 3 + L / 3) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Omission theorem (conditional on primes in short intervals).**  Let `A` be a set of positive
integers in which every sufficiently large element is the sum of at least two consecutive smaller
elements of `A` (`Represented A n`).  Assume `ShortIntervalPrimes 23`: for some `c > 0` and all
large `x`, the interval `(x, x + x / (log x)^23]` contains at least `c x / (log x)^24` primes (a
consequence of the prime number theorem with the de la Vallée Poussin error term).  Then the number
of integers in `[1, X]` missing from `A` is at least `log X / (600 log log X)` for all large `X`. -/
theorem omission_lower_bound_of_shortIntervalPrimes (hP : ShortIntervalPrimes 23) (A : Set ℕ)
    (h0A : (0 : ℕ) ∉ A) (hrep : ∃ N0 : ℕ, ∀ n ∈ A, N0 ≤ n → Represented A n) :
    ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      Real.log X / Real.log (Real.log X) / 600 ≤ (holeCount A X : ℝ) := by
  obtain ⟨c, hc, x0, hx0⟩ := hP
  obtain ⟨N0, hN0⟩ := hrep
  set C : ℝ := 360 * 2 ^ 27 with hC
  set M : ℝ := 3 * 20 ^ 23 + 2 * C / c + N0 + |x0| + 10 ^ 6 with hM
  have hCc : 0 ≤ 2 * C / c := by rw [hC]; positivity
  have hN0pos : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have hMbig : 3 * 20 ^ 23 + 10 ^ 6 ≤ M := by
    rw [hM]; have := abs_nonneg x0; linarith
  have hMN0 : (N0 : ℝ) ≤ M := by
    rw [hM]; have := abs_nonneg x0; have : (0 : ℝ) ≤ 3 * 20 ^ 23 := by norm_num
    linarith
  have hMx0 : x0 ≤ M := by
    rw [hM]; have := le_abs_self x0; have : (0 : ℝ) ≤ 3 * 20 ^ 23 := by norm_num
    linarith
  have hMC : 2 * C / c ≤ M := by
    rw [hM]; have := abs_nonneg x0; have : (0 : ℝ) ≤ 3 * 20 ^ 23 := by norm_num
    linarith
  obtain ⟨L0, hL0⟩ := asymp M
  refine ⟨⌈Real.exp L0⌉₊ + 1, fun X hX => ?_⟩
  have hXR : Real.exp L0 + 1 ≤ (X : ℝ) := by
    have h1 : Real.exp L0 ≤ (⌈Real.exp L0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp L0⌉₊ + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX
    push_cast at h2
    linarith
  have hXpos : (0 : ℝ) < X := by linarith [Real.exp_pos L0]
  set L := Real.log X with hLdef
  have hexpL : Real.exp L = X := Real.exp_log hXpos
  have hLL0 : L0 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hXpos]; linarith
  obtain ⟨hML, hMeps⟩ := hL0 L hLL0
  have hL : 3 * 20 ^ 23 + 10 ^ 6 ≤ L := le_trans hMbig hML
  have hL100 : 100 ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0' : (0 : ℝ) ≤ L := by linarith
  have hL44 : (1 : ℝ) ≤ L ^ 44 := one_le_pow₀ hL1
  have hL2244 : L ^ 22 ≤ L ^ 44 := pow_le_pow_right₀ hL1 (by norm_num)
  have hlogL : 1 < Real.log L := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  by_contra hlt
  rw [not_le] at hlt
  set k := holeCount A X with hkdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk600 : (k : ℝ) * (Real.log L * 600) < L := by
    rwa [div_div, lt_div_iff₀ (by positivity)] at hlt
  have hkL : (k : ℝ) ≤ L := by nlinarith
  -- exponentials
  set eps := Real.exp (L / 100) with heps
  have hMpos : (0 : ℝ) ≤ M := by linarith
  have hMle : M ≤ eps := le_trans (le_mul_of_one_le_right hMpos hL44) hMeps
  have he100_20 : eps ≤ Real.exp (L / 20) := Real.exp_le_exp.mpr (by linarith)
  have h6400 : (6400 : ℝ) ≤ Real.exp (L / 20) := by linarith
  obtain ⟨h0, hh0lo, hh0hi, hh0A⟩ :=
    first_hole_real A h0A N0 hN0 L (by linarith) h6400
  have hh0pos : 1 ≤ h0 := by
    have : (1 : ℝ) ≤ h0 := by linarith
    exact_mod_cast this
  have hpow : (h0 : ℝ) * (L ^ 50) ^ k ≤ Real.exp (L / 3) := by
    have e1 : (L ^ 50) ^ k = Real.exp ((50 * k : ℕ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← pow_mul]
    have e2 : Real.exp (L / 3) = Real.exp (L / 4) * Real.exp (L / 12) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    apply mul_le_mul hh0hi _ (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hZX : Real.exp (L / 3) ≤ (X : ℝ) := by
    rw [← hexpL]; exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨h, hh0h, hhi, hhA, hgap⟩ :=
    good_hole A X h0 hh0pos hh0A (Real.exp (L / 3)) (L ^ 50) (one_le_pow₀ hL1) hZX hpow
  have hhlo : Real.exp (L / 20) ≤ h := le_trans hh0lo (by exact_mod_cast hh0h)
  have hhL : 10 ^ 6 * L ^ 44 ≤ (h : ℝ) := by
    have : 10 ^ 6 * L ^ 44 ≤ M * L ^ 44 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hh1 : (1 : ℝ) ≤ h := by nlinarith
  obtain ⟨f, hd1, hd2⟩ := choose_d h L hh1 hL1
  have h3L : 3 * L ^ 22 ≤ eps := by
    have : 3 * L ^ 22 ≤ M * L ^ 44 := by nlinarith
    linarith
  have hX3 : 3 * h * L ^ 22 ≤ Real.exp L := by
    calc 3 * (h : ℝ) * L ^ 22 = (3 * L ^ 22) * h := by ring
      _ ≤ eps * Real.exp (L / 3) := mul_le_mul h3L hhi (by positivity) (by positivity)
      _ = Real.exp (L / 100 + L / 3) := by rw [heps, Real.exp_add]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
  have hdX : (2 : ℝ) ^ (f + 1) ≤ Real.exp L := by
    have : (0 : ℝ) ≤ h * L ^ 22 := by positivity
    linarith
  have hprimes := primes_lower c x0 hc hx0 f h L (by linarith) (by linarith) hd1 hd2 hhlo hX3
  have hhdR : (h : ℝ) < 2 ^ (f + 1) := by
    have : (h : ℝ) ≤ h * L ^ 22 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)
    linarith
  have hhd : h ≤ 2 ^ (f + 1) := by
    have : (h : ℝ) ≤ ((2 ^ (f + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h6 : 6 * L ^ 44 ≤ eps := by
    have : 6 * L ^ 44 ≤ M * L ^ 44 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hQ : ∀ q ∈ testPrimes f h, N0 ≤ 2 ^ f * q ∧ 2 ^ f * q ≤ X := by
    intro q hq
    obtain ⟨_, hq1, hq2⟩ := mem_testPrimes hq
    constructor
    · have hN0h : (N0 : ℝ) ≤ h := by linarith
      have hN0h' : N0 ≤ h := by exact_mod_cast hN0h
      have : q ≤ 2 ^ f * q := Nat.le_mul_of_pos_left q (by positivity)
      omega
    · have := test_le_X f h q L hL1 hq2 hhdR hd2 hhi h6
      rw [hexpL] at this
      exact_mod_cast this
  have hcov := cover A h0A N0 X f h hN0 hhA hhd hQ
  have hy : eps ≤ (h : ℝ) ^ ((1 : ℝ) / 5) := root_lower h L hhlo
  have hy300 : 300 ≤ (h : ℝ) ^ ((1 : ℝ) / 5) := by linarith
  have hy2L : 2 * L ^ 22 ≤ (h : ℝ) ^ ((1 : ℝ) / 5) := by linarith
  have htot := blocks_total A X f h L hL100 hkL hd1 hd2 hdX hhL hhi hy300 hy2L hgap
  have hcovR : ((testPrimes f h).card : ℝ) ≤ k +
      ((∑ p ∈ holeSet A X ×ˢ holeSet A X, (blockSet A f h p.1 p.2).card : ℕ) : ℝ) := by
    exact_mod_cast hcov
  have hmain : c * h / L ^ 2 ≤ k + k ^ 2 * (360 * 2 ^ 27 * h / L ^ 5) := by linarith
  have hhL44 : L ^ 44 ≤ (h : ℝ) := by nlinarith
  exact final_contra c h k L hc hL100 hk0 hkL (le_trans hMC hML) hhL44 hmain

end Erdos423Hofstadter
