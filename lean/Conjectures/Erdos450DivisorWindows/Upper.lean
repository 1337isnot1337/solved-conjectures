import Conjectures.Erdos450DivisorWindows.UpperCases

/-!
# The upper bound of (1)

`marked_count_upper`: assuming Ford's divisor-log sum, there are absolute `C` and `ℓ₀` such
that every window `(u, u+y]` contains at most `C y F(H)` marked integers whenever
`log H ≥ ℓ₀`, where `H = min(n, y/n)` and `F = densityOrder`.  The proof takes `ℓ = log H`,
the prime cutoff `P = ⌊e^{ℓ/1000}⌋`, and `A₀ = B₀ = e^{ℓ/8}` in `card_marked_le`.
-/

namespace Erdos450DivisorWindows

open Finset

theorem marked_count_upper (hF : FordDivisorLogSum) : ∃ C ℓ0 : ℝ, 0 < C ∧ 6 ≤ ℓ0 ∧
    ∀ n y u : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      ((((Finset.Ioc u (u + y)).filter (Marked n)).card : ℕ) : ℝ) ≤
        C * y * densityOrder (windowScale n y) := by
  classical
  obtain ⟨C6, hC6, hloc⟩ := local_bound
  obtain ⟨K1, hK1, z0, hz0, hsm⟩ := smooth_sum_le hF
  obtain ⟨CB, hCB, hB⟩ := sum_logpow_loglog_le
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz0R : (16 : ℝ) ≤ z0 := by exact_mod_cast hz0
  set c3 := (z0 : ℝ) * fordPhi z0 / Real.log 2 with hc3
  have hc30 : 0 ≤ c3 :=
    div_nonneg (mul_nonneg (by positivity) (fordPhi_nonneg (exp_one_le_sixteen.trans hz0R))) hl2.le
  refine ⟨8000 * C6 * K1 + 576 * C6 * K1 * (CB + 4 * c3) + 160,
    max 4000000 (1000 * Real.log (2 * z0)), by positivity,
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro n y u hn hy hℓ
  set H := windowScale n y with hH
  set ℓ := Real.log H with hℓdef
  have hℓ1 : 4000000 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓz : 1000 * Real.log (2 * z0) ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ6 : 6 ≤ ℓ := by linarith
  have hℓpos : 1 < ℓ := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hH0 : 0 < H := lt_min hnR (div_pos hyR hnR)
  have hHexp : Real.exp ℓ = H := Real.exp_log hH0
  have hexpn : Real.exp ℓ ≤ n := by rw [hHexp]; exact min_le_left _ _
  have hnH : (n : ℝ) * Real.exp ℓ ≤ y := by
    rw [hHexp]
    have : H ≤ (y : ℝ) / n := min_le_right _ _
    rw [le_div_iff₀ hnR] at this
    linarith
  -- thresholds
  set A0 := Real.exp (ℓ / 8) with hA0
  have hA01 : 1 < A0 := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (ℓ / 8))
  have hAA : A0 * A0 = Real.exp (ℓ / 4) := by rw [hA0, ← Real.exp_add]; congr 1; ring
  set T1 := ⌊A0 * A0⌋₊ with hT1
  have hT1le : (T1 : ℝ) ≤ Real.exp (ℓ / 4) := by
    rw [← hAA]; exact Nat.floor_le (by positivity)
  -- the prime cutoff
  set P := ⌊Real.exp (ℓ / 1000)⌋₊ with hP
  have hPle : (P : ℝ) ≤ Real.exp (ℓ / 1000) := Nat.floor_le (Real.exp_pos _).le
  have hPge : Real.exp (ℓ / 1000) / 2 ≤ P := half_le_floor (Real.one_le_exp (by linarith))
  have hz0pos : (0 : ℝ) < 2 * z0 := by positivity
  have hz0P : z0 ≤ P := by
    have h1 : 2 * (z0 : ℝ) ≤ Real.exp (ℓ / 1000) := by
      rw [← Real.exp_log hz0pos]; exact Real.exp_le_exp.2 (by linarith)
    have : (z0 : ℝ) ≤ P := by linarith
    exact_mod_cast this
  have hP2 : 2 ≤ P := by omega
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hlogP_le : Real.log P ≤ ℓ := by
    have := Real.log_le_log hPpos hPle
    rw [Real.log_exp] at this
    linarith
  have hlogP_ge : ℓ / 2000 ≤ Real.log P := by
    have h1 := Real.log_le_log (by positivity) hPge
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hloglogP : Real.log ℓ / 2 ≤ Real.log (Real.log P) := by
    have h1 := Real.log_le_log (by positivity) hlogP_ge
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h2 : 2 * Real.log 2000 ≤ Real.log ℓ := by
      have e : Real.log ((2000 : ℝ) ^ 2) = 2 * Real.log 2000 := by
        rw [Real.log_pow]; norm_num
      rw [← e]
      exact Real.log_le_log (by norm_num) (by norm_num; linarith)
    linarith
  have hF0 : 0 ≤ Fl ℓ := (Fl_pos hℓpos).le
  -- the decomposition
  have hdec := card_marked_le n u y P hA01.le hA01.le
  -- exceptional integers
  have hE : ((P : ℝ) + 1) * ((y : ℝ) / A0 + 1) ≤ 160 * y * Fl ℓ := by
    have hP1 : (P : ℝ) + 1 ≤ 2 * Real.exp (ℓ / 1000) := by
      have := Real.one_le_exp (show 0 ≤ ℓ / 1000 by linarith); linarith
    have hAy : A0 ≤ y := by
      have h1 : A0 ≤ Real.exp ℓ := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp ℓ ≤ (n : ℝ) * Real.exp ℓ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.exp_pos ℓ]
      linarith
    have hy1 : (y : ℝ) / A0 + 1 ≤ 2 * ((y : ℝ) / A0) := by
      have : 1 ≤ (y : ℝ) / A0 := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have hexp : Real.exp (ℓ / 1000) / A0 ≤ 10 / ℓ := by
      rw [hA0, ← Real.exp_sub]
      have h1 : Real.exp (ℓ / 1000 - ℓ / 8) ≤ Real.exp (-(ℓ / 10)) := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg] at h1
      have h2 : ℓ / 10 ≤ Real.exp (ℓ / 10) := by
        have := Real.add_one_le_exp (ℓ / 10); linarith
      refine h1.trans ?_
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    have h10 : 10 / ℓ ≤ 40 * Fl ℓ := by
      have := inv_le_four_F hℓpos
      calc 10 / ℓ = 10 * (1 / ℓ) := by ring
        _ ≤ 10 * (4 * Fl ℓ) := by gcongr
        _ = 40 * Fl ℓ := by ring
    calc ((P : ℝ) + 1) * ((y : ℝ) / A0 + 1) ≤ (2 * Real.exp (ℓ / 1000)) * (2 * ((y : ℝ) / A0)) := by
          gcongr
      _ = 4 * y * (Real.exp (ℓ / 1000) / A0) := by ring
      _ ≤ 4 * y * (40 * Fl ℓ) := by gcongr; exact hexp.trans h10
      _ = 160 * y * Fl ℓ := by ring
  -- the first case
  have h1 : ∑ a ∈ caseOneSet P T1, ((localSet n u y P a).card : ℝ) ≤
      8000 * C6 * K1 * y * Fl ℓ := by
    have hc := caseOne_le hC6 hloc (n := n) (y := y) (u := u) (T1 := T1) hP2 (hsm P hz0P)
      (by
        intro a ha
        rw [caseOneSet, Finset.mem_filter, Finset.mem_Icc] at ha
        have haR : (a : ℝ) ≤ Real.exp (3 * ℓ / 8) := by
          have : (a : ℝ) ≤ T1 := by exact_mod_cast ha.1.2
          refine this.trans (hT1le.trans (Real.exp_le_exp.2 (by linarith)))
        exact local_conds hℓ6 haR hPle hexpn hnH)
    have hcmp := F_compare hℓpos hlogP_ge hloglogP
    calc _ ≤ C6 * K1 * y * Fl (Real.log P) := hc
      _ ≤ C6 * K1 * y * (8000 * Fl ℓ) := by gcongr
      _ = 8000 * C6 * K1 * y * Fl ℓ := by ring
  -- the second case
  have h2 : ∑ p ∈ Nat.primesLE P, ∑ e ∈ expSet p T1 A0, ∑ b ∈ caseTwoSet p T1 A0,
      ((localSet n u y p (b * p ^ e)).card : ℝ) ≤ 576 * C6 * K1 * (CB + 4 * c3) * y * Fl ℓ := by
    have hlA : Real.log A0 = ℓ / 8 := by rw [hA0, Real.log_exp]
    have hstep : ∀ p ∈ Nat.primesLE P, ∑ e ∈ expSet p T1 A0, ∑ b ∈ caseTwoSet p T1 A0,
        ((localSet n u y p (b * p ^ e)).card : ℝ) ≤
          (576 * C6 * K1 * y / ℓ) * (fordPhi (max p z0 : ℕ) / (p * Real.log p)) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE hp
      have hpP := Nat.le_of_mem_primesLE hp
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hc := caseTwo_prime_le hC6 hloc (n := n) (y := y) (u := u) (T1 := T1) (A0 := A0)
        (S := K1 * fordPhi (max p z0 : ℕ)) hpp hA01
        (fun T hT => hsm (max p z0) (le_max_right _ _) T
          (fun t ht => ⟨(hT t ht).1, (hT t ht).2.mono (le_max_left _ _)⟩))
        (by
          intro e he b hb
          rw [expSet, Finset.mem_filter] at he
          rw [caseTwoSet, Finset.mem_filter, Finset.mem_Icc] at hb
          have hbR : (b : ℝ) ≤ Real.exp (ℓ / 4) := by
            have : (b : ℝ) ≤ T1 := by exact_mod_cast hb.1.2
            exact this.trans hT1le
          have haR : ((b * p ^ e : ℕ) : ℝ) ≤ Real.exp (3 * ℓ / 8) := by
            push_cast
            calc (b : ℝ) * (p : ℝ) ^ e ≤ Real.exp (ℓ / 4) * A0 := by
                  gcongr; exact he.2.le
              _ = Real.exp (3 * ℓ / 8) := by rw [hA0, ← Real.exp_add]; congr 1; ring
          have hzR : (p : ℝ) ≤ Real.exp (ℓ / 1000) :=
            le_trans (by exact_mod_cast hpP) hPle
          exact local_conds hℓ6 haR hzR hexpn hnH)
      refine hc.trans (le_of_eq ?_)
      rw [hlA]
      field_simp
      ring
    calc _ ≤ ∑ p ∈ Nat.primesLE P,
          (576 * C6 * K1 * y / ℓ) * (fordPhi (max p z0 : ℕ) / (p * Real.log p)) :=
          Finset.sum_le_sum hstep
      _ = (576 * C6 * K1 * y / ℓ) *
          ∑ p ∈ Nat.primesLE P, fordPhi (max p z0 : ℕ) / (p * Real.log p) := by
          rw [Finset.mul_sum]
      _ ≤ (576 * C6 * K1 * y / ℓ) *
          (c3 + CB * ℓ ^ theta / Real.log ℓ ^ ((3 : ℝ) / 2)) := by
          gcongr
          exact prime_sum_le hB hz0 hℓpos hlogP_le
      _ = 576 * C6 * K1 * y * (c3 * (1 / ℓ) +
            CB * (ℓ ^ theta / Real.log ℓ ^ ((3 : ℝ) / 2) / ℓ)) := by
          field_simp
      _ = 576 * C6 * K1 * y * (c3 * (1 / ℓ) + CB * Fl ℓ) := by
          rw [theta_div_eq (by linarith)]
      _ ≤ 576 * C6 * K1 * y * (c3 * (4 * Fl ℓ) + CB * Fl ℓ) := by
          gcongr; exact inv_le_four_F hℓpos
      _ = 576 * C6 * K1 * (CB + 4 * c3) * y * Fl ℓ := by ring
  rw [densityOrder_eq]
  calc _ ≤ _ := hdec
    _ ≤ 160 * y * Fl ℓ + 8000 * C6 * K1 * y * Fl ℓ +
          576 * C6 * K1 * (CB + 4 * c3) * y * Fl ℓ := add_le_add (add_le_add hE h1) h2
    _ = (8000 * C6 * K1 + 576 * C6 * K1 * (CB + 4 * c3) + 160) * y * Fl ℓ := by ring

end Erdos450DivisorWindows
