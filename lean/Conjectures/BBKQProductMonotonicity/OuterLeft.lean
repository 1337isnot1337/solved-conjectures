import Conjectures.BBKQProductMonotonicity.SineSums

/-!
# The outer arc away from `π`

For `T / n ≤ θ ≤ π / 2` the sum of `ell` is bounded below by a multiple of `n`, with room for the
factors `√n` and `(θ / s)²`.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- A linear bound beats a logarithm from some point on. -/
theorem linear_ge_log {n n0 : ℝ} {k d ℓ : ℝ} (h0 : 0 < n0) (hn : n0 ≤ n) (hk : 0 ≤ k)
    (hℓ : log n0 ≤ ℓ) (hd : k ≤ d * n0) : k * log n ≤ k * ℓ + d * (n - n0) := by
  have hn0 := h0.trans_le hn
  have h1 : log n ≤ log n0 + (n / n0 - 1) := by
    have h2 := log_le_sub_one_of_pos (show 0 < n / n0 by positivity)
    rw [log_div hn0.ne' h0.ne'] at h2
    linarith
  have h3 : n / n0 - 1 = (n - n0) / n0 := by field_simp
  have h4 : k * ((n - n0) / n0) ≤ d * (n - n0) := by
    have : k / n0 ≤ d := by rwa [div_le_iff₀ h0]
    calc k * ((n - n0) / n0) = k / n0 * (n - n0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left hℓ _)) hk
  rw [h3] at h5
  nlinarith

/-- The sum over the first `M` factors. -/
theorem sum_first_le {M : ℕ} {σ x : ℝ} (hσ : 0 < σ) (hM : (M : ℝ) ≤ x) (hx : x * σ ≤ 0.084)
    (hσ' : σ ≤ 0.028) : ∑ i ∈ range M, Lc (zz (0 + i) * σ) ≤ x * (1.006 - log (x * σ)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp only [range_zero, sum_empty]
    have hx0 : 0 ≤ x := by simpa using hM
    rcases hx0.eq_or_lt with rfl | hx1
    · simp
    · have := log_nonpos (show 0 ≤ x * σ by positivity) (by linarith)
      exact mul_nonneg hx0 (by linarith)
  have hM1 : (0 : ℝ) < M := by exact_mod_cast hM0
  have hx0 : 0 < x := hM1.trans_le hM
  have h1 : ∀ i ∈ range M, Lc (zz (0 + i) * σ) ≤ -log ((i + 1 : ℕ) : ℝ) - log σ + 0.006 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.1 hi
    rw [zero_add]
    have hz := zz_pos i
    have h2 := Lc_le (show 0 < zz i * σ by positivity)
    have h3 : zz i * σ ≤ 0.13 := by rw [zz]; nlinarith
    have h4 : (zz i * σ) ^ 2 ≤ 0.13 ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : log ((i + 1 : ℕ) : ℝ) ≤ log (zz i) :=
      log_le_log (by positivity) (by rw [zz]; push_cast; linarith)
    rw [log_mul hz.ne' hσ.ne'] at h2
    norm_num at h4 h2 ⊢
    push_cast at h5
    linarith
  refine (sum_le_sum h1).trans ?_
  have h6 : ∑ i ∈ range M, log ((i + 1 : ℕ) : ℝ) = log (M.factorial : ℝ) := by
    rw [← log_prod (fun i _ => by positivity), ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [h6]
  have h7 := pow_div_factorial_le_exp (M : ℝ) hM1.le M
  have h8 : (M : ℝ) * log M - M ≤ log (M.factorial : ℝ) := by
    have hf : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
    have h9 := log_le_log (by positivity) h7
    rw [log_div (by positivity) hf.ne', log_pow, log_exp] at h9
    linarith
  have h10 : (M : ℝ) * (1.006 - log (M * σ)) ≤ x * (1.006 - log (x * σ)) := by
    have h11 : log (x * σ) ≤ log (M * σ) + (x / M - 1) := by
      have h12 := log_le_sub_one_of_pos (show 0 < x / M by positivity)
      have h13 : log (x / M) = log (x * σ) - log (M * σ) := by
        rw [← log_div (by positivity) (by positivity)]; congr 1; field_simp
      linarith
    have h14 : log (x * σ) ≤ -1 := by
      rw [log_le_iff_le_exp (by positivity), exp_neg]
      have := exp_one_lt_d9
      refine hx.trans (le_trans (by norm_num) (inv_anti₀ (exp_pos 1) this.le))
    have h15 : (M : ℝ) * (x / M - 1) = x - M := by field_simp
    have h16 := mul_le_mul_of_nonneg_left h11 hM1.le
    nlinarith
  rw [log_mul hM1.ne' hσ.ne'] at h10
  linarith

theorem count_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 0.325) :
    ∃ M : ℕ, 1 - sin (4 * θ) ≤ 2 * M * sin θ ∧ (M : ℝ) ≤ 1 / (2 * θ) - 0.3 := by
  have hp : 0 < θ ^ 2 := by positivity
  have hp' : θ ^ 2 ≤ 0.1057 := by nlinarith
  have h1 : θ - θ ^ 3 / 6 ≤ sin θ := by
    have := seven_le_sin hθ.le
    have h2 : 0 ≤ θ ^ 5 * (1 / 120 - θ ^ 2 / 5040) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h3 : 4 * θ - (4 * θ) ^ 3 / 6 ≤ sin (4 * θ) := by
    have := seven_le_sin (show 0 ≤ 4 * θ by positivity)
    have h2 : 0 ≤ (4 * θ) ^ 5 * (1 / 120 - (4 * θ) ^ 2 / 5040) :=
      mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have hS : 0 < sin θ := by nlinarith
  refine ⟨⌈(1 - sin (4 * θ)) / (2 * sin θ)⌉₊, ?_, ?_⟩
  · have := Nat.le_ceil ((1 - sin (4 * θ)) / (2 * sin θ))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · have h0 : 0 ≤ (1 - sin (4 * θ)) / (2 * sin θ) :=
      div_nonneg (by linarith [sin_le_one (4 * θ)]) (by positivity)
    refine (Nat.ceil_lt_add_one h0).le.trans ?_
    have h4 : (1 - sin (4 * θ)) / (2 * sin θ) ≤ 1 / (2 * θ) - 1.3 := by
      have e : 1 / (2 * θ) - 1.3 = (1 - 2.6 * θ) / (2 * θ) := by field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : (1 - 2.6 * θ) * (2 * (θ - θ ^ 3 / 6)) ≤ (1 - 2.6 * θ) * (2 * sin θ) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h6 : 0 ≤ θ ^ 2 * (2.8 - θ / 3 - (64 / 3 - 2.6 / 3) * θ ^ 2) := by
        refine mul_nonneg hp.le (by nlinarith)
      nlinarith
    linarith

theorem block_trade {x x0 K : ℝ} (hx : 0 < x) (hxx : x ≤ x0) (hK : 4 ≤ x * (K - 1)) :
    1 / 2 * (x * (K + log (x0 / x))) + 2 * log (x0 / x) ≤ 1 / 2 * (x0 * K) := by
  have h1 : log (x0 / x) ≤ (x0 - x) / x := by
    have := log_le_sub_one_of_pos (show 0 < x0 / x from div_pos (hx.trans_le hxx) hx)
    have e : x0 / x - 1 = (x0 - x) / x := by field_simp
    rwa [e] at this
  have h2 : x * ((x0 - x) / x) = x0 - x := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  have h4 : 2 * ((x0 - x) / x) ≤ 1 / 2 * ((x0 - x) * (K - 1)) := by
    rw [← mul_div_assoc, div_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_left hK (sub_nonneg.2 hxx)]
  rw [h2] at h3
  linarith

/-- The part `θ ≤ 0.325`. -/
theorem outer_left_small {n : ℕ} {n0 P c e T s θ d : ℝ} (h36 : 36 ≤ n0) (hn : n0 ≤ n)
    (hP : 0 < P) (hP' : P ≤ 1) (hT : 6 ≤ T) (hT2 : 2.606 ≤ log (2 * T / P))
    (hd : d ≤ 1 / 2 * (1 - log P + P ^ 2 / 12) - c - (1.006 + log (2 * T / P)) / (4 * T))
    (hd1 : 1.5 ≤ d * n0)
    (hd2 : 1.5 * log n0 + 0.4 + e + 2 * log (0.6 * T / P) ≤ d * n0)
    (hs : 0 < s) (hs' : n * s ≤ P) (hθ : T ≤ n * θ) (hθ' : θ ≤ 0.325) :
    c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  have hn36' : (36 : ℝ) ≤ n := h36.trans hn
  have hn36 : 36 ≤ n := by exact_mod_cast hn36'
  have hn0 : (0 : ℝ) < n := by linarith
  have hT0 : 0 < T := by linarith
  have hθ0 : 0 < θ := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hlam : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have hσ : 0 < P / n := by positivity
  have hσ' : P / n ≤ 1 / 36 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  obtain ⟨M, hM1, hM2⟩ := count_le hθ0 hθ'
  set x := 1 / (2 * θ) with hx
  have hx0 : 0 < x := by positivity
  have hxθ : θ = 1 / (2 * x) := by rw [hx]; field_simp
  have hMx : (M : ℝ) ≤ x := by linarith
  have hx1 : 1.538 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]; linarith
  set x0 := (n : ℝ) / (2 * T) with hx0'
  have hx00 : 0 < x0 := by positivity
  have hxx : x ≤ x0 := by
    rw [hx, hx0', div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have e1 : x0 * (P / n) = P / (2 * T) := by rw [hx0']; field_simp
  have hx0s : x0 * (P / n) ≤ 0.084 := by
    rw [e1, div_le_iff₀ (by positivity)]; linarith
  have h1 := sum_first_le hσ hMx ((mul_le_mul_of_nonneg_right hxx hσ.le).trans hx0s)
    (hσ'.trans (by norm_num))
  have hx0n : x0 ≤ n / 12 := by
    rw [hx0']; exact div_le_div_of_nonneg_left hn0.le (by norm_num) (by linarith)
  have hMn : (M : ℝ) ≤ n - 8 := by linarith
  have h2 := le_outside (p := 0) (M := M) hn36 hP hP' hs hs'
  have h3 := outside_le_left hs hθ0 (by linarith [pi_gt_three]) hM1 n
  have h4 : 2 * log (P / (n * s)) ≤ 1 / 4 * (n - M) * log (P / (n * s)) :=
    mul_le_mul_of_nonneg_right (by linarith) hlam
  have hsplit : log (0.6 * θ / s) =
      log (0.6 * T / P) + log (x0 / x) + log (P / (n * s)) := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    congr 1; rw [hxθ, hx0']; field_simp
  have h5 : 1 / 2 * (x * (1.006 - log (x * (P / n)))) + 2 * log (x0 / x) ≤
      1 / 2 * (x0 * (1.006 + log (2 * T / P))) := by
    have e2 : log (x * (P / n)) = -log (x0 / x) - log (2 * T / P) := by
      rw [← log_inv, inv_div, ← log_div (by positivity) (by positivity)]
      congr 1; rw [hx0']; field_simp
    rw [e2]
    have h7 := block_trade (K := 1.006 + log (2 * T / P)) hx0 hxx (by nlinarith)
    linarith
  have h12 := linear_ge_log (by linarith : 0 < n0) hn (show (0 : ℝ) ≤ 1.5 by norm_num) le_rfl hd1
  have h13 := mul_le_mul_of_nonneg_right hd hn0.le
  have h14 : (1.006 + log (2 * T / P)) / (4 * T) * n = 1 / 2 * (x0 * (1.006 + log (2 * T / P))) := by
    rw [hx0']; field_simp; ring
  rw [hsplit]
  linarith

/-- The part `θ ≥ 0.325`. -/
theorem outer_left_big {n : ℕ} {n0 P c e s θ d : ℝ} (h36 : 36 ≤ n0) (hn : n0 ≤ n)
    (hP : 0 < P) (hP' : P ≤ 1)
    (hd : d ≤ 1 / 2 * (1 - log P + P ^ 2 / 12) - c) (hd1 : 4.5 ≤ d * n0)
    (hd2 : 4.5 * log n0 + 0.41 + e + 2 * log (0.943 / P) - log (2.5 * P) ≤ d * n0)
    (hs : 0 < s) (hs' : n * s ≤ P) (hθ : 0.325 ≤ θ) (hθ' : θ ≤ π / 2) :
    c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  have hn36' : (36 : ℝ) ≤ n := h36.trans hn
  have hn36 : 36 ≤ n := by exact_mod_cast hn36'
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 < θ := by linarith
  have hlam : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have hσ : 0 < P / n := by positivity
  have hσ' : P / n ≤ 1 / 36 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hM : 1 - sin (4 * θ) ≤ 2 * (2 : ℕ) * sin θ := by
    have hmono : ∀ a, 0 ≤ a → a ≤ θ → sin a ≤ sin θ := fun a h0 h1 =>
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ' h1
    push_cast
    rcases le_total (4 * θ) π with h | h
    · have h1 := hmono 0.325 (by norm_num) hθ
      have h2 := seven_le_sin (show (0 : ℝ) ≤ 0.325 by norm_num)
      have h3 := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 4 * θ by linarith) h
      norm_num at h2 h1 ⊢
      linarith
    · have h1 := hmono 0.75 (by norm_num) (by linarith [pi_gt_three])
      have h2 := seven_le_sin (show (0 : ℝ) ≤ 0.75 by norm_num)
      have h3 := neg_one_le_sin (4 * θ)
      norm_num at h2 h1 ⊢
      linarith
  have h2 := le_outside (p := 0) (M := 2) hn36 hP hP' hs hs'
  have h3 := outside_le_left hs hθ0 (by linarith [pi_gt_three]) hM n
  have h4 : 2 * log (P / (n * s)) ≤ 1 / 4 * (n - (2 : ℕ)) * log (P / (n * s)) := by
    refine mul_le_mul_of_nonneg_right ?_ hlam
    push_cast; linarith
  have h5 : ∑ i ∈ range 2, Lc (zz (0 + i) * (P / n)) ≤ 2 * (log n - log (2.5 * P) + 0.002) := by
    rw [sum_range_succ, sum_range_one]
    have h6 : Lc (zz (0 + 1) * (P / n)) ≤ Lc (zz (0 + 0) * (P / n)) := by
      simpa using Lc_zz_anti hσ 0
    have h7 := Lc_le (show 0 < zz (0 + 0) * (P / n) from mul_pos (zz_pos _) hσ)
    have h8 : zz (0 + 0) * (P / n) = 2.5 * P / n := by rw [zz]; norm_num; ring
    have h9 : (zz (0 + 0) * (P / n)) ^ 2 ≤ (2.5 / 36) ^ 2 := by
      refine pow_le_pow_left₀ (mul_pos (zz_pos _) hσ).le ?_ 2
      rw [h8, div_le_div_iff₀ hn0 (by norm_num)]; linarith
    rw [show log (zz (0 + 0) * (P / n)) = log (2.5 * P) - log n by
      rw [h8, log_div (by positivity) hn0.ne']] at h7
    norm_num at h9 h7 h6 ⊢
    linarith
  have hsplit : log (0.6 * θ / s) ≤ log (0.943 / P) + log n + log (P / (n * s)) := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    have e1 : 0.943 / P * n * (P / (n * s)) = 0.943 / s := by field_simp
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith [pi_lt_d4]) hs.le
  have h12 := linear_ge_log (by linarith : 0 < n0) hn (show (0 : ℝ) ≤ 4.5 by norm_num) le_rfl hd1
  have h13 := mul_le_mul_of_nonneg_right hd hn0.le
  linarith

end BBKQProductMonotonicity
