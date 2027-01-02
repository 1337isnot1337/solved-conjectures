import Conjectures.BBKQProductMonotonicity.LogCoth

/-!
# Sums of squared sines against `log coth`

By partial summation the sum of `ell` over the factors is at least half of the sum of `log coth`
over all factors except a short block. For `θ` away from `π` the block is at the start, for
`θ = π - δ` it starts near `π / (2 δ)`.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- Partial summation with decreasing weights. -/
theorem sum_mul_le_of_partial {L a b : ℕ → ℝ} (hL : ∀ i, L (i + 1) ≤ L i) (h0 : ∀ i, 0 ≤ L i)
    (h : ∀ j, ∑ i ∈ range j, b i ≤ ∑ i ∈ range j, a i) (n : ℕ) :
    ∑ i ∈ range n, b i * L i ≤ ∑ i ∈ range n, a i * L i := by
  have key : ∀ n, L n * (∑ i ∈ range n, a i - ∑ i ∈ range n, b i) ≤
      ∑ i ∈ range n, a i * L i - ∑ i ∈ range n, b i * L i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h (n + 1)
      have h2 := mul_le_mul_of_nonneg_right (hL n) (sub_nonneg.2 h1)
      simp only [sum_range_succ] at h2 ⊢
      linarith
  have := (mul_nonneg (h0 n) (sub_nonneg.2 (h n))).trans (key n)
  linarith

theorem sum_sin_sq (θ : ℝ) (j : ℕ) : 4 * sin θ * ∑ i ∈ range j, sin (zz i * θ) ^ 2 =
    2 * j * sin θ - (sin ((2 * j + 4) * θ) - sin (4 * θ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, ih, sin_sq_eq_half_sub]
    have h1 : sin ((2 * ((j + 1 : ℕ) : ℝ) + 4) * θ) =
        sin ((2 * j + 4) * θ) + 2 * sin θ * cos (2 * (zz j * θ)) := by
      have e1 : (2 * ((j + 1 : ℕ) : ℝ) + 4) * θ = 2 * (zz j * θ) + θ := by rw [zz]; push_cast; ring
      have e2 : (2 * (j : ℝ) + 4) * θ = 2 * (zz j * θ) - θ := by rw [zz]; ring
      rw [e1, e2, sin_add, sin_sub]; ring
    rw [h1]
    push_cast
    ring

theorem sum_cos_sq (δ : ℝ) (j : ℕ) : 4 * sin δ * ∑ i ∈ range j, cos (zz i * δ) ^ 2 =
    2 * j * sin δ + (sin ((2 * j + 4) * δ) - sin (4 * δ)) := by
  have h1 := sum_sin_sq δ j
  have h2 : ∑ i ∈ range j, cos (zz i * δ) ^ 2 = j - ∑ i ∈ range j, sin (zz i * δ) ^ 2 := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    simp
  rw [h2, mul_sub, h1]
  ring

/-- The number of indices below `j` outside the block `[p, p + M)`. -/
theorem sum_block (p M j : ℕ) :
    ∑ i ∈ range j, (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) =
      1 / 2 * (min j p + (j - (p + M) : ℕ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih]
    split_ifs with h
    · rw [min_eq_right (by omega), min_eq_right (by omega), Nat.sub_eq_zero_of_le (by omega),
        Nat.sub_eq_zero_of_le (by omega), add_zero]
    · rcases lt_or_ge j p with h1 | h1
      · rw [min_eq_left (by omega), min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega),
          Nat.sub_eq_zero_of_le (by omega)]
        push_cast; ring
      · have h2 : p + M ≤ j := by omega
        rw [min_eq_right (by omega), min_eq_right (by omega), Nat.succ_sub h2]
        push_cast; ring

/-- Half of the sum of `log coth` outside the block `[p, p + M)`. -/
noncomputable def outside (p M n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) * Lc (zz i * s)

theorem Lc_zz_anti {s : ℝ} (hs : 0 < s) (i : ℕ) : Lc (zz (i + 1) * s) ≤ Lc (zz i * s) := by
  refine Lc_anti (mul_pos (zz_pos i) hs) (mul_le_mul_of_nonneg_right ?_ hs.le)
  rw [zz, zz]; push_cast; linarith

theorem Lc_zz_nonneg {s : ℝ} (hs : 0 < s) (i : ℕ) : 0 ≤ Lc (zz i * s) :=
  (Lc_pos (mul_pos (zz_pos i) hs)).le

/-- The bound for `θ` away from `π`. -/
theorem outside_le_left {s θ : ℝ} {M : ℕ} (hs : 0 < s) (hθ : 0 < θ) (hθ' : θ < π)
    (hM : 1 - sin (4 * θ) ≤ 2 * M * sin θ) (n : ℕ) :
    outside 0 M n s ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  have hS := sin_pos_of_pos_of_lt_pi hθ hθ'
  refine (sum_mul_le_of_partial (a := fun i => sin (zz i * θ) ^ 2) (Lc_zz_anti hs)
    (Lc_zz_nonneg hs) (fun j => ?_) n).trans
    (sum_le_sum fun i _ => sin_sq_mul_Lc_le (mul_pos (zz_pos i) hs))
  rw [sum_block, min_eq_right (Nat.zero_le _), zero_add, Nat.cast_zero, zero_add]
  rcases le_total j M with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [Nat.cast_sub h]
    have h1 := sum_sin_sq θ j
    have h2 := sin_le_one ((2 * j + 4) * θ)
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * sin θ by positivity)
    rw [h1]
    nlinarith

theorem sin_zz_pi_sub (i : ℕ) (δ : ℝ) : sin (zz i * (π - δ)) ^ 2 = cos (zz i * δ) ^ 2 := by
  have h1 : zz i * (π - δ) = (π / 2 - zz i * δ) + ((i + 2 : ℕ) : ℝ) * π := by
    rw [zz]; push_cast; ring
  rw [h1, sin_add_nat_mul_pi, sin_pi_div_two_sub, mul_pow, ← pow_mul, pow_mul', neg_one_sq,
    one_pow, one_mul]

/-- The bound for `θ = π - δ`. -/
theorem outside_le_right {s δ : ℝ} {p M : ℕ} (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ < π)
    (hM : 1 + sin (4 * δ) ≤ 2 * M * sin δ) (hp : p = 0 ∨ (2 * p + 8) * δ ≤ π) (n : ℕ) :
    outside p M n s ≤ ∑ i ∈ range n, ell s (π - δ) (zz i) := by
  have hS := sin_pos_of_pos_of_lt_pi hδ hδ'
  have low : ∀ j, j ≤ p → (1 : ℝ) / 2 * j ≤ ∑ i ∈ range j, cos (zz i * δ) ^ 2 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    have hp' : (2 * p + 8) * δ ≤ π := by
      rcases hp with h | h
      · omega
      · exact h
    have hj' : (j : ℝ) ≤ p := by exact_mod_cast hj
    have hj1 : (0 : ℝ) ≤ j := by positivity
    have h1 : sin (4 * δ) ≤ sin ((2 * j + 4) * δ) := by
      have h2 : (2 * j + 8) * δ ≤ π := le_trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le) hp'
      have h3 : sin ((2 * j + 4) * δ) - sin (4 * δ) = 2 * sin (j * δ) * cos ((j + 4) * δ) := by
        rw [sin_sub_sin]; ring_nf
      have h4 : 0 ≤ sin (j * δ) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      have h5 : 0 ≤ cos ((j + 4) * δ) := by
        refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
        · have : 0 ≤ (j + 4) * δ := by positivity
          linarith [pi_pos]
        · linarith
      have : 0 ≤ 2 * sin (j * δ) * cos ((j + 4) * δ) := by positivity
      linarith
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * sin δ by positivity)
    rw [sum_cos_sq]
    linarith
  refine (sum_mul_le_of_partial (a := fun i => cos (zz i * δ) ^ 2) (Lc_zz_anti hs)
    (Lc_zz_nonneg hs) (fun j => ?_) n).trans
    (sum_le_sum fun i _ => ?_)
  · rw [sum_block]
    rcases le_total j p with h | h
    · rw [min_eq_left h, Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, add_zero]
      exact low j h
    rw [min_eq_right h]
    rcases le_total j (p + M) with h' | h'
    · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, add_zero]
      refine (low p le_rfl).trans (sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _)
    · rw [Nat.cast_sub h']
      refine le_of_mul_le_mul_left ?_ (show 0 < 4 * sin δ by positivity)
      rw [sum_cos_sq]
      have := neg_one_le_sin ((2 * j + 4) * δ)
      push_cast
      nlinarith
  · rw [← sin_zz_pi_sub]
    exact sin_sq_mul_Lc_le (mul_pos (zz_pos i) hs)

/-- Half of the full sum, with the gain for small `s`, minus the block. -/
theorem le_outside {p M n : ℕ} {P s : ℝ} (hn : 36 ≤ n) (hP : 0 < P) (hP' : P ≤ 1) (hs : 0 < s)
    (hs' : n * s ≤ P) :
    1 / 2 * (n * (1 - log P + P ^ 2 / 12) - 2 * log n - 0.8) + 1 / 4 * (n - M) * log (P / (n * s)) -
      1 / 2 * ∑ i ∈ range M, Lc (zz (p + i) * (P / n)) ≤ outside p M n s := by
  have hn' : (36 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs2 : 0 < P / n := by positivity
  have hss : s ≤ P / n := by rw [le_div_iff₀ hn0]; linarith
  have hlog : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have h1 : ∀ i ∈ range n, (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) *
      (Lc (zz i * (P / n)) + 1 / 2 * log (P / (n * s))) ≤
      (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) * Lc (zz i * s) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    have hz := zz_pos i
    refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
    have h2 := Lc_scale (v := zz i * s) (w := zz i * (P / n)) (by positivity)
      (mul_le_mul_of_nonneg_left hss hz.le) (by
        rw [← mul_div_assoc, div_le_iff₀ hn0, zz]
        nlinarith)
    have e : zz i * (P / n) / (zz i * s) = P / (n * s) := by field_simp
    rwa [e] at h2
  refine le_trans ?_ (sum_le_sum h1)
  have h3 : ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) *
      (Lc (zz i * (P / n)) + 1 / 2 * log (P / (n * s))) =
      outside p M n (P / n) + 1 / 2 * log (P / (n * s)) *
        ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) := by
    rw [outside, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h4 : 1 / 2 * ((n : ℝ) - M) ≤
      ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (0 : ℝ) else 1 / 2) := by
    rw [sum_block]
    have h5 : n ≤ min n p + (n - (p + M)) + M := by omega
    have h6 : (n : ℝ) ≤ ((min n p + (n - (p + M)) + M : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast at h6 ⊢
    linarith
  have h7 : 1 / 2 * ∑ i ∈ range n, Lc (zz i * (P / n)) -
      1 / 2 * ∑ i ∈ range M, Lc (zz (p + i) * (P / n)) ≤ outside p M n (P / n) := by
    have h8 : ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (1 : ℝ) / 2 else 0) * Lc (zz i * (P / n)) ≤
        1 / 2 * ∑ i ∈ range M, Lc (zz (p + i) * (P / n)) := by
      have h9 : ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (1 : ℝ) / 2 else 0) * Lc (zz i * (P / n)) ≤
          ∑ i ∈ Ico p (p + M), (1 : ℝ) / 2 * Lc (zz i * (P / n)) := by
        simp only [ite_mul, zero_mul]
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
          mul_nonneg (by norm_num) (Lc_zz_nonneg hs2 i)
        rw [mem_filter] at hi
        exact mem_Ico.2 hi.2
      refine h9.trans (le_of_eq ?_)
      rw [sum_Ico_eq_sum_range, mul_sum, add_tsub_cancel_left]
    have h10 : outside p M n (P / n) = 1 / 2 * ∑ i ∈ range n, Lc (zz i * (P / n)) -
        ∑ i ∈ range n, (if p ≤ i ∧ i < p + M then (1 : ℝ) / 2 else 0) * Lc (zz i * (P / n)) := by
      rw [outside, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [h10]; linarith
  have h11 := le_sum_Lc hn hP hP'
  have h12 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / 2 * log (P / (n * s)) by positivity)
  rw [h3]
  nlinarith

end BBKQProductMonotonicity
