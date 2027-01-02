import Conjectures.BBKQProductMonotonicity.OuterData.Far

/-!
# The bounds on the outer arc

`outer_one`, `outer_two` and `outer_three` bound the integrand for `θ ≥ 1.5 max(σ, 1 / B)` in the
cases `σ < 0.6 / B`, `0.6 / B ≤ σ ≤ 1 / A` and `1 / A < σ`.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- The pairs with `A = a - 1`, `B = b - 1` for which the saddle point argument is used. -/
def Regime (A B : ℕ) : Prop := 36 ≤ A ∧ A ≤ B ∧ (B < 4 * A → 80 ≤ A) ∧ (B < 2 * A → 120 ≤ A)

theorem half_log_le {n m : ℝ} (hm : 0 < m) (hn : m ≤ n) :
    1 / 2 * log n ≤ 1 / 2 * log m + (n - m) / (2 * m) := by
  have h := log_le_sub_one_of_pos (show 0 < n / m by have := hm.trans_le hn; positivity)
  rw [log_div (hm.trans_le hn).ne' hm.ne'] at h
  have : n / m - 1 = 2 * ((n - m) / (2 * m)) := by field_simp
  linarith

theorem outer_log_constants : 1 / 2 * log 36 ≤ 1.7919 ∧ 2 * log 1.5 ≤ 0.811 ∧
    2 * log 2.5 ≤ 1.8328 ∧ 2 * log 1.875 ≤ 1.2574 ∧ 1.7413 ≤ log 5.705 ∧ 0.4054 ≤ log 1.5 ∧
    0.3715 ≤ log 1.45 ∧ 2 * log (5 / 3) ≤ 1.0218 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : log 36 ≤ 3.5836 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith
  · have : log 1.5 ≤ 0.4055 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith
  · have : log 2.5 ≤ 0.9164 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith
  · have : log 1.875 ≤ 0.6287 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith
  · refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · have : log (5 / 3) ≤ 0.5109 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith

/-- Small angles for `s = 0.6 / B`. -/
theorem small_one {A B : ℕ} {s θ γ : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s) (hw : 0.6 ≤ B * s)
    (hγ : γ ≤ 0.0767 ∨ (80 ≤ A ∧ γ ≤ 0.1221)) (hθ : 2.5 * s ≤ θ) (hθ' : A * θ ≤ 0.8) :
    γ * A + 1 / 2 * log A + 3.51 + 2 * log (0.6 * θ / s) ≤ gain A B s θ := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  obtain ⟨c1, c2, -, -, c5, -⟩ := outer_log_constants
  have hE1 : exp (-(2 * 0.6)) ≤ 0.3012 := exp_neg_le_of_sum (Q := 1 / 0.3012) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hE3 : exp (-(6 * 0.6)) ≤ 0.02733 := exp_neg_le_of_sum (Q := 1 / 0.02733) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have h1 := sum_far_le (by exact_mod_cast hA0) hs le_rfl hw hE1 hE3
    (meanExp_le_one (x := A * s) (by positivity)) (meanExp_le_one (x := 3 * (A * s)) (by positivity)) θ
  have h2 := outer_small (κ := 0.7528) (v := 0.3334) (τ0 := 2.5)
    (X := (0.62318 + γ) * A + 1 / 2 * log A + 3.51 + 2 * log 0.6) hA hs (by norm_num) hθ hθ'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have e1 : 2 * log 0.6 + 2 * log 2.5 = 2 * log 1.5 := by
        rw [← mul_add, ← log_mul (by norm_num) (by norm_num)]; norm_num
      have e2 : (1.7413 : ℝ) ≤ log (1 + 0.7528 * 2.5 ^ 2) := by norm_num at c5 ⊢; exact c5
      have e3 := half_log_le (by norm_num) hA
      have e4 := mul_le_mul_of_nonneg_left e2 hA0.le
      rcases hγ with h | ⟨h, h'⟩
      · have := mul_le_mul_of_nonneg_right h hA0.le
        linarith
      · have h8 : (80 : ℝ) ≤ A := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_right h' hA0.le
        linarith)
  have e5 : log (0.6 * θ / s) = log 0.6 + log (θ / s) := by
    rw [mul_div_assoc, log_mul (by norm_num) (by positivity)]
  rw [gain_eq, e5]
  linarith

/-- Small angles for `s = σ ≥ 0.6 / B`. -/
theorem small_two {A B : ℕ} {s θ : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s) (hw : 0.6 ≤ B * s)
    (hθ : 1.5 * s ≤ θ) (hθB : 1.5 ≤ B * θ) (hθ' : A * θ ≤ 0.8) :
    1 / 2 * log A + 3.51 + 2 * log (θ / s) ≤ gain A B s θ := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by
    by_contra hh
    nlinarith [not_lt.1 hh]
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  obtain ⟨c1, c2, c3, c4, -, c6, c7, -⟩ := outer_log_constants
  set w := min (B * s) 1 with hwd
  have hw1 : w ≤ 1 := min_le_right _ _
  have hw2 : w ≤ B * s := min_le_left _ _
  have hw3 : 0.6 ≤ w := le_min hw (by norm_num)
  have hw0 : 0 < w := by linarith
  have hτ : 1.5 / w * s ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hw0]
    rcases le_total (B * s) 1 with h | h
    · have : w = B * s := min_eq_left h
      rw [this]
      nlinarith
    · have : w = 1 := min_eq_right h
      rw [this]; linarith
  have h1 : ∑ i ∈ range A, ell s θ (zz i + B) ≤ A * Lc w := by
    have : ∀ i ∈ range A, ell s θ (zz i + B) ≤ Lc w := fun i _ => by
      have hz := zz_pos i
      refine (ell_le_Lc (by positivity)).trans (Lc_anti hw0 (hw2.trans ?_))
      nlinarith
    simpa using sum_le_sum this
  have hL : Lc w ≤ log ((1 + w ^ 2 / 3) / w) := by
    have hS := sinh_pos_iff.2 hw0
    refine log_le_log (div_pos (cosh_pos w) hS) ?_
    rw [div_le_div_iff₀ hS hw0]; linarith [mul_cosh_le hw0.le]
  have hsq : w ^ 2 ≤ 1 := by nlinarith
  have key : ∀ R : ℝ, 0 < R → R * (1 + w ^ 2 / 3) ^ 2 ≤ w ^ 2 + 1.5824 →
      1 / 2 * log R + Lc w ≤ 1 / 2 * log (1 + 0.7033 * (1.5 / w) ^ 2) := by
    intro R hR h
    have e : 1 / 2 * log R + log ((1 + w ^ 2 / 3) / w) =
        1 / 2 * log (R * ((1 + w ^ 2 / 3) / w) ^ 2) := by
      rw [log_mul hR.ne' (by positivity), log_pow]; push_cast; ring
    have h2 : log (R * ((1 + w ^ 2 / 3) / w) ^ 2) ≤ log (1 + 0.7033 * (1.5 / w) ^ 2) := by
      refine log_le_log (by positivity) ?_
      rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← sub_nonneg]
      have : 1 + 0.7033 * 1.5 ^ 2 / w ^ 2 - R * (1 + w ^ 2 / 3) ^ 2 / w ^ 2 =
          (w ^ 2 + 1.582425 - R * (1 + w ^ 2 / 3) ^ 2) / w ^ 2 := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  have e3 := half_log_le (by norm_num) hA
  have h15 : (1.5 : ℝ) ≤ 1.5 / w := by rw [le_div_iff₀ hw0]; linarith
  have hX : A * Lc w + 1 / 2 * log A + 3.51 + 2 * log (1.5 / w) ≤
      A * (1 / 2 * log (1 + 0.7033 * (1.5 / w) ^ 2)) := by
    rcases le_total w 0.8 with h | h
    · have k1 := key 1.5 (by norm_num) (by nlinarith [sq_nonneg (w ^ 2), pow_le_pow_left₀ hw0.le h 2])
      have k2 : log (1.5 / w) ≤ log 2.5 := log_le_log (by positivity) (by
        rw [div_le_iff₀ hw0]; linarith)
      have k3 := mul_le_mul_of_nonneg_left k1 hA0.le
      have k4 := mul_le_mul_of_nonneg_left c6 hA0.le
      linarith
    · have k1 := key 1.45 (by norm_num) (by nlinarith [sq_nonneg (w ^ 2)])
      have k2 : log (1.5 / w) ≤ log 1.875 := log_le_log (by positivity) (by
        rw [div_le_iff₀ hw0]; linarith)
      have k3 := mul_le_mul_of_nonneg_left k1 hA0.le
      have k4 := mul_le_mul_of_nonneg_left c7 hA0.le
      linarith
  have hq : 2.25 ≤ (1.5 / w) ^ 2 := by nlinarith
  have h2 := outer_small (κ := 0.7033) (v := 0.5556) (τ0 := 1.5 / w)
    (X := A * Lc w + 1 / 2 * log A + 3.51) hA hs (by positivity) hτ hθ' (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith) hX
  rw [gain_eq]
  linarith

theorem Far.left {A B : ℕ} {G e t s θ γ : ℝ} (h : Far A B G e t s) (hγ : γ ≤ G)
    (h1 : t ≤ A * θ) (h2 : θ ≤ π / 2) :
    γ * A + 1 / 2 * log A + e + 2 * log (0.6 * θ / s) ≤ gain A B s θ := by
  have := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) A)
  linarith [h.1 θ h1 h2]

/-- The bound on the outer arc that is used, for `θ ≥ θ0` on the left and for `π - δ` on the
right. -/
def Outer (A B : ℕ) (γ θ0 s : ℝ) : Prop :=
  (∀ θ, θ0 ≤ θ → θ ≤ π / 2 →
    γ * A + 1 / 2 * log A + 3.51 + 2 * log (0.6 * θ / s) ≤ gain A B s θ) ∧
  ∀ δ, 0 < δ → δ ≤ π / 2 →
    γ * A + 1 / 2 * log A + 3.51 + room' A s δ ≤ gain A B s (π - δ)

theorem Far.outer {A B : ℕ} {G t s γ θ0 : ℝ} (h : Far A B G (351 / 100) t s) (hγ : γ ≤ G)
    (hs : ∀ θ, θ0 ≤ θ → A * θ < t →
      γ * A + 1 / 2 * log A + 3.51 + 2 * log (0.6 * θ / s) ≤ gain A B s θ) : Outer A B γ θ0 s := by
  refine ⟨fun θ h1 h2 => ?_, fun δ h1 h2 => ?_⟩
  · rcases lt_or_ge (A * θ) t with h3 | h3
    · exact hs θ h1 h3
    · have := h.left hγ h3 h2
      linarith
  · have := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) A)
    linarith [h.2 δ h1 h2]

/-- **The outer arc for `σ < 0.6 / B`.** Here `s = 0.6 / B`, and there is room for the factor
`e^(γ A)`, which is the cost of the change from the line `σ` to the line `s`. -/
theorem outer_one {A B : ℕ} (h : Regime A B) :
    Outer A B (0.06 * (A + B + 4) / B) (1.5 / B) (0.6 / B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hA : (36 : ℝ) ≤ A := by exact_mod_cast h1
  have hA0 : (0 : ℝ) < A := by linarith
  have hAB : (A : ℝ) ≤ B := by exact_mod_cast h2
  have hB0 : (0 : ℝ) < B := by linarith
  set s : ℝ := 0.6 / B with hsd
  set γ : ℝ := 0.06 * (A + B + 4) / B with hγd
  have hs : 0 < s := by positivity
  have hw : 3 / 5 ≤ B * s := by rw [hsd]; field_simp; norm_num
  have hp : A * s * B = 0.6 * A := by rw [hsd]; field_simp
  have hsmall : (γ ≤ 0.0767 ∨ (80 ≤ A ∧ γ ≤ 0.1221)) → ∀ θ : ℝ, 1.5 / B ≤ θ → A * θ < 4 / 5 →
      γ * A + 1 / 2 * log A + 3.51 + 2 * log (0.6 * θ / s) ≤ gain A B s θ := fun hh θ k1 k2 =>
    small_one hA hs (by linarith) hh (by
      refine le_trans (le_of_eq ?_) k1
      rw [hsd]; ring) (by linarith)
  have hlate : ∀ t : ℝ, t ≤ 2.5 * (A * s) → ∀ θ : ℝ, 1.5 / B ≤ θ → A * θ < t →
      γ * A + 1 / 2 * log A + 3.51 + 2 * log (0.6 * θ / s) ≤ gain A B s θ := by
    intro t ht θ k1 k2
    have k3 : 2.5 * (A * s) = A * (1.5 / B) := by rw [hsd]; ring
    have k4 := mul_le_mul_of_nonneg_left k1 hA0.le
    linarith
  have hγle : ∀ u : ℝ, 0.06 * (A + B + 4) ≤ u * B → γ ≤ u := fun u hu => by
    rwa [hγd, div_le_iff₀ hB0]
  rcases le_or_gt (A * s) (3 / 20) with c1 | c1
  · have hB4 : 4 * (A : ℝ) ≤ B := by nlinarith
    have g1 : γ ≤ 0.0767 := hγle _ (by linarith)
    rcases le_total (A * s) (1 / 10) with c2 | c2
    · exact (far_1a hA hs c2 hw).outer (g1.trans (by norm_num)) (hsmall (.inl g1))
    · exact (far_1b hA hs c1 c2 hw).outer (g1.trans (by norm_num)) (hsmall (.inl g1))
  have hB4 : (B : ℝ) < 4 * A := by nlinarith
  have hA80 : 80 ≤ A := h3 (by exact_mod_cast hB4)
  have hA80' : (80 : ℝ) ≤ A := by exact_mod_cast hA80
  rcases le_or_gt (A * s) (3 / 10) with c2 | c2
  · have hB2 : 2 * (A : ℝ) ≤ B := by nlinarith
    have g1 : γ ≤ 0.09151 := hγle _ (by linarith)
    exact (far_3 hA80' hs c2 c1.le hw).outer (g1.trans (by norm_num))
      (hsmall (.inr ⟨hA80, g1.trans (by norm_num)⟩))
  have hB2 : (B : ℝ) < 2 * A := by nlinarith
  have hA120 : (120 : ℝ) ≤ A := by exact_mod_cast h4 (by exact_mod_cast hB2)
  have g1 : γ ≤ 0.122 := hγle _ (by linarith)
  have c6 : A * s ≤ 3 / 5 := by nlinarith
  rcases le_total (A * s) (9 / 20) with c3 | c3
  · exact (far_7a hA120 hs c3 c2.le hw).outer (g1.trans (by norm_num))
      (hsmall (.inr ⟨hA80, g1.trans (by norm_num)⟩))
  rcases le_total (A * s) (13 / 25) with c4 | c4
  · exact (far_7b hA120 hs c4 c3 hw).outer (g1.trans (by norm_num)) (hlate _ (by linarith))
  rcases le_total (A * s) (57 / 100) with c5 | c5
  · exact (far_7c hA120 hs c5 c4 hw).outer (g1.trans (by norm_num)) (hlate _ (by linarith))
  · exact (far_7d hA120 hs c6 c5 hw).outer (g1.trans (by norm_num)) (hlate _ (by linarith))

/-- The outer arc on the line `σ`. -/
def OuterTwo (A B n : ℕ) (e θ0 σ : ℝ) : Prop :=
  (∀ θ, θ0 ≤ θ → θ ≤ π / 2 → 1 / 2 * log n + e + 2 * log (θ / σ) ≤ gain A B σ θ) ∧
  ∀ δ, 0 < δ → δ ≤ π / 2 → 1 / 2 * log n + e + 1 + room' n σ δ ≤ gain A B σ (π - δ)

theorem Far.outerTwo {A B : ℕ} {G t σ θ0 : ℝ} (h : Far A B G (351 / 100) t σ) (hσ : 0 < σ)
    (h0 : 0 < θ0) (hG : 1.0168 ≤ G * A)
    (hs : ∀ θ, θ0 ≤ θ → A * θ < t → 1 / 2 * log A + 3.505 + 2 * log (θ / σ) ≤ gain A B σ θ) :
    OuterTwo A B A 3.505 θ0 σ := by
  refine ⟨fun θ h1 h2 => ?_, fun δ h1 h2 => by linarith [h.2 δ h1 h2]⟩
  rcases lt_or_ge (A * θ) t with h3 | h3
  · exact hs θ h1 h3
  · have h4 := h.1 θ h3 h2
    obtain ⟨-, -, -, -, -, -, -, c8⟩ := outer_log_constants
    have hθ := h0.trans_le h1
    have e1 : log (0.6 * θ / σ) = log (θ / σ) - log (5 / 3) := by
      rw [← log_div (by positivity) (by norm_num)]
      congr 1
      field_simp
      norm_num
    rw [e1] at h4
    linarith

/-- **The outer arc for `0.6 / B ≤ σ ≤ 1 / A`.** -/
theorem outer_two {A B : ℕ} {σ θ0 : ℝ} (h : Regime A B) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 80)
    (hB : 0.6 ≤ B * σ) (hA1 : A * σ ≤ 1) (hθ0 : 1.5 * σ ≤ θ0) (hθB : 1.5 ≤ B * θ0) :
    OuterTwo A B A 3.505 θ0 σ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hA : (36 : ℝ) ≤ A := by exact_mod_cast h1
  have hA0 : (0 : ℝ) < A := by linarith
  have hAB : (A : ℝ) ≤ B := by exact_mod_cast h2
  have hB0 : (0 : ℝ) < B := by linarith
  have h00 : 0 < θ0 := lt_of_lt_of_le (by positivity) hθ0
  have hw : 3 / 5 ≤ B * σ := by linarith
  have hsmall : ∀ θ : ℝ, θ0 ≤ θ → A * θ < 4 / 5 →
      1 / 2 * log A + 3.505 + 2 * log (θ / σ) ≤ gain A B σ θ := fun θ k1 k2 => by
    have := small_two hA hσ hB (hθ0.trans k1) (hθB.trans (by gcongr)) (by linarith)
    linarith
  have hlate : ∀ t : ℝ, t ≤ 1.5 * (A * σ) → ∀ θ : ℝ, θ0 ≤ θ → A * θ < t →
      1 / 2 * log A + 3.505 + 2 * log (θ / σ) ≤ gain A B σ θ := by
    intro t ht θ k1 k2
    have k4 := mul_le_mul_of_nonneg_left (hθ0.trans k1) hA0.le
    linarith
  have h80 : 80 * (A * σ) ≤ A := by nlinarith
  rcases le_or_gt (A * σ) (1 / 10) with c1 | c1
  · exact (far_1a hA hσ c1 hw).outerTwo hσ h00 (by linarith) hsmall
  rcases le_or_gt (A * σ) (3 / 20) with c2 | c2
  · exact (far_1b hA hσ c2 c1.le hw).outerTwo hσ h00 (by linarith) hsmall
  rcases le_or_gt (A * σ) (1 / 5) with c3 | c3
  · exact (far_2a hA hσ c3 c2.le hw).outerTwo hσ h00 (by linarith) hsmall
  rcases le_or_gt (A * σ) (3 / 10) with c4 | c4
  · rcases lt_or_ge B (4 * A) with hB4 | hB4
    · have hA80 : (80 : ℝ) ≤ A := by exact_mod_cast h3 hB4
      exact (far_3 hA80 hσ c4 c2.le hw).outerTwo hσ h00 (by linarith) hsmall
    · have hB4' : 4 * (A : ℝ) ≤ B := by exact_mod_cast hB4
      exact (far_2b hA hσ c4 c3.le (by nlinarith)).outerTwo hσ h00 (by linarith) hsmall
  rcases le_or_gt (A * σ) (3 / 5) with c6 | c6
  · rcases lt_or_ge B (4 * A) with hB4 | hB4
    · have hA80 : (80 : ℝ) ≤ A := by exact_mod_cast h3 hB4
      rcases le_or_gt (A * σ) (9 / 20) with c5 | c5
      · exact (far_6a hA80 hσ c5 c4.le hw).outerTwo hσ h00 (by linarith) hsmall
      rcases lt_or_ge B (2 * A) with hB2 | hB2
      · have hA120 : (120 : ℝ) ≤ A := by exact_mod_cast h4 hB2
        rcases le_or_gt (A * σ) (13 / 25) with c7 | c7
        · exact (far_6c hA120 hσ c7 c5.le hw).outerTwo hσ h00 (by linarith) hsmall
        · exact (far_6d hA120 hσ c6 c7.le hw).outerTwo hσ h00 (by linarith) hsmall
      · have hB2' : 2 * (A : ℝ) ≤ B := by exact_mod_cast hB2
        exact (far_6b hA80 hσ c6 c5.le (by nlinarith)).outerTwo hσ h00 (by linarith) hsmall
    · have hB4' : 4 * (A : ℝ) ≤ B := by exact_mod_cast hB4
      exact (far_4 hA hσ c6 c4.le (by nlinarith)).outerTwo hσ h00 (by linarith) hsmall
  rcases lt_or_ge B (2 * A) with hB2 | hB2
  · have hA120 : (120 : ℝ) ≤ A := by exact_mod_cast h4 hB2
    have hABσ : A * σ ≤ B * σ := by gcongr
    rcases le_or_gt (A * σ) (7 / 10) with c7 | c7
    · exact (far_8a hA120 hσ c7 c6.le hw).outerTwo hσ h00 (by linarith) (hlate _ (by linarith))
    rcases le_or_gt (A * σ) (4 / 5) with c8 | c8
    · exact (far_8b hA120 hσ c8 c7.le (by linarith)).outerTwo hσ h00 (by linarith)
        (hlate _ (by linarith))
    · exact (far_8c hA120 hσ hA1 c8.le (by linarith)).outerTwo hσ h00 (by linarith)
        (hlate _ (by linarith))
  · have hB2' : 2 * (A : ℝ) ≤ B := by exact_mod_cast hB2
    have hABσ : 2 * (A * σ) ≤ B * σ := by nlinarith
    rcases le_or_gt (A * σ) (7 / 10) with c7 | c7
    · exact (far_5a (by linarith) hσ c7 c6.le (by linarith)).outerTwo hσ h00 (by linarith)
        (hlate _ (by linarith))
    rcases le_or_gt (A * σ) (4 / 5) with c8 | c8
    · exact (far_5b (by linarith) hσ c8 c7.le (by linarith)).outerTwo hσ h00 (by linarith)
        (hlate _ (by linarith))
    · exact (far_5c (by linarith) hσ hA1 c8.le (by linarith)).outerTwo hσ h00 (by linarith)
        (hlate _ (by linarith))

/-- **The outer arc for `1 / A < σ`**, with `n = ⌊1 / σ⌋`. -/
theorem outer_three {A B n : ℕ} {σ : ℝ} (hAB : A ≤ B) (hσ : 0 < σ)
    (hA1 : 1 ≤ A * σ) (hn : (80 : ℝ) ≤ n) (hn1 : n * σ ≤ 1) (hn2 : 1 - σ ≤ n * σ)
    (hσ' : σ ≤ 1 / 80) : OuterTwo A B n 5.3 (1.5 * σ) σ := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hw : 1 ≤ B * σ := hA1.trans (by gcongr)
  have hnA : n ≤ A := by
    have : (n : ℝ) ≤ A := le_of_mul_le_mul_right (hn1.trans hA1) hσ
    exact_mod_cast this
  have h9 := cell_9 hn hσ hn1
  have hE1 : exp (-2) ≤ 0.13534 := exp_neg_le_of_sum (Q := 1 / 0.13534) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hE3 : exp (-6) ≤ 0.0025 := exp_neg_le_of_sum (Q := 1 / 0.0025) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hC : ∀ θ, ∑ i ∈ range A, ell σ θ (zz i + B) ≤ 0.1358 * (n + 1) := by
    intro θ
    have h1 : ∀ i ∈ range A, ell σ θ (zz i + B) ≤
        0.27068 * exp (-(2 * σ * zz i)) + 0.0019 * exp (-(6 * σ * zz i)) := fun i _ => by
      have hz := zz_pos i
      have h2 : 1 + zz i * σ ≤ (zz i + B) * σ := by linarith
      have h3 : 0 < zz i * σ := by positivity
      refine (ell_le_Lc (by positivity)).trans ((Lc_anti (by positivity) h2).trans
        ((Lc_le_exp (by linarith)).trans ?_))
      have e1 : exp (-(2 * (1 + zz i * σ))) = exp (-2) * exp (-(2 * σ * zz i)) := by
        rw [← exp_add]; congr 1; ring
      have e2 : exp (-(6 * (1 + zz i * σ))) = exp (-6) * exp (-(6 * σ * zz i)) := by
        rw [← exp_add]; congr 1; ring
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_right hE1 (exp_pos (-(2 * σ * zz i))).le
      have := mul_le_mul_of_nonneg_right hE3 (exp_pos (-(6 * σ * zz i))).le
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h4 := sum_exp_zz_le A (c := 2 * σ) (by positivity)
    have h5 := sum_exp_zz_le A (c := 6 * σ) (by positivity)
    have h6 : 1 / σ ≤ n + 1 := by rw [div_le_iff₀ hσ]; linarith
    have e1 : 1 / (2 * σ) = 1 / 2 * (1 / σ) := by field_simp
    have e2 : 1 / (6 * σ) = 1 / 6 * (1 / σ) := by field_simp
    rw [e1] at h4
    rw [e2] at h5
    linarith
  have hJ : ∀ θ, ∑ i ∈ range n, ell σ θ (zz i) ≤ ∑ i ∈ range A, ell σ θ (zz i) := fun θ =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hnA) fun i _ _ => ell_nonneg _ _ _
  obtain ⟨-, -, -, -, -, -, -, c8⟩ := outer_log_constants
  refine ⟨fun θ h1 h2 => ?_, fun δ h1 h2 => ?_⟩
  · have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h1
    have h3 := h9.1 θ (by nlinarith) h2
    have e1 : log (0.6 * θ / σ) = log (θ / σ) - log (5 / 3) := by
      rw [← log_div (by positivity) (by norm_num)]
      congr 1
      field_simp
      norm_num
    rw [e1] at h3
    rw [gain_eq]
    linarith [hC θ, hJ θ]
  · have h3 := h9.2 δ h1 h2
    have e1 : room n 1 σ δ = room' n σ δ := by
      rw [room, room', ← log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
    rw [e1] at h3
    rw [gain_eq]
    linarith [hC (π - δ), hJ (π - δ)]

end BBKQProductMonotonicity
