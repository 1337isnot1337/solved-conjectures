import Conjectures.BBKQProductMonotonicity.OuterLeft

/-!
# The outer arc near `π`

For `θ = π - δ` with `0 < δ ≤ π / 2` the sum of `ell` is bounded below by a multiple of `n`, with
room for the factor `√n` and a factor that is integrable in `δ`.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- The logarithmic room for `θ = π - δ`. -/
noncomputable def room (n : ℕ) (P s δ : ℝ) : ℝ :=
  log (3 / P) + log (P / (n * s)) + max 0 (2 * log (n * δ / 5))

theorem max_log_le {x y r : ℝ} (hx : 0 < x) (h : x ≤ y) (hr : 0 ≤ r) (hy : 2 * log y ≤ r) :
    max 0 (2 * log x) ≤ r := by
  have := log_le_log hx h
  exact max_le hr (by linarith)

theorem Lc_first {n : ℕ} {P : ℝ} (hP : 0 < P) (hP' : P ≤ 1) (hn : (36 : ℝ) ≤ n) (i : ℕ) :
    Lc (zz i * (P / n)) ≤ log n - log (2.5 * P) + 0.002 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have h7 := Lc_le (show 0 < 2.5 * P / n by positivity)
  have h8 : Lc (zz i * (P / n)) ≤ Lc (2.5 * P / n) := by
    refine Lc_anti (by positivity) ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [zz]
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  have h9 : (2.5 * P / n) ^ 2 ≤ 0.005 := by
    refine (pow_le_pow_left₀ (b := 2.5 / 36) (by positivity) ?_ 2).trans (by norm_num)
    rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  rw [log_div (by positivity) hn0.ne'] at h7
  linarith

/-- The part `δ ≥ 0.36`. -/
theorem outer_right_big {n : ℕ} {n0 P c e s δ d : ℝ} (h36 : 36 ≤ n0) (hn : n0 ≤ n)
    (hP : 0 < P) (hP' : P ≤ 1)
    (hd : d ≤ 1 / 2 * (1 - log P + P ^ 2 / 12) - c) (hd1 : 5 ≤ d * n0)
    (hd2 : 5 * log n0 + 0.41 + e + log (3 / P) - 1.5 * log (2.5 * P) + 2 * log 0.3142 ≤ d * n0)
    (hs : 0 < s) (hs' : n * s ≤ P) (hδ : 0.36 ≤ δ) (hδ' : δ ≤ π / 2) :
    c * n + 1 / 2 * log n + e + room n P s δ ≤ ∑ i ∈ range n, ell s (π - δ) (zz i) := by
  have hn36' : (36 : ℝ) ≤ n := h36.trans hn
  have hn36 : 36 ≤ n := by exact_mod_cast hn36'
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ0 : 0 < δ := by linarith
  have hlam : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have hσ : 0 < P / n := by positivity
  have hM : 1 + sin (4 * δ) ≤ 2 * (3 : ℕ) * sin δ := by
    have h1 : sin 0.36 ≤ sin δ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hδ' hδ
    have h2 := seven_le_sin (show (0 : ℝ) ≤ 0.36 by norm_num)
    have h3 := sin_le_one (4 * δ)
    norm_num at h2 h1 ⊢
    linarith
  have h2 := le_outside (p := 0) (M := 3) hn36 hP hP' hs hs'
  have h3 := outside_le_right hs hδ0 (by linarith [pi_pos]) hM (Or.inl rfl) n
  have h4 : 1 * log (P / (n * s)) ≤ 1 / 4 * (n - (3 : ℕ)) * log (P / (n * s)) := by
    refine mul_le_mul_of_nonneg_right ?_ hlam
    push_cast; linarith
  have h5 : ∑ i ∈ range 3, Lc (zz (0 + i) * (P / n)) ≤ 3 * (log n - log (2.5 * P) + 0.002) := by
    have h6 : ∀ i ∈ range 3, Lc (zz (0 + i) * (P / n)) ≤ log n - log (2.5 * P) + 0.002 := by
      exact fun i _ => Lc_first hP hP' hn36' (0 + i)
    refine (sum_le_sum h6).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h10 : max 0 (2 * log (n * δ / 5)) ≤ 2 * log 0.3142 + 2 * log n := by
    have e1 : 2 * log 0.3142 + 2 * log n = 2 * log (0.3142 * n) := by
      rw [log_mul (by norm_num) hn0.ne']; ring
    rw [e1]
    refine max_log_le (y := 0.3142 * n) (by positivity) ?_ ?_ le_rfl
    · rw [div_le_iff₀ (by norm_num)]
      nlinarith [pi_lt_d4]
    · have := log_nonneg (show 1 ≤ 0.3142 * (n : ℝ) by linarith)
      linarith
  have h12 := linear_ge_log (by linarith : 0 < n0) hn (show (0 : ℝ) ≤ 5 by norm_num) le_rfl hd1
  have h13 := mul_le_mul_of_nonneg_right hd hn0.le
  rw [room]
  linarith

theorem count_right_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.36) :
    ∃ M : ℕ, 1 + sin (4 * δ) ≤ 2 * M * sin δ ∧ (M : ℝ) ≤ 1.0221 / (2 * δ) + 3 := by
  have hp : 0 < δ ^ 2 := by positivity
  have hp' : δ ^ 2 ≤ 0.1296 := by nlinarith
  have h1 : 0.9784 * δ ≤ sin δ := by
    have := seven_le_sin hδ.le
    have h2 : 0 ≤ δ ^ 5 * (1 / 120 - δ ^ 2 / 5040) := mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ δ * (0.1296 - δ ^ 2) := mul_nonneg hδ.le (by linarith)
    nlinarith
  have hS : 0 < sin δ := by nlinarith
  have h2 : sin (4 * δ) ≤ 4 * sin δ := by
    have e : sin (4 * δ) = 4 * sin δ * (cos δ * cos (2 * δ)) := by
      rw [show 4 * δ = 2 * (2 * δ) by ring, sin_two_mul, sin_two_mul]; ring
    have h3 : cos δ * cos (2 * δ) ≤ 1 := by
      have := abs_le.1 (abs_cos_le_one δ)
      have h4 : |cos δ * cos (2 * δ)| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_cos_le_one δ, abs_cos_le_one (2 * δ), abs_nonneg (cos δ),
          abs_nonneg (cos (2 * δ))]
      exact (abs_le.1 h4).2
    rw [e]; nlinarith
  refine ⟨⌈(1 + sin (4 * δ)) / (2 * sin δ)⌉₊, ?_, ?_⟩
  · have := Nat.le_ceil ((1 + sin (4 * δ)) / (2 * sin δ))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · have h0 : 0 ≤ (1 + sin (4 * δ)) / (2 * sin δ) :=
      div_nonneg (by linarith [neg_one_le_sin (4 * δ)]) (by positivity)
    refine (Nat.ceil_lt_add_one h0).le.trans ?_
    have h4 : (1 + sin (4 * δ)) / (2 * sin δ) ≤ 1.0221 / (2 * δ) + 2 := by
      have h5 : (1 + sin (4 * δ)) / (2 * sin δ) ≤ 1 / (2 * sin δ) + 2 := by
        rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        linarith
      have h6 : 1 / (2 * sin δ) ≤ 1.0221 / (2 * δ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    linarith

/-- The bound for a block at `v = z P / n`. -/
def RightPiece (n0 P c e v : ℝ) : Prop :=
  ∃ V ℓ r d : ℝ, v * Lc v ≤ V ∧ Lc v ≤ ℓ ∧ 0 ≤ r ∧ 2 * log (0.3142 * P / v) ≤ r ∧
    d ≤ 1 / 2 * (1 - log P + P ^ 2 / 12) - c - 0.1628 * V / P ∧ 1.5 ≤ d * n0 ∧
    1.5 * log n0 + 0.4 + e + log (3 / P) + 1.907 * ℓ + r ≤ d * n0

/-- The bound with a block that starts at `p`. -/
theorem right_block {n p M : ℕ} {P s δ V ℓ : ℝ} (hn36' : (36 : ℝ) ≤ n)
    (hP : 0 < P) (hP' : P ≤ 1) (hs : 0 < s) (hs' : n * s ≤ P) (hδ : 0 < δ)
    (hM2 : (M : ℝ) ≤ 1.0221 / (2 * δ) + 3) (hp2 : π / (2 * δ) - 4 < p + 1)
    (h3 : outside p M n s ≤ ∑ i ∈ range n, ell s (π - δ) (zz i))
    (hV : zz p * (P / n) * Lc (zz p * (P / n)) ≤ V) (hℓ : Lc (zz p * (P / n)) ≤ ℓ) (hpn : p < n) :
    1 / 2 * (n * (1 - log P + P ^ 2 / 12) - 2 * log n - 0.8) + log (P / (n * s)) -
      (0.1628 * V / P * n + 1.907 * ℓ) ≤ ∑ i ∈ range n, ell s (π - δ) (zz i) := by
  have hn36 : 36 ≤ n := by exact_mod_cast hn36'
  have hn0 : (0 : ℝ) < n := by linarith
  have hlam : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have hσ : 0 < P / n := by positivity
  have hpi := pi_gt_d4
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hpn' : (p : ℝ) + 1 ≤ n := by exact_mod_cast hpn
  have hzp : 0 < zz p * (P / n) := mul_pos (zz_pos p) hσ
  have hL := (Lc_pos hzp).le
  have h1 : 1.0221 / (2 * δ) ≤ 0.32536 * (p + 5) := by
    have e1 : 1.0221 / (2 * δ) = 1.0221 / π * (π / (2 * δ)) := by field_simp
    have h2 : 1.0221 / π ≤ 0.32536 := by rw [div_le_iff₀ pi_pos]; linarith
    rw [e1]
    exact mul_le_mul h2 (by linarith) (by positivity) (by norm_num)
  have hMn : (M : ℝ) ≤ n - 4 := by linarith
  have h2 := le_outside (p := p) (M := M) hn36 hP hP' hs hs'
  have h4 : 1 * log (P / (n * s)) ≤ 1 / 4 * (n - M) * log (P / (n * s)) :=
    mul_le_mul_of_nonneg_right (by linarith) hlam
  have h5 : ∑ i ∈ range M, Lc (zz (p + i) * (P / n)) ≤ M * Lc (zz p * (P / n)) := by
    have h6 : ∀ i ∈ range M, Lc (zz (p + i) * (P / n)) ≤ Lc (zz p * (P / n)) := fun i _ => by
      refine Lc_anti hzp (mul_le_mul_of_nonneg_right ?_ hσ.le)
      rw [zz, zz]; push_cast
      have : (0 : ℝ) ≤ i := by positivity
      linarith
    refine (sum_le_sum h6).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have h7 : 1 / 2 * (M * Lc (zz p * (P / n))) ≤ 0.1628 * V / P * n + 1.907 * ℓ := by
    have h8 : 1 / 2 * (M : ℝ) ≤ 0.1628 * zz p + 1.907 := by rw [zz]; linarith
    have h9 := mul_le_mul_of_nonneg_right h8 hL
    have h10 : zz p * Lc (zz p * (P / n)) ≤ V / P * n := by
      have e2 : zz p * Lc (zz p * (P / n)) =
          (zz p * (P / n) * Lc (zz p * (P / n))) * (n / P) := by field_simp
      have e3 : V / P * n = V * (n / P) := by ring
      rw [e2, e3]
      exact mul_le_mul_of_nonneg_right hV (by positivity)
    have e4 : 0.1628 * V / P * n = 0.1628 * (V / P * n) := by ring
    rw [e4]
    linarith
  linarith

/-- The part `δ ≤ 0.36`. -/
theorem outer_right_small {n : ℕ} {n0 P c e s δ v0 V0 d0 : ℝ} (h36 : 36 ≤ n0) (hn : n0 ≤ n)
    (hP : 0 < P) (hP' : P ≤ 1)
    (hmid : ∀ v, v0 ≤ v → v ≤ 1.0417 * P → RightPiece n0 P c e v)
    (hV0 : ∀ v, 0 < v → v ≤ v0 → v * Lc v ≤ V0)
    (hd : d0 ≤ 1 / 2 * (1 - log P + P ^ 2 / 12) - c - 0.1628 * V0 / P) (hd1 : 5.407 ≤ d0 * n0)
    (hd2 : 5.407 * log n0 + 0.404 + e + log (3 / P) - 1.907 * log (2.5 * P) + 2 * log 0.0786 ≤
      d0 * n0)
    (hs : 0 < s) (hs' : n * s ≤ P) (hδ : 0 < δ) (hδ' : δ ≤ 0.36) :
    c * n + 1 / 2 * log n + e + room n P s δ ≤ ∑ i ∈ range n, ell s (π - δ) (zz i) := by
  have hn36' : (36 : ℝ) ≤ n := h36.trans hn
  have hn36 : 36 ≤ n := by exact_mod_cast hn36'
  have hn0 : (0 : ℝ) < n := by linarith
  have hn00 : 0 < n0 := by linarith
  have hlam : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have hσ : 0 < P / n := by positivity
  have hpi := pi_gt_d4
  have hpi' := pi_lt_d4
  obtain ⟨M, hM1, hM2⟩ := count_right_le hδ hδ'
  have hq0 : 0 ≤ π / (2 * δ) - 4 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  set p := ⌊π / (2 * δ) - 4⌋₊ with hp
  have hp1 : (p : ℝ) ≤ π / (2 * δ) - 4 := Nat.floor_le hq0
  have hp2 : π / (2 * δ) - 4 < p + 1 := Nat.lt_floor_add_one _
  have hp3 : (2 * p + 8) * δ ≤ π := by
    have h1 := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ 2 * δ by positivity)
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)] at h1
    linarith
  have h3 := outside_le_right hs hδ (by linarith) hM1 (Or.inr hp3) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hlogn : 0 ≤ log n := log_nonneg (by linarith)
  have hδp : n * δ / 5 ≤ 0.31416 * (n / (p + 4)) := by
    rw [div_le_iff₀ (by norm_num), mul_assoc, div_mul_eq_mul_div, mul_div_assoc']
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hpiece := fun {V ℓ : ℝ} => right_block (V := V) (ℓ := ℓ) hn36' hP hP' hs hs' hδ hM2 hp2 h3
  rcases le_or_gt n p with hnp | hnp
  · -- the block is beyond all factors
    have h1 : outside p M n s = outside 0 0 n s := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 := le_outside (p := 0) (M := 0) hn36 hP hP' hs hs'
    rw [← h1] at h2
    have h4 : 1 * log (P / (n * s)) ≤ 1 / 4 * (n - (0 : ℕ)) * log (P / (n * s)) := by
      refine mul_le_mul_of_nonneg_right ?_ hlam
      push_cast; linarith
    have hnp' : (n : ℝ) ≤ p := by exact_mod_cast hnp
    have h5 : max 0 (2 * log (n * δ / 5)) ≤ 0 := by
      refine max_log_le (y := 1) (by positivity) (hδp.trans ?_) le_rfl (by simp)
      have : (n : ℝ) / (p + 4) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    obtain ⟨V, ℓ, r, d, hV, hℓ, hr, -, h6, h7, h8⟩ | hv0 :=
      (le_or_gt v0 (1.0417 * P)).imp (fun h => hmid _ h le_rfl) id
    · have hv : 0 < 1.0417 * P := by positivity
      have hL := (Lc_pos hv).le
      have hℓ0 : 0 ≤ ℓ := hL.trans hℓ
      have hV00 : 0 ≤ 0.1628 * V / P := by
        have : 0 ≤ V := (mul_nonneg hv.le hL).trans hV
        positivity
      have h12 := linear_ge_log hn00 hn (show (0 : ℝ) ≤ 1.5 by norm_num) le_rfl h7
      have h13 := mul_le_mul_of_nonneg_right (h6.trans (sub_le_self _ hV00)) hn0.le
      rw [room]
      simp only [range_zero, sum_empty, mul_zero, sub_zero] at h2
      linarith
    · have hv : 0 < 1.0417 * P := by positivity
      have hV00 : 0 ≤ 0.1628 * V0 / P := by
        have : 0 ≤ V0 := (mul_nonneg hv.le (Lc_pos hv).le).trans (hV0 _ hv hv0.le)
        positivity
      have h12 := linear_ge_log hn00 hn (show (0 : ℝ) ≤ 5.407 by norm_num) le_rfl hd1
      have h13 := mul_le_mul_of_nonneg_right (hd.trans (sub_le_self _ hV00)) hn0.le
      have h14 : 0 ≤ log n + log 0.0786 := by
        rw [← log_mul hn0.ne' (by norm_num)]; exact log_nonneg (by linarith)
      have h15 : 0 ≤ log n - log (2.5 * P) := by
        rw [← log_div hn0.ne' (by positivity)]
        exact log_nonneg (by rw [one_le_div (by positivity)]; linarith)
      rw [room]
      simp only [range_zero, sum_empty, mul_zero, sub_zero] at h2
      linarith
  · have hpn' : (p : ℝ) + 1 ≤ n := by exact_mod_cast hnp
    have hzp : 0 < zz p * (P / n) := mul_pos (zz_pos p) hσ
    rcases le_total v0 (zz p * (P / n)) with hv | hv
    · obtain ⟨V, ℓ, r, d, hV, hℓ, hr, hr', h6, h7, h8⟩ := hmid _ hv (by
        rw [← mul_div_assoc, div_le_iff₀ hn0, zz]; nlinarith)
      have h1 := hpiece hV hℓ hnp
      have h5 : max 0 (2 * log (n * δ / 5)) ≤ r := by
        refine max_log_le (by positivity) (hδp.trans ?_) hr hr'
        have e1 : 0.3142 * P / (zz p * (P / n)) = 0.3142 * (n / zz p) := by
          have := zz_pos p
          field_simp
        rw [e1]
        have h9 : (n : ℝ) / (p + 4) ≤ n / zz p :=
          div_le_div_of_nonneg_left hn0.le (zz_pos p) (by rw [zz]; linarith)
        have : 0 ≤ (n : ℝ) / (p + 4) := by positivity
        linarith
      have h12 := linear_ge_log hn00 hn (show (0 : ℝ) ≤ 1.5 by norm_num) le_rfl h7
      have h13 := mul_le_mul_of_nonneg_right h6 hn0.le
      rw [room]
      linarith only [h1, h5, h12, h13, h8]
    · have h7 := Lc_first hP hP' hn36' p
      have h1 := hpiece (hV0 _ hzp hv) h7 hnp
      have h10 : max 0 (2 * log (n * δ / 5)) ≤ 2 * log 0.0786 + 2 * log n := by
        have e1 : 2 * log 0.0786 + 2 * log n = 2 * log (0.0786 * n) := by
          rw [log_mul (by norm_num) hn0.ne']; ring
        rw [e1]
        refine max_log_le (y := 0.0786 * n) (by positivity) (hδp.trans ?_) ?_ le_rfl
        · have h9 : (n : ℝ) / (p + 4) ≤ n / 4 :=
            div_le_div_of_nonneg_left hn0.le (by norm_num) (by linarith)
          linarith
        · have := log_nonneg (show 1 ≤ 0.0786 * (n : ℝ) by linarith)
          linarith
      have h12 := linear_ge_log hn00 hn (show (0 : ℝ) ≤ 5.407 by norm_num) le_rfl hd1
      have h13 := mul_le_mul_of_nonneg_right hd hn0.le
      rw [room]
      linarith only [h1, h10, h12, h13, hd2]

end BBKQProductMonotonicity
