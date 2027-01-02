import Conjectures.BBKQProductMonotonicity.Gauss
import Conjectures.BBKQProductMonotonicity.Segment
import Conjectures.BBKQProductMonotonicity.OuterArc

/-!
# The main arc for `σ ≤ 1 / A`

The integrand on the line `σ` for `0 ≤ θ ≤ 1.5 max(σ, 1 / B)`.
-/

namespace BBKQProductMonotonicity

open Real Finset

theorem continuous_psi (A B : ℕ) {σ : ℝ} (hσ : 0 < σ) : Continuous (psi A B σ) := by
  refine intervalIntegral.continuous_primitive (fun a b => Continuous.intervalIntegrable ?_ a b) 0
  exact continuous_finsetSum _ fun i _ =>
    (continuous_deficit hσ (zz_pos i)).sub (continuous_deficit hσ (zzB_pos B i))

theorem abs_psi_le_of_sum {A B : ℕ} {σ K θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ)
    (h : ∀ τ, 0 ≤ τ → τ ≤ θ →
      ∑ i ∈ range A, |deficit σ (zz i) τ - deficit σ (zz i + B) τ| ≤ K * τ ^ 2) :
    |psi A B σ θ| ≤ K * θ ^ 3 / 3 := by
  have hc : Continuous fun τ => ∑ i ∈ range A, (deficit σ (zz i) τ - deficit σ (zz i + B) τ) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_deficit hσ (zz_pos i)).sub (continuous_deficit hσ (zzB_pos B i))
  rw [psi, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hθ).trans ?_
  refine (integral_le_of_deriv (g := fun τ => K * τ ^ 2) (G := fun τ => K * τ ^ 3 / 3) hθ
    (hc.norm.intervalIntegrable _ _) (fun x _ => ?_) (by fun_prop) fun x hx => ?_).trans
      (le_of_eq (by ring))
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    exact ((h1.const_mul K).div_const 3).congr_deriv (by ring)
  · exact (norm_sum_le _ _).trans (h x hx.1.le hx.2.le)

theorem abs_psi_le {A B : ℕ} {σ K θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ)
    (h : ∀ τ, 0 ≤ τ → τ ≤ θ → ∀ i ∈ range A,
      |deficit σ (zz i) τ - deficit σ (zz i + B) τ| ≤ K * τ ^ 2) :
    |psi A B σ θ| ≤ A * K * θ ^ 3 / 3 := by
  refine abs_psi_le_of_sum hσ hθ fun τ h1 h2 => (sum_le_sum (h τ h1 h2)).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-- The upper bound for the damping for `σ ≤ 1 / B`. -/
theorem gain_le_one {A B : ℕ} (hA : 36 ≤ A) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ)
    (h : (1.0417 * A + B) * θ ≤ 0.6) :
    gain A B σ θ ≤ 0.1725 * θ ^ 2 * (A * B * (A + B + 4)) := by
  have h1 : ∀ i ∈ range A, ell σ θ (zz i) - ell σ θ (zz i + B) ≤
      0.1725 * θ ^ 2 * 3 * (((zz i + B) ^ 2 - zz i ^ 2) / 3) := fun i hi => by
    refine (ell_sub_le hσ hθ (zz_pos i) (by simp) (le_trans ?_ h)).trans (le_of_eq (by ring))
    have := zz_le hA hi
    gcongr
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← mul_sum, sum_sq_sub]; ring

theorem ell_le_sq {σ θ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ell σ θ r ≤ 1 / 2 * (θ / σ) ^ 2 * ((r * σ) ^ 2 / sinh (r * σ) ^ 2) := by
  refine ell_le.trans ?_
  have hS := sinh_pos_iff.2 (mul_pos hr hσ)
  have h1 : sin (r * θ) ^ 2 ≤ (r * θ) ^ 2 := by
    rw [← sq_abs, ← sq_abs (r * θ)]; exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
  calc 1 / 2 * (sin (r * θ) ^ 2 / sinh (r * σ) ^ 2) ≤ 1 / 2 * ((r * θ) ^ 2 / sinh (r * σ) ^ 2) := by
        gcongr
    _ = _ := by field_simp

/-- The upper bound for the damping for all `σ`. -/
theorem gain_le_two (A B : ℕ) {σ θ : ℝ} (hσ : 0 < σ) : gain A B σ θ ≤ A * (1 / 2 * (θ / σ) ^ 2) := by
  have h1 : ∀ i ∈ range A, ell σ θ (zz i) - ell σ θ (zz i + B) ≤ 1 / 2 * (θ / σ) ^ 2 := fun i _ => by
    have hx := mul_pos (zz_pos i) hσ
    have hS := sinh_pos_iff.2 hx
    have h2 : (zz i * σ) ^ 2 / sinh (zz i * σ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hx.le (self_le_sinh_iff.2 hx.le) 2
    have h3 := ell_le_sq (θ := θ) hσ (zz_pos i)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / 2 * (θ / σ) ^ 2 by positivity)
    linarith [ell_nonneg σ θ (zz i + B)]
  have := sum_le_sum h1
  rwa [sum_const, card_range, nsmul_eq_mul] at this

/-- The lower bounds for the damping, for `A μ ≤ 1`. -/
theorem gain_ge {A B : ℕ} (hA : 36 ≤ A) {σ μ θ : ℝ} (hσ : 0 < σ) (hσμ : σ ≤ μ) (hμ : A * μ ≤ 1)
    (h : σ = μ ∨ (B : ℝ) = 1 / μ) (hB : 1 / μ ≤ B) (hθ : 0 ≤ θ) :
    (θ ≤ μ → A * (0.12 * (θ / μ) ^ 2) ≤ gain A B σ θ) ∧
      (μ ≤ θ → θ ≤ 1.5 * μ → 0.1 * A ≤ gain A B σ θ) := by
  have hμ0 := hσ.trans_le hσμ
  have e : θ / μ * μ = θ := by field_simp
  have hz : ∀ i ∈ range A, zz i * μ ≤ 1.042 := fun i hi => by
    have := mul_le_mul_of_nonneg_right (zz_le hA hi) hμ0.le
    linarith
  have h' : ∀ i : ℕ, σ = μ ∨ zz i + B = zz i + 1 / μ := fun i => h.imp id fun h => by rw [h]
  constructor
  · intro h1
    have h2 : ∀ i ∈ range A, 0.12 * (θ / μ) ^ 2 ≤ ell σ θ (zz i) - ell σ θ (zz i + B) := fun i hi => by
      have := ell_sub_ge hσ hσμ (show 0 ≤ θ / μ by positivity) (by rwa [div_le_one hμ0]) (zz_pos i)
        (hz i hi) (h' i) (by linarith)
      rwa [e] at this
    have := sum_le_sum h2
    rwa [sum_const, card_range, nsmul_eq_mul] at this
  · intro h1 h1'
    have h2 : ∀ i ∈ range A, (0.1 : ℝ) ≤ ell σ θ (zz i) - ell σ θ (zz i + B) := fun i hi => by
      have := ell_sub_ge_big hσ hσμ (show 1 ≤ θ / μ by rwa [one_le_div hμ0])
        (by rwa [div_le_iff₀ hμ0]) (zz_pos i) (hz i hi) (h' i) (by linarith)
      rwa [e] at this
    have := sum_le_sum h2
    rw [sum_const, card_range, nsmul_eq_mul] at this
    rw [gain]; linarith

theorem exp_neg_bounds : exp (-3.375) ≤ 0.0343 ∧ exp (-0.75) ≤ 0.47238 ∧ exp (-3.6) ≤ 0.02733 := by
  refine ⟨exp_neg_le_of_sum (Q := 1 / 0.0343) ?_ ?_ ?_ ?_,
    exp_neg_le_of_sum (Q := 1 / 0.47238) ?_ ?_ ?_ ?_, exp_neg_le_of_sum (Q := 1 / 0.02733) ?_ ?_ ?_ ?_⟩
  all_goals norm_num [sum_range_succ, Nat.factorial]

theorem gauss_numbers_one (Y : ℝ) (hY : 2.5 ≤ Y) :
    0.564 ≤ (1 - 15 * 0.083 ^ 2 / (16 * 0.54 ^ 3)) *
      (∫ x in (0 : ℝ)..2.5, exp (-(0.54 * x ^ 2))) - ∫ x in (2.5 : ℝ)..Y, exp (-(0.12 * x ^ 2)) := by
  obtain ⟨h1, h2, -⟩ := exp_neg_bounds
  have h3 := gauss_ge (a := 0.54) (X := 2.5) (by norm_num) (by norm_num)
  have h4 := gauss_tail_le (d := 0.12) (X := 2.5) (Y := Y) (by norm_num) (by norm_num) hY
  have h5 : 2.4118 ≤ √(π / 0.54) := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by norm_num)]
    have := pi_gt_d4
    norm_num at this ⊢
    linarith
  have e1 : exp (-(0.54 * 2.5 ^ 2)) = exp (-3.375) := by norm_num
  have e2 : exp (-(0.12 * 2.5 ^ 2)) = exp (-0.75) := by norm_num
  rw [e1] at h3
  rw [e2] at h4
  norm_num at h1 h2 h3 h4 h5 ⊢
  linarith

/-- `√A e^(-0.1 A)` for `A ≥ 36`. -/
theorem sqrt_mul_exp_le {x : ℝ} (hx : 36 ≤ x) : √x * exp (-(0.1 * x)) ≤ 0.164 := by
  obtain ⟨-, -, h3⟩ := exp_neg_bounds
  have h1 : √x ≤ 6 + (x - 36) / 12 := by
    rw [sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (x - 36)]
  have h2 : exp (-(0.1 * x)) ≤ 0.02733 / (1 + 0.1 * (x - 36)) := by
    have e : exp (-(0.1 * x)) = exp (-3.6) * exp (-(0.1 * (x - 36))) := by
      rw [← exp_add]; congr 1; ring
    have h4 : exp (-(0.1 * (x - 36))) ≤ 1 / (1 + 0.1 * (x - 36)) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp (0.1 * (x - 36))])
    rw [e]
    calc _ ≤ 0.02733 * (1 / (1 + 0.1 * (x - 36))) := mul_le_mul h3 h4 (exp_pos _).le (by norm_num)
      _ = _ := by ring
  refine (mul_le_mul h1 h2 (exp_pos _).le (by linarith)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith

theorem Regime.ratio {A B : ℕ} (h : Regime A B) :
    ∃ W, (1.0417 * A + B : ℝ) ≤ W * B ∧ W ^ 4 ≤ 1.9 * √A ∧ 0 ≤ W ∧ W * 2.5 ≤ 0.58 * √A ∧ W ≤ 2.05 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hA : (36 : ℝ) ≤ A := by exact_mod_cast h1
  have hAB : (A : ℝ) ≤ B := by exact_mod_cast h2
  have hs : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ A → r ≤ √A := fun r _ hr => le_sqrt_of_sq_le hr
  rcases lt_or_ge B (4 * A) with hB | hB
  · rcases lt_or_ge B (2 * A) with hB' | hB'
    · have h5 : (120 : ℝ) ≤ A := by exact_mod_cast h4 hB'
      have := hs 10.95 (by norm_num) (by norm_num; linarith)
      exact ⟨2.0417, by linarith, by norm_num; linarith, by norm_num, by norm_num; linarith,
        by norm_num⟩
    · have h5 : (80 : ℝ) ≤ A := by exact_mod_cast h3 hB
      have h6 : 2 * (A : ℝ) ≤ B := by exact_mod_cast hB'
      have := hs 8.94 (by norm_num) (by norm_num; linarith)
      exact ⟨1.5209, by linarith, by norm_num; linarith, by norm_num, by norm_num; linarith,
        by norm_num⟩
  · have h6 : 4 * (A : ℝ) ≤ B := by exact_mod_cast hB
    have := hs 6 (by norm_num) (by norm_num; linarith)
    exact ⟨1.2605, by linarith, by norm_num; linarith, by norm_num, by norm_num; linarith,
      by norm_num⟩

/-- **The main arc for `A σ ≤ 1`.** -/
theorem main_arc_small {A B : ℕ} (h : Regime A B) {σ : ℝ} (hσ : 0 < σ) (hA1 : A * σ ≤ 1) :
    0.48 * (max σ (1 / B) / √A) ≤ ∫ θ in (0 : ℝ)..(1.5 * max σ (1 / B)),
      exp (-gain A B σ θ) * cos (psi A B σ θ) := by
  obtain ⟨W, w1, w2, w0, w3, w4⟩ := h.ratio
  have h1 := h.1
  have hA : (36 : ℝ) ≤ A := by exact_mod_cast h.1
  have hA0 : (0 : ℝ) < A := by linarith
  have hAB : (A : ℝ) ≤ B := by exact_mod_cast h.2.1
  have hB0 : (0 : ℝ) < B := by linarith
  set μ := max σ (1 / B) with hμd
  have hσμ : σ ≤ μ := le_max_left _ _
  have hBμ : 1 / B ≤ μ := le_max_right _ _
  have hμ0 : 0 < μ := hσ.trans_le hσμ
  have hμB : 1 / μ ≤ B := by
    rw [div_le_iff₀ hμ0]
    rwa [div_le_iff₀ hB0, mul_comm] at hBμ
  have hAμ : A * μ ≤ 1 := by
    rw [hμd, mul_max_of_nonneg _ _ hA0.le]
    refine max_le hA1 ?_
    rw [mul_one_div, div_le_one hB0]; exact hAB
  have hμc : σ = μ ∨ (B : ℝ) = 1 / μ := by
    rcases max_choice σ (1 / (B : ℝ)) with h | h
    · left; rw [hμd, h]
    · right; rw [hμd, h, one_div_one_div]
  have hsA : 6 ≤ √A := le_sqrt_of_sq_le (by norm_num; exact h1)
  have hsA0 : 0 < √A := by linarith
  have hsq : √A ^ 2 = A := sq_sqrt hA0.le
  have hsq3 : √A ^ 3 = A * √A := by rw [pow_succ, hsq]
  set l := μ / √A with hl
  have hl0 : 0 < l := by positivity
  have hg := fun θ (hθ : 0 ≤ θ) => gain_ge h1 hσ hσμ hAμ hμc hμB hθ
  have hdiv : ∀ x, l * x / μ = x / √A := fun x => by rw [hl]; field_simp
  refine le_trans ?_ (main_arc_ge (D := gain A B σ) (ψ := psi A B σ) (l := l) (μ := μ) (a := 0.54)
    (b := 0.083) (d := 0.12) (X := 2.5) (L := 0.1 * A) (continuous_gain A B hσ)
    (continuous_psi A B hσ) hl0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_)
  · have h2 := gauss_numbers_one (μ / l) (by
      rw [hl, div_div_cancel₀ hμ0.ne']; linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hl0.le
    have h4 := mul_le_mul_of_nonneg_left (sqrt_mul_exp_le hA) hl0.le
    have h5 : l * √A = μ := by rw [hl]; field_simp
    rw [← mul_assoc, h5] at h4
    linarith
  · rw [hl, mul_div_assoc', div_le_iff₀ hsA0]
    nlinarith
  · intro x hx hx'
    have hθ : 0 ≤ l * x := by positivity
    rcases hμc with hc | hc
    · have e : l * x / σ = x / √A := by rw [← hdiv]; rw [hc]
      constructor
      · refine (gain_le_two A B hσ).trans ?_
        rw [e, div_pow, hsq]
        have : (A : ℝ) * (1 / 2 * (x ^ 2 / A)) = 1 / 2 * x ^ 2 := by field_simp
        rw [this]
        nlinarith [sq_nonneg x]
      · have h2 : ∀ τ i, |deficit σ (zz i) τ - deficit σ (zz i + B) τ| ≤ 1 / σ ^ 3 * τ ^ 2 := by
          intro τ i
          have key : ∀ r, 0 < r → 0 ≤ deficit σ r τ ∧ deficit σ r τ ≤ 1 / σ ^ 3 * τ ^ 2 := by
            intro r hr
            refine ⟨deficit_nonneg hσ hr τ, (deficit_le hσ hr τ).trans ?_⟩
            have := gthree_le_one (mul_pos hr hσ)
            calc _ ≤ τ ^ 2 / σ ^ 3 * 1 := by gcongr
              _ = _ := by ring
          have k1 := key _ (zz_pos i)
          have k2 := key _ (zzB_pos B i)
          rw [abs_le]
          constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
        refine (abs_psi_le hσ hθ fun τ _ _ i _ => h2 τ i).trans ?_
        have e2 : A * (1 / σ ^ 3) * (l * x) ^ 3 / 3 = A * (l * x / σ) ^ 3 / 3 := by field_simp
        rw [e2, e, div_pow, hsq3]
        have e3 : A * (x ^ 3 / (A * √A)) / 3 = x ^ 3 * (1 / (3 * √A)) := by field_simp
        rw [e3, mul_comm (0.083 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
    · have hμe : μ = 1 / B := by rw [hc, one_div_one_div]
      have hle : l * x = x / (B * √A) := by rw [hl, hμe]; field_simp
      have hW : (1.0417 * A + B) * (l * x) ≤ 0.58 := by
        calc (1.0417 * A + B) * (l * x) ≤ W * B * (l * x) := by gcongr
          _ = W * x / √A := by rw [hle]; field_simp
          _ ≤ W * 2.5 / √A := by gcongr
          _ ≤ 0.58 := by rw [div_le_iff₀ hsA0]; exact w3
      constructor
      · refine (gain_le_one h1 hσ hθ (hW.trans (by norm_num))).trans ?_
        have e1 : 0.1725 * (l * x) ^ 2 * (A * B * (A + B + 4)) =
            0.1725 * ((A + B + 4) / B) * x ^ 2 := by
          rw [hle, div_pow, mul_pow, hsq]; field_simp
        rw [e1]
        have : (A + B + 4 : ℝ) / B ≤ 2.12 := by rw [div_le_iff₀ hB0]; linarith
        nlinarith [sq_nonneg x]
      · have hσB : σ * B ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hσμ hB0.le
          rwa [hμe, one_div, inv_mul_cancel₀ hB0.ne'] at this
        have h2 : ∀ τ, 0 ≤ τ → τ ≤ l * x → ∀ i ∈ range A,
            |deficit σ (zz i) τ - deficit σ (zz i + B) τ| ≤ 0.13 * (W ^ 4 * B ^ 3) * τ ^ 2 := by
          intro τ h3 h4 i hi
          have h5 : zz i + B ≤ W * B := by linarith [zz_le h1 hi]
          have h6 := zzB_pos B i
          have h7 : (zz i + B) * τ ≤ 0.58 := by
            refine le_trans ?_ hW
            have := zz_le h1 hi
            gcongr
          refine (abs_deficit_sub_le hσ (zz_pos i) (by simp) h3 ?_ h7).trans ?_
          · calc (zz i + B) * σ ≤ W * B * σ := by gcongr
              _ = W * (σ * B) := by ring
              _ ≤ W * 1 := by gcongr
              _ ≤ _ := by linarith
          · calc 0.13 * σ * τ ^ 2 * (zz i + B) ^ 4 ≤ 0.13 * σ * τ ^ 2 * (W * B) ^ 4 := by gcongr
              _ = 0.13 * (W ^ 4 * B ^ 3) * τ ^ 2 * (σ * B) := by ring
              _ ≤ 0.13 * (W ^ 4 * B ^ 3) * τ ^ 2 * 1 := by gcongr
              _ = _ := by ring
        refine (abs_psi_le hσ hθ h2).trans ?_
        have e2 : A * (0.13 * (W ^ 4 * B ^ 3)) * (l * x) ^ 3 / 3 =
            x ^ 3 * (0.13 * W ^ 4 / (3 * √A)) := by
          rw [hle, div_pow, mul_pow, hsq3]; field_simp
        rw [e2, mul_comm (0.083 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
  · intro x hx hx'
    have h2 := (hg (l * x) (by positivity)).1 hx'
    rw [hdiv, div_pow, hsq] at h2
    have : (A : ℝ) * (0.12 * (x ^ 2 / A)) = 0.12 * x ^ 2 := by field_simp
    linarith
  · intro θ k1 k2
    exact (hg θ (hμ0.le.trans k1)).2 k1 k2

end BBKQProductMonotonicity
