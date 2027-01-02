import Conjectures.BBKQProductMonotonicity.MainArcLarge
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The saddle point bound

`y_ge` and `y_nonneg` are the results of the saddle point argument. They hold for the coefficients
with index at least `6400` in the lower half.
-/

namespace BBKQProductMonotonicity

open Real Finset BbkNonnegativeNumerators

theorem exp_rest_bounds : exp (-3.51) ≤ 0.0299 ∧ exp (-3.505) ≤ 0.0301 ∧ exp (-4.505) ≤ 0.0111 ∧
    exp (-5.3) ≤ 0.00502 ∧ exp (-6.3) ≤ 0.00186 := by
  refine ⟨exp_neg_le_of_sum (Q := 1 / 0.0299) ?_ ?_ ?_ ?_, exp_neg_le_of_sum (Q := 1 / 0.0301) ?_ ?_ ?_ ?_,
    exp_neg_le_of_sum (Q := 1 / 0.0111) ?_ ?_ ?_ ?_, exp_neg_le_of_sum (Q := 1 / 0.00502) ?_ ?_ ?_ ?_,
    exp_neg_le_of_sum (Q := 1 / 0.00186) ?_ ?_ ?_ ?_⟩
  all_goals norm_num [sum_range_succ, Nat.factorial]

/-- The contour integral from the bounds for the three parts. -/
theorem integral_ge {A B n : ℕ} {σ s μ μ' t γ e1 e2 m g : ℝ} (hσ : 0 < σ) (hσs : σ ≤ s)
    (ht : dphi A B σ = t) (hn : (36 : ℝ) ≤ n) (hμ : 0 < μ) (hμ1 : 1.5 * μ ≤ π / 2) (hμ' : 0 < μ')
    (hγ : A * B * (A + B + 4) / 6 * (s - σ) ^ 2 ≤ γ * A)
    (hm : m ≤ ∫ θ in (0 : ℝ)..(1.5 * μ), exp (-gain A B σ θ) * cos (psi A B σ θ))
    (hg : ∫ x in σ..s, ‖F A B t (x + (1.5 * μ : ℝ) * Complex.I)‖ ≤
      Er A B σ * exp (-(t * σ)) * g)
    (h1 : ∀ θ, 1.5 * μ ≤ θ → θ ≤ π / 2 →
      γ * A + 1 / 2 * log n + e1 + 2 * log (θ / μ') ≤ gain A B s θ)
    (h2 : ∀ δ, 0 < δ → δ ≤ π / 2 →
      γ * A + 1 / 2 * log n + e2 + room' n s δ ≤ gain A B s (π - δ)) :
    Er A B σ * exp (-(t * σ)) *
      (m - g - (exp (-e1) * μ' ^ 2 / (1.5 * μ) + exp (-e2) * (10 / 3 * s)) / √n) ≤
      ∫ θ in (0 : ℝ)..π, (F A B t (s + θ * Complex.I)).re := by
  have hs := hσ.trans_le hσs
  have hM : 0 < Er A B σ * exp (-(t * σ)) := mul_pos (Er_pos A B hσ) (exp_pos _)
  refine le_trans ?_ (contour A B hσ hσs (c := 1.5 * μ) (by linarith [pi_pos]))
  have h3 : ∫ θ in (0 : ℝ)..(1.5 * μ), (F A B t (σ + θ * Complex.I)).re =
      Er A B σ * exp (-(t * σ)) *
        ∫ θ in (0 : ℝ)..(1.5 * μ), exp (-gain A B σ θ) * cos (psi A B σ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => re_F hσ ht θ
  have h4 : ∫ θ in (1.5 * μ)..π, ‖F A B t (s + θ * Complex.I)‖ ≤ Er A B σ * exp (-(t * σ)) *
      ∫ θ in (1.5 * μ)..π, exp (γ * A) * exp (-gain A B s θ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hc := continuous_gain A B hs
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
      ((continuous_F A B t (sinh_line_ne_zero hs)).norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    rw [norm_F A B hs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((Er_le A B hσ hσs ht).trans ?_) (exp_pos _).le
    gcongr
  have h5 := rest_le hn hs (by positivity) hμ1 hμ' h1 h2
  have h6 := mul_le_mul_of_nonneg_left hm hM.le
  have h7 := mul_le_mul_of_nonneg_left h5 hM.le
  rw [h3]
  linarith

/-- **The saddle point bound** for real `t`. -/
theorem saddle_bound {A B : ℕ} (h : Regime A B) {κ : ℝ} (hκ : κ ≤ 0.3)
    (hκ' : A ≤ 80 ∨ κ ≤ 0.02) {σ t : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 80)
    (ht : dphi A B σ = t) :
    Er A B σ * exp (-(t * σ)) * (κ / (B * √A)) ≤
      ∫ θ in (0 : ℝ)..π, (F A B t ((max σ (0.6 / B) : ℝ) + θ * Complex.I)).re := by
  have hM : 0 < Er A B σ * exp (-(t * σ)) := mul_pos (Er_pos A B hσ) (exp_pos _)
  obtain ⟨c1, c2, c3, c4, c5⟩ := exp_rest_bounds
  have h1 := h.1
  have hA : (36 : ℝ) ≤ A := by exact_mod_cast h.1
  have hA0 : (0 : ℝ) < A := by linarith
  have hAB : (A : ℝ) ≤ B := by exact_mod_cast h.2.1
  have hB0 : (0 : ℝ) < B := by linarith
  have hsA : 6 ≤ √A := le_sqrt_of_sq_le (by norm_num; exact h1)
  have hsA0 : 0 < √A := by linarith
  have hπ := pi_gt_three
  have hB1 : 1 / (B : ℝ) ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hκB : κ / (B * √A) ≤ 0.3 / (B * √A) := by gcongr
  rcases lt_or_ge σ (0.6 / B) with hσB | hσB
  · rw [max_eq_right hσB.le]
    have hσ1 : σ ≤ 1 / B := hσB.le.trans (div_le_div_of_nonneg_right (by norm_num) hB0.le)
    have hA1 : A * σ ≤ 1 := by
      have : A * σ ≤ B * (1 / B) := by gcongr
      rwa [mul_one_div_cancel hB0.ne'] at this
    have hm := main_arc_small h hσ hA1
    rw [max_eq_right hσ1] at hm
    obtain ⟨o1, o2⟩ := outer_one h
    have e0 : (1.5 : ℝ) * (1 / B) = 1.5 / B := by ring
    have hmain := integral_ge (n := A) (μ := 1 / B) (μ' := 1 / B) (e1 := 3.51) (e2 := 3.51)
      (γ := 0.06 * (A + B + 4) / B)
      (g := exp (0.06 * (A + B + 4) / B * A - 0.33 * A) * (0.6 / B)) hσ hσB.le ht hA
      (by positivity) (by linarith) (by positivity) ?_ hm ?_ ?_ o2
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) hmain
      have k1 : exp (0.06 * (A + B + 4) / B * A - 0.33 * A) ≤ 0.164 / √A := by
        have k2 : 0.06 * (A + B + 4) / B ≤ (0.1221 : ℝ) := by
          rw [div_le_iff₀ hB0]
          have h4 := h.2.2.2
          rcases lt_or_ge B (2 * A) with h5 | h5
          · have : (120 : ℝ) ≤ A := by exact_mod_cast h4 h5
            linarith
          · have : 2 * (A : ℝ) ≤ B := by exact_mod_cast h5
            linarith
        rw [le_div_iff₀ hsA0, mul_comm]
        refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hsA0.le) (sqrt_mul_exp_le hA)
        have := mul_le_mul_of_nonneg_right k2 hA0.le
        linarith
      have k3 : exp (0.06 * (A + B + 4) / B * A - 0.33 * A) * (0.6 / B) ≤ 0.164 / √A * (0.6 / B) := by
        gcongr
      have k4 : (exp (-3.51) * (1 / B) ^ 2 / (1.5 * (1 / B)) + exp (-3.51) * (10 / 3 * (0.6 / B))) /
          √A = exp (-3.51) * (8 / 3) / (B * √A) := by field_simp; ring
      have k5 : exp (-3.51) * (8 / 3) / (B * √A) ≤ 0.0299 * (8 / 3) / (B * √A) := by gcongr
      have k6 : 0.3 / (B * √A) = 0.48 * (1 / B / √A) - 0.18 / (B * √A) := by field_simp; ring
      have k7 : 0.164 / √A * (0.6 / B) + 0.0299 * (8 / 3) / (B * √A) =
          (0.164 * 0.6 + 0.0299 * (8 / 3)) / (B * √A) := by field_simp
      have k8 : (0.164 * 0.6 + 0.0299 * (8 / 3)) / (B * √A) ≤ 0.18 / (B * √A) := by
        gcongr; norm_num
      rw [k4]
      linarith
    · calc A * B * (A + B + 4) / 6 * (0.6 / B - σ) ^ 2 ≤ A * B * (A + B + 4) / 6 * (0.6 / B) ^ 2 := by
            have : (0.6 / B - σ) ^ 2 ≤ (0.6 / B) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 2
            gcongr
        _ = _ := by field_simp; ring
    · rw [e0]
      exact segment_le h1 h.2.1 hσ hσB.le ht
    · intro θ k1 k2
      have := o1 θ (by linarith) k2
      have e : 0.6 * θ / (0.6 / B) = θ / (1 / B) := by field_simp
      rwa [e] at this
  rw [max_eq_left hσB]
  have hBσ : 0.6 ≤ B * σ := by rwa [div_le_iff₀ hB0, mul_comm] at hσB
  have hseg : ∀ μ : ℝ, ∫ x in σ..σ, ‖F A B t (x + (1.5 * μ : ℝ) * Complex.I)‖ ≤
      Er A B σ * exp (-(t * σ)) * 0 := fun μ => by simp
  rcases le_or_gt (A * σ) 1 with hA1 | hA1
  · set μ := max σ (1 / B) with hμd
    have hσμ : σ ≤ μ := le_max_left _ _
    have hBμ : 1 / B ≤ μ := le_max_right _ _
    have hμ0 : 0 < μ := hσ.trans_le hσμ
    obtain ⟨o1, o2⟩ := outer_two h hσ hσ' hBσ hA1 (θ0 := 1.5 * μ) (by linarith) (by
      rw [div_le_iff₀ hB0] at hBμ
      linarith)
    have hmain := integral_ge (n := A) (μ := μ) (μ' := σ) (e1 := 3.505) (e2 := 4.505)
      (γ := 0) (g := 0) hσ le_rfl ht hA hμ0 (by
        have : μ ≤ 1 / 36 := max_le (hσ'.trans (by norm_num)) hB1
        linarith) hσ (by simp) (main_arc_small h hσ hA1) (hseg μ)
      (fun θ k1 k2 => by linarith [o1 θ k1 k2]) (fun δ k1 k2 => by linarith [o2 δ k1 k2])
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) hmain
    have k1 : exp (-3.505) * σ ^ 2 / (1.5 * μ) ≤ 0.0301 * μ := by
      rw [div_le_iff₀ (by positivity)]
      have : σ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hσ.le hσμ 2
      calc exp (-3.505) * σ ^ 2 ≤ 0.0301 * μ ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg μ]
    have k2 : exp (-4.505) * (10 / 3 * σ) ≤ 0.0111 * (10 / 3 * μ) := by gcongr
    have k3 : (exp (-3.505) * σ ^ 2 / (1.5 * μ) + exp (-4.505) * (10 / 3 * σ)) / √A ≤
        0.07 * μ / √A := by
      refine div_le_div_of_nonneg_right ?_ hsA0.le
      linarith
    have k4 : 0.3 / (B * √A) = 0.3 * (1 / B) / √A := by field_simp
    have k5 : 0.3 * (1 / B) / √A ≤ 0.3 * μ / √A := by gcongr
    have k6 : 0.48 * (μ / √A) - 0.07 * μ / √A = 0.41 * μ / √A := by ring
    have k7 : 0.3 * μ / √A ≤ 0.41 * μ / √A := by gcongr; norm_num
    linarith
  · have hκ2 : κ ≤ 0.02 := by
      refine hκ'.resolve_left fun h80 => absurd hA1 (not_lt.2 ?_)
      have : (A : ℝ) ≤ 80 := by exact_mod_cast h80
      nlinarith
    set n := ⌊1 / σ⌋₊ with hnd
    have hn1 : n * σ ≤ 1 := by
      have := Nat.floor_le (show 0 ≤ 1 / σ by positivity)
      rwa [le_div_iff₀ hσ] at this
    have hn2 : 1 - σ ≤ n * σ := by
      have := (Nat.lt_floor_add_one (1 / σ)).le
      rw [div_le_iff₀ hσ] at this
      linarith
    have hn : (80 : ℝ) ≤ n := by
      have : 80 ≤ n := Nat.le_floor (by rw [le_div_iff₀ hσ]; push_cast; linarith)
      exact_mod_cast this
    have hnA : n ≤ A := by
      have : (n : ℝ) ≤ A := le_of_mul_le_mul_right (hn1.trans hA1.le) hσ
      exact_mod_cast this
    have hB1' : 1 ≤ B * σ := hA1.le.trans (by gcongr)
    obtain ⟨o1, o2⟩ := outer_three h.2.1 hσ hA1.le hn hn1 hn2 hσ'
    have hmain := integral_ge (n := n) (μ := σ) (μ' := σ) (e1 := 5.3) (e2 := 6.3)
      (γ := 0) (g := 0) hσ le_rfl ht (by linarith) hσ (by linarith) hσ (by simp)
      (main_arc_large hnA hσ hσ' hn hn1 hn2 hB1') (hseg σ)
      (fun θ k1 k2 => by linarith [o1 θ k1 k2]) (fun δ k1 k2 => by linarith [o2 δ k1 k2])
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) hmain
    have hsσ : 0 < √σ := sqrt_pos.2 hσ
    have hsn : 0 < √n := sqrt_pos.2 (by linarith)
    have k1 : 0.99 ≤ √n * √σ := by
      rw [← sqrt_mul (by positivity)]
      exact le_sqrt_of_sq_le (by norm_num; linarith)
    have k2 : 1 ≤ √A * √σ := by
      rw [← sqrt_mul (by positivity)]
      exact le_sqrt_of_sq_le (by norm_num; linarith)
    have k3 : exp (-5.3) * σ ^ 2 / (1.5 * σ) = exp (-5.3) * (2 / 3 * σ) := by field_simp; norm_num
    have k4 : (exp (-5.3) * σ ^ 2 / (1.5 * σ) + exp (-6.3) * (10 / 3 * σ)) / √n ≤
        0.0098 * (σ * √σ) := by
      rw [k3, div_le_iff₀ hsn]
      have k5 : exp (-5.3) * (2 / 3 * σ) + exp (-6.3) * (10 / 3 * σ) ≤
          0.00502 * (2 / 3 * σ) + 0.00186 * (10 / 3 * σ) := by gcongr
      have k6 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 0.0098 * σ by positivity)
      linarith
    have k5 : κ / (B * √A) ≤ 0.02 * (σ * √σ) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 * 1 ≤ (B * σ) * (√A * √σ) := mul_le_mul hB1' k2 zero_le_one (by positivity)
      linarith
    have k6 : 0 < σ * √σ := by positivity
    linarith

theorem continuous_integral_F (A B : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun t : ℝ => ∫ θ in (0 : ℝ)..π, (F A B t (s + θ * Complex.I)).re := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 π
  have h0 := continuous_F A B 0 (sinh_line_ne_zero hs)
  have e : ∀ (t : ℝ) (u : ℂ), F A B t u = F A B 0 u * Complex.exp (-(t * u)) := fun t u => by
    simp [F]
  have h1 : Continuous fun p : ℝ × ℝ => (F A B 0 (s + p.2 * Complex.I) *
      Complex.exp (-((p.1 : ℂ) * (s + p.2 * Complex.I)))).re :=
    Complex.continuous_re.comp ((h0.comp continuous_snd).mul (by fun_prop))
  refine h1.congr fun p => ?_
  simp only [Function.uncurry]
  rw [← e]

/-- The bound for the contour integral without the saddle point. -/
theorem exists_line {A B : ℕ} (h : Regime A B) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 0.3)
    (hκ' : A ≤ 80 ∨ κ ≤ 0.02) {t : ℝ} (ht : 0 ≤ t) (ht' : t + 6400 ≤ A * B) :
    ∃ s : ℝ, 0 < s ∧ (∏ i ∈ range A, (zz i + B) / zz i) * exp (-(t / 80)) * (κ / (B * √A)) ≤
      ∫ θ in (0 : ℝ)..π, (F A B t (s + θ * Complex.I)).re := by
  have hA : (36 : ℝ) ≤ A := by exact_mod_cast h.1
  have hA0 : (0 : ℝ) < A := by linarith
  have hAB : (A : ℝ) ≤ B := by exact_mod_cast h.2.1
  have hB0 : (0 : ℝ) < B := by linarith
  have hAn : 0 < A := by exact_mod_cast hA0
  have hP : 0 < ∏ i ∈ range A, (zz i + B) / zz i :=
    prod_pos fun i _ => div_pos (zzB_pos B i) (zz_pos i)
  have hc : 0 ≤ κ / (B * √A) := by positivity
  have key : ∀ t' : ℝ, 0 < t' → ∀ σ, 0 < σ → σ ≤ 1 / 80 → dphi A B σ = t' →
      (∏ i ∈ range A, (zz i + B) / zz i) * exp (-(t' / 80)) * (κ / (B * √A)) ≤
        ∫ θ in (0 : ℝ)..π, (F A B t' ((max σ (0.6 / B) : ℝ) + θ * Complex.I)).re := by
    intro t' ht0 σ hσ hσ' hd
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hc) (saddle_bound h hκ hκ' hσ hσ' hd)
    refine mul_le_mul (prod_le_Er A B hσ) (exp_le_exp.2 ?_) (exp_pos _).le (Er_pos A B hσ).le
    have := mul_le_mul_of_nonneg_left hσ' ht0.le
    linarith
  rcases ht.eq_or_lt with rfl | ht0
  · have hB80 : (80 : ℝ) ≤ B := by nlinarith
    have hs : (0 : ℝ) < 0.6 / B := by positivity
    have hs' : (0.6 : ℝ) / B ≤ 1 / 80 := by rw [div_le_iff₀ hB0]; linarith
    refine ⟨0.6 / B, hs, ?_⟩
    have hd := dphi_pos hAn (by exact_mod_cast hB0 : 0 < B) hs
    have h1 : ∀ t' ∈ Set.Ioo 0 (dphi A B (0.6 / B)),
        (∏ i ∈ range A, (zz i + B) / zz i) * exp (-(t' / 80)) * (κ / (B * √A)) ≤
        ∫ θ in (0 : ℝ)..π, (F A B t' ((0.6 / B : ℝ) + θ * Complex.I)).re := by
      intro t' ht'
      obtain ⟨σ, hσ, hσ', h2⟩ := exists_saddle hAn ht'.1 hs ht'.2.le
      have h3 := key t' ht'.1 σ hσ (hσ'.trans hs') h2
      rwa [max_eq_right hσ'] at h3
    have hl : Continuous fun t' : ℝ =>
        (∏ i ∈ range A, (zz i + B) / zz i) * exp (-(t' / 80)) * (κ / (B * √A)) := by fun_prop
    exact le_of_tendsto_of_tendsto ((hl.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((continuous_integral_F A B hs).tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hd) h1)
  · have h1 : t ≤ dphi A B (1 / 80) := by
      have := dphi_ge A B (v := 1 / 80) (by norm_num)
      norm_num at this ⊢
      linarith
    obtain ⟨σ, hσ, hσ', h2⟩ := exists_saddle hAn ht0 (by norm_num) h1
    exact ⟨_, lt_max_of_lt_left hσ, key t ht0 σ hσ hσ' h2⟩

/-- **The saddle point bound for the coefficients.** -/
theorem y_ge {A B m t : ℕ} (h : Regime A B) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 0.3)
    (hκ' : A ≤ 80 ∨ κ ≤ 0.02) (hm : m + t = A * B) (hm' : 6400 ≤ m) :
    (∏ i ∈ range A, (zz i + B) / zz i) * exp (-(t / 80)) * (κ / (B * √A)) ≤
      y (A + 1) (B + 1) m * π := by
  have e : ((m : ℝ) + t) = A * B := by exact_mod_cast hm
  have hm1 : (6400 : ℝ) ≤ m := by exact_mod_cast hm'
  obtain ⟨s, hs, h1⟩ := exists_line h hκ0 hκ hκ' (t := t) (by positivity) (by linarith)
  rwa [y_eq_integral A B m hm hs (sinh_line_ne_zero hs)]

theorem y_nonneg {A B m : ℕ} (h : Regime A B) (hm : m ≤ A * B) (hm' : 6400 ≤ m) :
    0 ≤ y (A + 1) (B + 1) m := by
  have h1 := y_ge h (κ := 0) le_rfl (by norm_num) (.inr (by norm_num)) (Nat.add_sub_cancel' hm) hm'
  have hP : 0 < ∏ i ∈ range A, (zz i + B) / zz i :=
    prod_pos fun i _ => div_pos (zzB_pos B i) (zz_pos i)
  have h2 : (0 : ℝ) ≤ y (A + 1) (B + 1) m * π := le_trans (by positivity) h1
  exact_mod_cast nonneg_of_mul_nonneg_left h2 pi_pos

end BBKQProductMonotonicity
