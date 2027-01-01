import Conjectures.ExcursionCoverage.Core

/-! # The sharp lower estimate for the normalized pieces -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- The law of `(y - a) / a` for the tilted small pieces. -/
noncomputable def tz (k : ℕ) (τ s a : ℝ) : Measure ℝ :=
  ((rest k τ).withDensity fun y => ENNReal.ofReal (Real.exp (s * y))).map fun y => (y - a) / a

lemma lintegral_tz (k : ℕ) (τ s a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂tz k τ s a = ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) * f ((y - a) / a) ∂rest k τ := by
  have h : Measurable fun y : ℝ => (y - a) / a := by fun_prop
  rw [tz, lintegral_map hf h]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hf.comp h)

lemma E_tz (k : ℕ) (τ : ℝ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) * ψ ((y - a * H) / a)) =
      ENNReal.ofReal (Real.exp (-(a * s))) *
      ∫⁻ z, G (T (a * s)) (k - 1) (fun t => ψ (z - t.sum)) ∂tz k τ s a := by
  have hf := isFinite_T (θ := a * s) (by positivity)
  rw [E_tilt k τ hs ha (φ := fun v => ψ (v / a)) (hψ.comp (by fun_prop)), lintegral_tz]
  · simp only [mul_div_cancel_left₀ _ ha.ne']
  · refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin (k - 1) → ℝ) => ψ (p.1 - (ms p.2).sum)) ?_
    exact hψ.comp (measurable_fst.sub ((measurable_sum_ms _).comp measurable_snd))

set_option maxHeartbeats 600000 in
/-- The sharp lower bound, when the `k`th largest piece is a small part of the total. -/
lemma core_lower {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ c > 0, ∃ k0 : ℕ, ∀ x ∈ Icc x0 x1, ∀ k : ℕ, k0 ≤ k → ∀ τ : ℝ, 0 < τ → τ < 1 → k * τ ≤ 1 →
      ENNReal.ofReal (c * w x k) ≤ E k τ (ev (ax x)) := by
  obtain ⟨s1, δ, e, C, θ0, θ1, m, hs1, hδ, he, hC, hθ0, hθ1, hm, hall⟩ := setup h0 h01 h1
  have ha0 := ax_pos h0 (h01.trans_lt h1)
  set D := s1 * Real.exp s1 / δ with hD
  have hD0 : 0 < D := by positivity
  -- the constant in the concentration estimate
  set R := Real.exp (C * e ^ 2) * Real.exp D * (1 / m) * Real.exp θ1 with hR
  have hR0 : 0 < R := by positivity
  set A := (Real.log (8 * R) ⊔ 1) / (e * ax x0) with hA
  have hA0 : 0 < A := by
    have : 0 < Real.log (8 * R) ⊔ 1 := lt_of_lt_of_le one_pos le_sup_right
    positivity
  have hAR : 2 * R * Real.exp (-(e * (ax x0 * A))) ≤ 1 / 4 := by
    have h2 : e * (ax x0 * A) = Real.log (8 * R) ⊔ 1 := by rw [hA]; field_simp
    have h3 : Real.exp (-(e * (ax x0 * A))) ≤ (8 * R)⁻¹ := by
      rw [h2, ← Real.exp_log (by positivity : 0 < (8 * R)⁻¹), Real.log_inv]
      exact Real.exp_le_exp.2 (neg_le_neg le_sup_left)
    calc _ ≤ 2 * R * (8 * R)⁻¹ := by gcongr
      _ = _ := by field_simp; norm_num
  obtain ⟨c, hc, k0, hlow⟩ := smooth_lower (θ1 := θ1) hA0
  refine ⟨Real.exp (-θ1) * (c * (Real.exp (-D) * Real.exp (-θ1))), by positivity, k0 + 1,
    fun x hx k hk τ hτ hτ1 hkτ => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk1
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hax := ax_pos hx'.1 hx'.2
  have hax0 := ax_mono h0.le hx.1 hx'.2
  obtain ⟨s, hs, hss1, hθ0', hθ1', hB, hmF, hmρ, hρ, hh⟩ := hall x hx
  set a := ax x with ha
  set θ := a * s with hθ
  have hθp : 0 < θ := hθ0.trans_le hθ0'
  have hρ0 : 0 < rho x := hm.trans_le hmρ
  have hF := F_pos hθp.le
  have hF1 := F_le_one hθp.le
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkp
  have hBt := Mt_le hτ hτ1 hs.le hδ hB
  have hkc : ((k - 1 : ℕ) : ℝ) + 1 = k := by rw [Nat.cast_sub hk1]; push_cast; ring
  -- comparison of the truncated transform with the full one
  have hlowM : Real.exp (-D) * (1 / (1 - B s)) ^ k ≤ (1 / (1 - Bt τ s)) ^ k := by
    have e1 : Real.exp (-(D * τ)) * (1 / (1 - B s)) ≤ 1 / (1 - Bt τ s) := by
      have h2 := (Bt_bounds hτ hτ1 hs.le).2
      have h3 : 0 < 1 - B s := by linarith
      have h4 : 0 < 1 - Bt τ s := one_div_pos.1 hBt.1
      have h5 : 1 - Bt τ s ≤ (1 - B s) * (1 + D * τ) := by
        have h6 : s * Real.exp s * τ ≤ δ * (D * τ) := by
          calc _ ≤ s1 * Real.exp s1 * τ := by gcongr
            _ = _ := by rw [hD]; field_simp
        have h7 : δ * (D * τ) ≤ (1 - B s) * (D * τ) := by gcongr; linarith
        linarith
      rw [mul_one_div, div_le_div_iff₀ h3 h4, one_mul]
      calc _ ≤ Real.exp (-(D * τ)) * ((1 - B s) * (1 + D * τ)) := by gcongr
        _ ≤ Real.exp (-(D * τ)) * ((1 - B s) * Real.exp (D * τ)) := by
            gcongr; linarith [Real.add_one_le_exp (D * τ)]
        _ = (1 - B s) * (Real.exp (-(D * τ)) * Real.exp (D * τ)) := by ring
        _ = _ := by rw [← Real.exp_add]; simp
    calc _ ≤ Real.exp (-(D * τ)) ^ k * (1 / (1 - B s)) ^ k := by
          gcongr
          · exact pow_nonneg (by have : 0 < 1 - B s := by linarith
                                 positivity) _
          · rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
            nlinarith
      _ = (Real.exp (-(D * τ)) * (1 / (1 - B s))) ^ k := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by have : 0 < 1 - B s := by linarith
                                    positivity) e1 k
  -- the total mass
  set m0 := (1 / (1 - Bt τ s)) ^ k * (F θ ^ (k - 1) * Real.exp (-θ)) with hm0
  have hm0p : 0 < m0 := by have := hBt.1; positivity
  have hmass : E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H))) = ENNReal.ofReal m0 :=
    E_exp hk1 hτ hτ1 hs.le (by linarith) hθp.le
  have hmlow : Real.exp (-D) * Real.exp (-θ) * rho x ^ k ≤ m0 := by
    have h3 : F θ ^ k ≤ F θ ^ (k - 1) := pow_le_pow_of_le_one hF.le hF1 (by omega)
    have h4 : 0 < 1 - B s := by linarith
    calc _ = (Real.exp (-D) * (1 / (1 - B s)) ^ k) * (F θ ^ k * Real.exp (-θ)) := by
          rw [← hρ, div_pow, div_pow, one_pow]; ring
      _ ≤ _ := by rw [hm0]; have := hBt.1; gcongr
  -- exponential moments on both sides
  have hside : ∀ h, |h| = e / √k →
      E k τ (fun y H => ENNReal.ofReal (Real.exp ((s + h) * y - a * (s + h) * H))) ≤
        ENNReal.ofReal (R * m0) := by
    intro h hh1
    have hhe : |h| ≤ e := by
      rw [hh1]; refine div_le_self he.le (Real.one_le_sqrt.2 (by exact_mod_cast hk1))
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hh h hhe
    rw [E_exp hk1 hτ hτ1 g1 (by linarith) g3]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBh := Mt_le hτ hτ1 g1 hδ g2
    have hFh := F_pos g3
    have hh2 : h ^ 2 * k = e ^ 2 := by
      rw [← sq_abs, hh1, div_pow, Real.sq_sqrt hkp.le]; field_simp
    have h3 : (F (a * (s + h)) / (1 - B (s + h))) ^ k ≤ rho x ^ k * Real.exp (C * e ^ 2) := by
      calc _ ≤ (rho x * Real.exp (C * h ^ 2)) ^ k := by
            refine pow_le_pow_left₀ (div_nonneg hFh.le (by linarith)) (g6.trans ?_) k
            gcongr; linarith [Real.add_one_le_exp (C * h ^ 2)]
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, ← hh2]; ring_nf
    have h4 : F (a * (s + h)) ^ (k - 1) ≤ F (a * (s + h)) ^ k * (1 / m) := by
      rw [mul_one_div, le_div_iff₀ hm]
      calc _ ≤ F (a * (s + h)) ^ (k - 1) * F (a * (s + h)) := by gcongr
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk1]
    have h5 : Real.exp (-(a * (s + h))) ≤ Real.exp θ1 * Real.exp (-θ) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h6 : -(a * h) ≤ a * |h| := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le h) hax.le; linarith
      rw [hθ]; linarith
    have h7 : 0 < 1 - B (s + h) := by linarith
    calc _ ≤ (1 / (1 - B (s + h))) ^ k * ((F (a * (s + h)) ^ k * (1 / m)) *
          (Real.exp θ1 * Real.exp (-θ))) := by
          refine mul_le_mul (pow_le_pow_left₀ hBh.1.le hBh.2 k) ?_ (by positivity) (by positivity)
          gcongr
      _ = (F (a * (s + h)) / (1 - B (s + h))) ^ k * (1 / m) * Real.exp θ1 * Real.exp (-θ) := by
          rw [div_pow, div_pow, one_pow]; ring
      _ ≤ rho x ^ k * Real.exp (C * e ^ 2) * (1 / m) * Real.exp θ1 * Real.exp (-θ) := by gcongr
      _ = R * (Real.exp (-D) * Real.exp (-θ) * rho x ^ k) := by
          have : Real.exp D * Real.exp (-D) = 1 := by rw [← Real.exp_add]; simp
          calc _ = rho x ^ k * Real.exp (C * e ^ 2) * (1 / m) * Real.exp θ1 * Real.exp (-θ) *
                (Real.exp D * Real.exp (-D)) := by rw [this, mul_one]
            _ = _ := by rw [hR]; ring
      _ ≤ _ := by gcongr
  -- concentration
  have hfin := isFinite_T hθp.le
  have hexpm : ∀ b : ℝ, Measurable (Function.uncurry fun y H : ℝ =>
      ENNReal.ofReal (Real.exp (b * y - a * b * H))) := fun b => by
    unfold Function.uncurry; fun_prop
  have htail : E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
      (if |(y - a * H) / a| ≤ A * √k then 0 else 1)) ≤ ENNReal.ofReal (1 / 4 * m0) := by
    have hp1 := hside (e / √k) (abs_of_pos (by positivity))
    have hp2 := hside (-(e / √k)) (by rw [abs_neg]; exact abs_of_pos (by positivity))
    calc _ ≤ E k τ (fun y H => ENNReal.ofReal (Real.exp (-(e * (a * A)))) *
          (ENNReal.ofReal (Real.exp ((s + e / √k) * y - a * (s + e / √k) * H)) +
          ENNReal.ofReal (Real.exp ((s + -(e / √k)) * y - a * (s + -(e / √k)) * H)))) := by
          refine E_mono k τ fun y H => ?_
          split_ifs with h
          · simp
          · push Not at h
            rw [mul_one, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_add, ← Real.exp_add, ← Real.exp_add]
            have h2 : e * (a * A) ≤ e / √k * |y - a * H| := by
              rw [abs_div, abs_of_pos hax, lt_div_iff₀ hax] at h
              calc _ = e / √k * (A * √k * a) := by field_simp
                _ ≤ _ := by gcongr
            have id1 : (s + e / √k) * y - a * (s + e / √k) * H =
                s * y - a * s * H + e / √k * (y - a * H) := by ring
            have id2 : (s + -(e / √k)) * y - a * (s + -(e / √k)) * H =
                s * y - a * s * H + e / √k * -(y - a * H) := by ring
            rw [id1, id2]
            rcases abs_cases (y - a * H) with ⟨h3, -⟩ | ⟨h3, -⟩
            · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              rw [h3] at h2; linarith
            · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
              rw [h3] at h2; linarith
      _ ≤ ENNReal.ofReal (Real.exp (-(e * (a * A)))) * (ENNReal.ofReal (R * m0) +
          ENNReal.ofReal (R * m0)) := by
          have hadd : Measurable (Function.uncurry fun y H : ℝ =>
              ENNReal.ofReal (Real.exp ((s + e / √k) * y - a * (s + e / √k) * H)) +
              ENNReal.ofReal (Real.exp ((s + -(e / √k)) * y - a * (s + -(e / √k)) * H))) :=
            (hexpm (s + e / √k)).add (hexpm (s + -(e / √k)))
          rw [E_const_mul k τ _ hadd, E_add k τ (hexpm (s + e / √k))]
          gcongr
      _ = ENNReal.ofReal (2 * R * Real.exp (-(e * (a * A))) * m0) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          refine le_trans ?_ hAR
          gcongr
  have mb : Measurable fun v : ℝ => if |v| ≤ A * √k then (0 : ℝ≥0∞) else 1 :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have hsplit : ENNReal.ofReal m0 = E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
      (if |(y - a * H) / a| ≤ A * √k then 1 else 0)) +
      E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
      (if |(y - a * H) / a| ≤ A * √k then 0 else 1)) := by
    rw [← hmass, ← E_add k τ]
    · congr 1; ext y H; split_ifs <;> simp
    · refine (hexpm s).mul ((meas_box _).comp ?_)
      fun_prop
  have hbox : ENNReal.ofReal (3 / 4 * m0) ≤ E k τ (fun y H => ENNReal.ofReal
      (Real.exp (s * y - a * s * H)) * (if |(y - a * H) / a| ≤ A * √k then 1 else 0)) := by
    have h2 : ENNReal.ofReal (3 / 4 * m0) + ENNReal.ofReal (1 / 4 * m0) ≤ E k τ (fun y H =>
        ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
        (if |(y - a * H) / a| ≤ A * √k then 1 else 0)) + ENNReal.ofReal (1 / 4 * m0) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show 3 / 4 * m0 + 1 / 4 * m0 = m0 by ring, hsplit]
      gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  -- pass to the smoothed sums
  have hE : ENNReal.ofReal (Real.exp (-θ)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hmasz : ENNReal.ofReal (Real.exp (-θ)) * (tz k τ s a univ * ENNReal.ofReal (F θ ^ (k - 1))) =
      ENNReal.ofReal m0 := by
    have := E_tz k τ hs.le hax (ψ := fun _ => 1) measurable_const
    simp only [mul_one] at this
    rw [hmass, G_one, T_univ hθp.le, ← ENNReal.ofReal_pow hF.le, lintegral_const] at this
    rw [this]; ring
  have htzf : IsFiniteMeasure (tz k τ s a) := by
    refine ⟨lt_top_iff_ne_top.2 fun h => ?_⟩
    rw [h, ENNReal.top_mul (ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.mul_top hE] at hmasz
    exact ENNReal.ofReal_ne_top hmasz.symm
  have h9 := hlow θ hθp.le hθ1' (k - 1) (by omega) (tz k τ s a) htzf (by
    rw [hkc]
    rw [E_tz k τ hs.le hax (meas_box _), ENNReal.ofReal_mul (by norm_num), ← hmasz, mul_left_comm] at hbox
    exact (ENNReal.mul_le_mul_iff_right hE ENNReal.ofReal_ne_top).1 hbox)
  rw [hkc] at h9
  have h10 := E_tz k τ hs.le hax meas_win
  have h11 : ENNReal.ofReal (c / √k) * ENNReal.ofReal m0 ≤ E k τ (fun y H =>
      ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
      (if 0 < (y - a * H) / a ∧ (y - a * H) / a ≤ 1 then 1 else 0)) := by
    rw [h10, ← hmasz, mul_left_comm]; gcongr
  have h12 : E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
      (if 0 < (y - a * H) / a ∧ (y - a * H) / a ≤ 1 then 1 else 0)) ≤
      ENNReal.ofReal (Real.exp θ1) * E k τ (ev a) := by
    rw [← E_const_mul k τ _ (meas_ev a)]
    refine E_mono k τ fun y H => ?_
    split_ifs with h
    · have h2 : 0 < y - a * H := by
        by_contra h3; push Not at h3
        exact absurd h.1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h3 hax.le))
      have h3 : y - a * H ≤ a := by rw [div_le_one hax] at h; exact h.2
      rw [ev, ite_eq_left (by linarith), mul_one, mul_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h4 : s * (y - a * H) ≤ s * a := by gcongr
      rw [hθ] at hθ1'; linarith
    · rw [mul_zero]; exact zero_le
  calc _ ≤ ENNReal.ofReal (Real.exp (-θ1)) * (ENNReal.ofReal (c / √k) * ENNReal.ofReal m0) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [w_eq hx'.1 hx'.2]
        have h13 : Real.exp (-θ1) ≤ Real.exp (-θ) := Real.exp_le_exp.2 (by linarith)
        calc _ = Real.exp (-θ1) * (c / √k * (Real.exp (-D) * Real.exp (-θ1) * rho x ^ k)) := by ring
          _ ≤ Real.exp (-θ1) * (c / √k * (Real.exp (-D) * Real.exp (-θ) * rho x ^ k)) := by gcongr
          _ ≤ _ := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp (-θ1)) * (ENNReal.ofReal (Real.exp θ1) * E k τ (ev a)) := by
        exact mul_le_mul_right (h11.trans h12) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp

end ExcursionCoverage
