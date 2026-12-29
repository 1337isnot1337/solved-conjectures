import Conjectures.HadamardGapLowerGrowth.Moments

/-!
# A lacunary perturbation of 1 takes values of modulus less than 1

This file contains the last step of Section 3 of the written proof, as a statement about one
interval. A lacunary sum `g` of small variance `ε²` cannot satisfy `|1 + g| ≥ 1 - o(1)` on almost
the whole interval, because then the mean of `|Re g|` would be at most about `ε²`.
-/

open MeasureTheory Real Complex Filter Topology

namespace HadamardGapLowerGrowth

lemma sq_le_add {y : ℝ} (h0 : 0 ≤ y) : y ^ 2 ≤ y / 8 + 64 * y ^ 4 := by
  rcases le_total y (1 / 8) with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h), sq_nonneg (y ^ 2)]
  · have h5 : 1 ≤ 64 * y ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h5)]

/-- For a point outside the exceptional set, `|Re g|` is at most `Re g + |g|²` up to an error. -/
lemma abs_re_le_of_good {g e : ℂ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) (he : ‖e‖ ≤ η)
    (h : 1 - η ≤ ‖1 + g + e‖) : |g.re| ≤ g.re + ‖g‖ ^ 2 + 4 * η := by
  have h1 : 1 - 2 * η ≤ ‖1 + g‖ := by linarith [norm_add_le (1 + g) e]
  have h2 : ‖1 + g‖ ^ 2 = 1 + 2 * g.re + ‖g‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have h3 : (1 - 2 * η) ^ 2 ≤ ‖1 + g‖ ^ 2 := by
    gcongr; linarith
  rcases le_total 0 g.re with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg ‖g‖]
  · rw [abs_of_nonpos h]; nlinarith [sq_nonneg η]

/-- The contradiction at the end of Section 3. The set `B` is the exceptional part of the interval
`(u, v]`, and `e` is the error function. -/
theorem no_perturbation {q : ℝ} (hq : 1 < q) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ η : ℝ, 0 < η ∧ ∀ (u v : ℝ) (l : ℕ → ℝ) (h : ℕ → ℂ) (e : ℝ → ℂ) (B : Set ℝ), u < v →
    Freq q l → 2 / (v - u) / l 0 ≤ η → (Summable fun i => ‖h i‖) → ∑' i, ‖h i‖ ^ 2 = ε ^ 2 →
    MeasurableSet B → (iv u v).real B ≤ η → (∀ t ∈ Set.Ioc u v, ‖e t‖ ≤ η) →
    ¬ ∀ t ∈ Set.Ioc u v, t ∉ B → 1 - η ≤ ‖1 + G h l t + e t‖ := by
  obtain ⟨C, hC, hmom⟩ := lac_moments hq 1
  refine ⟨1 / (512 * (C + 1)), by positivity, fun ε hε0 hε => ?_⟩
  have hε1 : ε ≤ 1 := hε.trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ε ^ 2 / (8 * (4 * C + 6)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 4 := by
    rw [hτ, div_le_iff₀ (by positivity)]
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    linarith
  have hττ : τ ^ 2 ≤ τ := by nlinarith
  refine ⟨τ ^ 2, by positivity, ?_⟩
  intro u v l h e B huv hl hκ hsum hvar hB hBm he hge
  have := isProb_iv huv
  have hb : 0 < v - u := sub_pos.2 huv
  have hκ0 : 0 ≤ 2 / (v - u) / l 0 := div_nonneg (by positivity) hl.zero.le
  have hhε : ∀ i, ‖h i‖ ≤ ε := fun i => by
    refine le_of_sq_le_sq ?_ hε0.le
    rw [← hvar]; exact (summable_sq hsum).le_tsum i fun _ _ => by positivity
  obtain ⟨m1, m2, m3, m4⟩ := hmom (iv u v) (2 / (v - u)) (decay_iv huv) (by positivity) l h ε hl
    (hκ.trans (by linarith)) hsum hhε
  rw [hvar] at m3 m4
  have hCκ : C * (2 / (v - u) / l 0) ≤ C * τ ^ 2 := by gcongr
  have hCτ : 0 ≤ C * τ ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have m1' : ‖∫ t, G h l t ∂iv u v‖ ≤ C * τ ^ 2 := m1.trans (by nlinarith)
  have m2' : ‖∫ t, G h l t ^ 2 ∂iv u v‖ ≤ C * τ ^ 2 := m2.trans (by nlinarith)
  have m3' : |∫ t, ‖G h l t‖ ^ 2 ∂iv u v - ε ^ 2| ≤ C * τ ^ 2 := m3.trans (by nlinarith)
  have j1 : Integrable (fun t => G h l t) (iv u v) := integrable_G hsum l continuous_id
  have j2 : Integrable (fun t => G h l t ^ 2) (iv u v) := integrable_G hsum l (continuous_pow 2)
  have j3 : Integrable (fun t => ‖G h l t‖ ^ 2) (iv u v) :=
    integrable_G hsum l (φ := fun z => ‖z‖ ^ 2) (by fun_prop)
  have j4 : Integrable (fun t => ‖G h l t‖ ^ 4) (iv u v) :=
    integrable_G hsum l (φ := fun z => ‖z‖ ^ 4) (by fun_prop)
  have jr : Integrable (fun t => (G h l t).re) (iv u v) := j1.re
  have ja : Integrable (fun t => |(G h l t).re|) (iv u v) := jr.abs
  have jr2 : Integrable (fun t => (G h l t ^ 2).re) (iv u v) := j2.re
  have jB : Integrable (B.indicator (1 : ℝ → ℝ)) (iv u v) :=
    (integrable_const (1 : ℝ)).indicator hB
  -- the upper bound for the first absolute moment
  have b1 : ∫ t, |(G h l t).re| ∂iv u v ≤ ∫ t, ((G h l t).re + (1 + τ) * ‖G h l t‖ ^ 2 + 4 * τ ^ 2
      + τ⁻¹ * B.indicator (1 : ℝ → ℝ) t) ∂iv u v := by
    refine integral_mono_ae ja (((jr.add (j3.const_mul _)).add (integrable_const _)).add
      (jB.const_mul _)) ?_
    filter_upwards [ae_iv u v] with t ht
    have hre := Complex.abs_re_le_norm (G h l t)
    have hn := norm_nonneg (G h l t)
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB, Pi.one_apply, mul_one]
      have h1 : 2 * |(G h l t).re| ≤ τ * ‖G h l t‖ ^ 2 + τ⁻¹ := by
        have h2 : 0 ≤ τ⁻¹ * (τ * ‖G h l t‖ - 1) ^ 2 := by positivity
        have h3 : τ⁻¹ * (τ * ‖G h l t‖ - 1) ^ 2
            = τ * ‖G h l t‖ ^ 2 + τ⁻¹ - 2 * ‖G h l t‖ := by field_simp; ring
        linarith
      have h4 := neg_abs_le (G h l t).re
      have h5 : 0 ≤ ‖G h l t‖ ^ 2 := by positivity
      have h6 : 0 ≤ τ ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem htB, mul_zero, add_zero]
      have h1 := abs_re_le_of_good (by positivity) (by linarith) (he t ht) (hge t ht htB)
      have h5 : 0 ≤ τ * ‖G h l t‖ ^ 2 := by positivity
      linarith
  have j5 : Integrable (fun t => (G h l t).re + (1 + τ) * ‖G h l t‖ ^ 2) (iv u v) :=
    jr.add (j3.const_mul _)
  have j6 : Integrable (fun t => (G h l t).re + (1 + τ) * ‖G h l t‖ ^ 2 + 4 * τ ^ 2) (iv u v) :=
    j5.add (integrable_const _)
  rw [integral_add j6 (jB.const_mul _), integral_add j5 (integrable_const _),
    integral_add jr (j3.const_mul _), integral_const_mul (1 + τ), integral_const_mul τ⁻¹,
    integral_indicator_one hB] at b1
  simp only [integral_const, probReal_univ, one_smul] at b1
  have r1 : ∫ t, (G h l t).re ∂iv u v ≤ C * τ ^ 2 := by
    have : ∫ t, (G h l t).re ∂iv u v = (∫ t, G h l t ∂iv u v).re := integral_re j1
    rw [this]; exact (Complex.re_le_norm _).trans m1'
  have r2 : -(C * τ ^ 2) ≤ ∫ t, (G h l t ^ 2).re ∂iv u v := by
    have : ∫ t, (G h l t ^ 2).re ∂iv u v = (∫ t, G h l t ^ 2 ∂iv u v).re := integral_re j2
    rw [this]
    exact (neg_le_neg m2').trans (abs_le.1 (Complex.abs_re_le_norm _)).1
  have r3 := abs_le.1 m3'
  have r4 : τ⁻¹ * (iv u v).real B ≤ τ := by
    rw [inv_mul_le_iff₀ hτ0, ← pow_two]; exact hBm
  -- the lower bound for the second moment
  have b2 : (∫ t, ‖G h l t‖ ^ 2 ∂iv u v + ∫ t, (G h l t ^ 2).re ∂iv u v) / 2
      ≤ (∫ t, |(G h l t).re| ∂iv u v) / 8 + 64 * ∫ t, ‖G h l t‖ ^ 4 ∂iv u v := by
    rw [← integral_add j3 jr2, ← integral_div, ← integral_div, ← integral_const_mul,
      ← integral_add (ja.div_const _) (j4.const_mul _)]
    refine integral_mono ((j3.add jr2).div_const _) ((ja.div_const _).add (j4.const_mul _))
      fun t => ?_
    have e1 : (G h l t).re ^ 2 = (‖G h l t‖ ^ 2 + (G h l t ^ 2).re) / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two (G h l t), Complex.mul_re]; ring
    have hre := Complex.abs_re_le_norm (G h l t)
    have h0 := abs_nonneg (G h l t).re
    have h1 : |(G h l t).re| ^ 4 ≤ ‖G h l t‖ ^ 4 := by gcongr
    rw [← e1, ← sq_abs]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) _)
    exact sq_le_add h0
  have b3 : C * (ε ^ 2) ^ 2 ≤ ε ^ 2 / 512 := by
    have h1 : C * ε ≤ 1 / 512 := by
      calc _ ≤ (C + 1) * (1 / (512 * (C + 1))) := by gcongr; linarith
        _ = _ := by field_simp
    have h2 : C * (ε ^ 2) ^ 2 = (C * ε) * (ε * ε ^ 2) := by ring
    rw [h2]
    calc _ ≤ 1 / 512 * (1 * ε ^ 2) := by gcongr
      _ = _ := by ring
  have b4 : ε ^ 2 = 8 * (4 * C + 6) * τ := by rw [hτ]; field_simp
  have c1 : C * τ ^ 2 ≤ C * τ := by gcongr
  have c2 : τ * ∫ t, ‖G h l t‖ ^ 2 ∂iv u v ≤ τ * (1 + C) := by
    gcongr
    have : C * τ ^ 2 ≤ C := mul_le_of_le_one_right hC (by linarith)
    linarith
  have c3 : 0 ≤ C * τ := by positivity
  linarith

end HadamardGapLowerGrowth
