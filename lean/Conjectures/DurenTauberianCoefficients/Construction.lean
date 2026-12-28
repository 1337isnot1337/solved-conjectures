import Conjectures.DurenTauberianCoefficients.LowerBound

/-!
# The choice of parameters in Theorem 2
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology
noncomputable section

variable {σ χ η ε b : ℝ} {N m : ℕ}

private theorem tendsto_scaleLog : Tendsto scaleLog atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop (by norm_num)

private theorem tendsto_freq (N : ℕ) : Tendsto (freq N) atTop atTop :=
  tendsto_scaleLog.const_mul_atTop (by positivity)

private theorem tendsto_freq_mul (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun l => freq N l * scale l ^ (-τ)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 τ hτ).comp tendsto_scaleLog).const_mul
    ((N : ℝ) + 2)
  rw [mul_zero] at h
  refine h.congr fun l => ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_one, freq, scale, ← Real.exp_mul, mul_assoc]
  congr 3
  ring

/-- The lower bound (9), in terms of the function in the disc. -/
private theorem deviation_ge (ha : Admissible σ χ) (hv : Wave σ η (wave N σ ε)) (hη : η ≤ 1 / 32)
    (hb : 0 ≤ b) (hN : 4 ≤ N) (hε : 0 ≤ ε) {l : ℕ} (hl : peak N l ∈ halfPlane) :
    2 * ε * scale l ^ (2 - σ) * (Real.exp (-1) / 2 / freq N l - 4 ^ (N + 1) / scale l) -
      (7 + ‖qfun σ χ (wave N σ ε) 1 ^ 2‖ * 2 ^ m) * scale l ^ (2 - 2 * σ) ≤
      ‖pull σ χ (wave N σ ε) b m (peakPoint N l) - koebe (peakPoint N l)‖ := by
  have hs := scale_pos l
  have h0 : peak N l ≠ 0 := norm_pos_iff.1 (by rw [norm_peak]; exact hs)
  have hk : koebe (peakPoint N l) = peak N l ^ 2 - peak N l := by
    have e : (1 : ℂ) - peakPoint N l = 1 / peak N l := by rw [peakPoint, sub_sub_cancel]
    rw [koebe, e, peakPoint]
    field_simp
  rw [pull, peakPoint_inv, hk]
  have h1 := remainder_le ha hv hη hb m hl (by rw [norm_peak]; linarith [scale_ge l])
  have h2 := norm_wave_peak_ge ha.1 (by linarith [ha.le_half]) hN hε l
  rw [norm_peak] at h1
  have h3 : ‖2 * Complex.I * peak N l * wave N σ ε (peak N l)‖ =
      2 * scale l * ‖wave N σ ε (peak N l)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, norm_peak, mul_one]
  have h4 := norm_sub_norm_le (2 * Complex.I * peak N l * wave N σ ε (peak N l))
    (2 * Complex.I * peak N l * wave N σ ε (peak N l) -
      (phi σ χ (wave N σ ε) b m (peak N l) - (peak N l ^ 2 - peak N l)))
  rw [sub_sub_cancel, h3, norm_sub_rev (2 * Complex.I * peak N l * wave N σ ε (peak N l))] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * scale l)
  have h6 : scale l ^ (2 - σ) = scale l * scale l ^ (1 - σ) := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; ring
  rw [h6]
  linarith

/-- The waves prevent the smaller error term. -/
theorem not_isBigO (ha : Admissible σ χ) (hv : Wave σ η (wave N σ ε)) (hη : η ≤ 1 / 32)
    (hb : 0 ≤ b) (hN : 4 ≤ N) (hε : 0 < ε) {lam : ℂ} (hl : lam ≠ 0)
    (hf : IsS fun z => lam * pull σ χ (wave N σ ε) b m z) :
    ¬ (fun n : ℕ => coef (fun z => lam * pull σ χ (wave N σ ε) b m z) n / n - lam) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-σ) / Real.log n ^ 3 := by
  intro hO
  have hσ0 := ha.1
  have hσ1 := ha.le_half
  obtain ⟨K, X₀, hK, hab⟩ := abel_bound hf hσ0 hσ1 hO
  have hlam : 0 < ‖lam‖ := norm_pos_iff.2 hl
  set R := 7 + ‖qfun σ χ (wave N σ ε) 1 ^ 2‖ * 2 ^ m with hR
  have t1 := (tendsto_freq_mul N one_pos).const_mul (2 * ε * 4 ^ (N + 1))
  have t2 := (tendsto_freq_mul N hσ0).const_mul R
  have t3 := ((tendsto_rpow_neg_atTop hσ0).comp (tendsto_freq N)).const_mul
    (K / ‖lam‖ * 16 * ((N : ℝ) + 2) ^ 3)
  have ht := (t1.add t2).add t3
  simp only [mul_zero, add_zero] at ht
  have hsmall : ∀ᶠ l in atTop, freq N l * scale l ^ (-1 : ℝ) < 1 / 2 :=
    (tendsto_freq_mul N one_pos).eventually_lt_const (by norm_num)
  have hlarge : ∀ᶠ l in atTop, X₀ ≤ freq N l := (tendsto_freq N).eventually_ge_atTop X₀
  have hfin : ∀ᶠ l in atTop, ε * Real.exp (-1) ≤
      2 * ε * 4 ^ (N + 1) * (freq N l * scale l ^ (-1 : ℝ)) + R * (freq N l * scale l ^ (-σ)) +
        K / ‖lam‖ * 16 * ((N : ℝ) + 2) ^ 3 * ((fun x : ℝ => x ^ (-σ)) ∘ freq N) l := by
    filter_upwards [hsmall, hlarge] with l hs1 hs2
    have hs := scale_pos l
    have hsg := scale_ge l
    have hf1 := freq_ge N l
    have hf0 : 0 < freq N l := by linarith
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hs] at hs1
    have hH : peak N l ∈ halfPlane := by
      have h1 := peak_re_ge N l
      have h2 : 1 ≤ scale l / (2 * freq N l) := by rw [one_le_div (by positivity)]; linarith
      show 1 / 2 < (peak N l).re
      linarith
    have hX : X₀ ≤ 4 * freq N l * scale l := by nlinarith
    have hub := hab _ hX _ (norm_peakPoint_le (by linarith : 2 * freq N l ≤ scale l))
    rw [← mul_sub, norm_mul] at hub
    have hlb := (deviation_ge (m := m) ha hv hη hb hN hε.le hH).trans
      ((le_div_iff₀' hlam).2 hub)
    rw [← hR] at hlb
    set P := scale l ^ (2 - σ) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos hs _
    have p1 : scale l ^ (2 - 2 * σ) = P * scale l ^ (-σ) := by
      rw [hP, ← Real.rpow_add hs]; congr 1; ring
    have p2 : (4 * freq N l * scale l) ^ (2 - σ) ≤ 16 * freq N l ^ 2 * freq N l ^ (-σ) * P := by
      rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by norm_num) hf0.le]
      have q1 : (4 : ℝ) ^ (2 - σ) ≤ 16 := by
        calc _ ≤ (4 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 16 := by rw [Real.rpow_ofNat]; norm_num
      have q2 : freq N l ^ (2 - σ) = freq N l ^ 2 * freq N l ^ (-σ) := by
        rw [sub_eq_add_neg, Real.rpow_add hf0, Real.rpow_ofNat]
      rw [q2, mul_assoc 16]
      gcongr
    have hN2 : (0 : ℝ) < N + 2 := by positivity
    have p3 : freq N l / (N + 2) ≤ Real.log (4 * freq N l * scale l) := by
      have e : freq N l / (N + 2) = Real.log (scale l) := by
        rw [scale, Real.log_exp, freq]; field_simp
      rw [e]
      exact Real.log_le_log hs (by nlinarith)
    have p4 : (4 * freq N l * scale l) ^ (2 - σ) / Real.log (4 * freq N l * scale l) ^ 3 ≤
        16 * ((N : ℝ) + 2) ^ 3 * freq N l ^ (-σ) * P / freq N l := by
      calc _ ≤ 16 * freq N l ^ 2 * freq N l ^ (-σ) * P / (freq N l / (N + 2)) ^ 3 := by gcongr
        _ = _ := by field_simp
    have p5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p4 hK) hlam.le
    have p6 := hlb.trans p5
    rw [p1] at p6
    have p7 := mul_le_mul_of_nonneg_right p6 (by positivity : 0 ≤ freq N l / P)
    have l1 : (2 * ε * P * (Real.exp (-1) / 2 / freq N l - 4 ^ (N + 1) / scale l) -
        R * (P * scale l ^ (-σ))) * (freq N l / P) =
        ε * Real.exp (-1) - 2 * ε * 4 ^ (N + 1) * (freq N l * scale l ^ (-1 : ℝ)) -
          R * (freq N l * scale l ^ (-σ)) := by
      rw [Real.rpow_neg_one]; field_simp
    have l2 : K * (16 * ((N : ℝ) + 2) ^ 3 * freq N l ^ (-σ) * P / freq N l) / ‖lam‖ *
        (freq N l / P) = K / ‖lam‖ * 16 * ((N : ℝ) + 2) ^ 3 * freq N l ^ (-σ) := by
      field_simp
    rw [l1, l2] at p7
    simp only [Function.comp_apply]
    linarith
  have := ge_of_tendsto ht hfin
  have : 0 < ε * Real.exp (-1) := by positivity
  linarith

/-- **Theorem 2** (statement repeated in the main module). -/
theorem exists_slow {δ : ℝ} (hδ : 0 < δ) : ∃ (f : ℂ → ℂ) (lam : ℂ), IsS f ∧ lam ≠ 0 ∧
    RadialRate f lam δ ∧ ¬ (fun n : ℕ => coef f n / n - lam) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(min δ 1 / 2)) / Real.log n ^ 3 := by
  set σ := min δ 1 / 2 with hσ
  have hσ0 : 0 < σ := by have := lt_min hδ one_pos; positivity
  have hσ1 : σ ≤ 1 / 2 := by have := min_le_right δ 1; linarith
  obtain ⟨χ, ha, hχ⟩ : ∃ χ : ℝ, Admissible σ χ ∧ (χ = 1 → 2 * σ = δ) := by
    rcases lt_or_ge δ 1 with h | h
    · refine ⟨1, ⟨hσ0, Or.inl ⟨?_, rfl⟩⟩, fun _ => ?_⟩ <;> rw [hσ, min_eq_left h.le] <;> linarith
    · exact ⟨0, ⟨hσ0, Or.inr ⟨by rw [hσ, min_eq_right h], rfl⟩⟩, fun h => by norm_num at h⟩
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi * σ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  set η := min (1 / 32) (Real.sin (Real.pi * σ)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) hsin
  have hη1 : η ≤ 1 / 32 := min_le_left _ _
  have hη2 : 8 * η ^ 2 ≤ Real.sin (Real.pi * σ) := by
    have : η ≤ Real.sin (Real.pi * σ) := min_le_right _ _
    nlinarith
  set N := ⌈δ⌉₊ + 4 with hN
  have hNδ : δ ≤ N := by
    have := Nat.le_ceil δ
    rw [hN]; push_cast; linarith
  set ε := η / (4 ^ (N + 1) * (N + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hv := wave_isWave hσ0 (by linarith) (by omega : 2 ≤ N) hε0.le
  rw [show ε * (4 ^ (N + 1) * (N + 1)) = η by rw [hε]; field_simp] at hv
  obtain ⟨b, hb, hinj⟩ := exists_phi_injOn ha hv hη1 hη2 N
  obtain ⟨lam, hl, hS⟩ := exists_isS hv hb hinj
  exact ⟨_, lam, hS, hl,
    radial_rate ha hδ hχ hb (by positivity) (by linarith) (by linarith)
      (fun x hx => norm_wave_real_le hσ0 hε0.le hx) lam,
    not_isBigO ha hv hη1 hb.le (by omega) hε0 hl hS⟩

end
end DurenTauberianCoefficients
