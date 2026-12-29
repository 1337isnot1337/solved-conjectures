import Conjectures.ErdosContinuumLemniscateArea.DiskZeros
import Conjectures.ErdosContinuumLemniscateArea.PositiveArea
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The lower bound for zeros in a disc

The lemniscate of a polynomial with zeros in the disc of radius `1 - c` contains a dilate of the set
where the real part of a mean of logarithms is positive.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ComplexConjugate Pointwise

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {n : ℕ} {z : Fin n → ℂ} {R : ℝ}

/-- `|w - a| ≤ |1 - conj a * w|` in the unit disc. -/
lemma norm_sub_le_factor {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖w - a‖ ≤ ‖1 - conj a * w‖ := by
  have h1 := blaschke_identity 1 a w
  rw [Complex.ofReal_one, one_pow, one_pow, one_mul] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h1]
  have h2 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
  have h3 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

/-- The point `R w` lies in the lemniscate if the real part of the mean is at least `log R`. -/
lemma mem_of_logMean (hn : 0 < n) (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R) {w : ℂ} (hw : ‖w‖ < 1)
    (hre : Real.log R ≤ (logMean (fun i => conj (z i / R)) w).re) :
    ‖∏ i, (R * w - z i)‖ ≤ 1 := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have ha : ∀ i, ‖z i / R‖ ≤ 1 := fun i => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]; exact hz i
  rw [norm_prod]
  calc ∏ i, ‖(R : ℂ) * w - z i‖ ≤ ∏ i, (R * ‖1 - conj (z i / R) * w‖) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have h1 : (R : ℂ) * w - z i = R * (w - z i / R) := by field_simp
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        gcongr
        exact norm_sub_le_factor (ha i) hw.le
    _ = Real.exp (n * Real.log R) *
          Real.exp (-(n * (logMean (fun i => conj (z i / R)) w).re)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          prod_norm_eq hn (a := fun i => conj (z i / R)) (fun i => by
            rw [Complex.norm_conj]; exact ha i) hw, Real.exp_nat_mul, Real.exp_log hR]
    _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith

/-- The area of a dilate that is contained in the lemniscate. -/
lemma volume_ge_dilate (hR : 0 < R) {S : Set ℂ}
    (hS : ∀ w ∈ S, ‖∏ i, (R * w - z i)‖ ≤ 1) :
    ENNReal.ofReal (R ^ 2) * volume S ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} := by
  have h1 : volume (R • S) = ENNReal.ofReal (R ^ 2) * volume S := by
    rw [Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_pos (by positivity)]
  rw [← h1]
  refine measure_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  simpa using hS w hw

/-- The constant in the bound for the number of zeros. -/
def zeroConst : ℝ := max 2 (1 / Real.log (1 / zeroRatio))

/-- The bound for the area in terms of the number of sign changes. -/
lemma area_of_count {f : ℂ → ℂ} {R₀ r X : ℝ} (h : Clean f R₀ r) (h0 : f 0 = 0) (hr : 1 / 4 ≤ r)
    (hX : 0 ≤ X) (hq : ∀ s : Finset ℂ, (∀ w ∈ s, ‖w‖ = r ∧ (f w).re = 0) → (s.card : ℝ) ≤ X) :
    1 / (25600 * (2 * Real.log (X + 1) + 2)) ≤ volume.real (posDisk f r) := by
  set k := ⌈Real.logb 2 (X + 1)⌉₊ with hk
  have h1 : X + 1 ≤ 2 ^ k := by
    have h2 : Real.logb 2 (X + 1) ≤ k := Nat.le_ceil _
    rwa [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast] at h2
  have hlog0 : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hk2 : (k : ℝ) + 1 ≤ 2 * Real.log (X + 1) + 2 := by
    have h2 := Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (show 1 ≤ X + 1 by linarith))
    have h3 : Real.logb 2 (X + 1) ≤ 2 * Real.log (X + 1) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      nlinarith
    linarith
  have h2 := h.arcBound (q := ⌊X⌋₊) fun s hs => Nat.le_floor (hq s hs)
  have h3 : ArcBound f r (2 * Real.pi * 2 ^ k) := fun α β h4 h5 => by
    refine (h2 α β h4 h5).trans ?_
    have h6 : (⌊X⌋₊ : ℝ) + 1 ≤ 2 ^ k := by linarith [Nat.floor_le hX]
    have h7 : 0 < (2 : ℝ) ^ k := by positivity
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right h6 Real.pi_pos.le, mul_pos h7 Real.pi_pos]
  refine le_trans ?_ (area_positive k h h0 h3)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 1 / 16 ≤ r ^ 2 := by nlinarith
  nlinarith

/-- **The lower bound for zeros in a disc.** -/
theorem disk_lower_bound (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hc1 : c < 1 / 2)
    (hz : ∀ i, ‖z i‖ ≤ 1 - c) :
    ENNReal.ofReal (1 / (102400 *
      (2 * Real.log (zeroConst * min (n : ℝ) (Real.log (1 / c)) + 1) + 2))) ≤
        volume {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} := by
  set R := 1 - c with hRdef
  have hR : 0 < R := by linarith
  have hR2 : 1 / 2 ≤ R := by linarith
  set a : Fin n → ℂ := fun i => conj (z i / R) with ha
  have han : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    rw [ha]; simp only
    rw [Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    exact hz i
  have hlogc : 0 < Real.log (1 / c) := Real.log_pos (by rw [lt_div_iff₀ hc]; linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK2 : 2 ≤ zeroConst := le_max_left _ _
  set X := zeroConst * min (n : ℝ) (Real.log (1 / c)) with hX
  have hX0 : 0 ≤ X := by
    have := lt_min hn' hlogc
    positivity
  have hlogX : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hτ : c ≤ -Real.log R := by linarith [Real.log_le_sub_one_of_pos hR]
  -- an area bound for a set where the real part is large
  have hfin : ∀ S : Set ℂ, (∀ w ∈ S, ‖w‖ < 1 ∧ Real.log R ≤ (logMean a w).re) →
      volume S ≠ ⊤ → 1 / (25600 * (2 * Real.log (X + 1) + 2)) ≤ volume.real S →
      ENNReal.ofReal (1 / (102400 * (2 * Real.log (X + 1) + 2))) ≤
        volume {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} := by
    intro S hS hSt hSv
    refine le_trans ?_ (volume_ge_dilate hR fun w hw =>
      mem_of_logMean hn hR hz (hS w hw).1 (hS w hw).2)
    rw [← ofReal_measureReal hSt, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 1 / (102400 * (2 * Real.log (X + 1) + 2)) =
          (1 / 2) ^ 2 * (1 / (25600 * (2 * Real.log (X + 1) + 2))) := by
          field_simp; norm_num
      _ ≤ _ := by gcongr
  by_cases hsmall : ∀ w : ℂ, ‖w‖ = 1 / 4 → Real.log R ≤ (logMean a w).re
  · have hin : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → Real.log R ≤ (logMean a w).re := fun w hw => by
      have := re_le_of_circle (differentiableOn_logMean han).neg (by norm_num) (by norm_num)
        (C := -Real.log R) (fun w hw => by
          rw [Pi.neg_apply, Complex.neg_re]; linarith [hsmall w hw]) hw
      rw [Pi.neg_apply, Complex.neg_re] at this; linarith
    refine hfin (ball 0 (1 / 4)) (fun w hw => ?_) measure_ball_lt_top.ne ?_
    · rw [mem_ball_zero_iff] at hw
      exact ⟨by linarith, hin w hw.le⟩
    · rw [volume_real_ball' _ (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [Real.two_le_pi]
  · push Not at hsmall
    obtain ⟨w₁, hw₁, hlow⟩ := hsmall
    have hF := differentiableOn_logMean han
    have hne : logMean a w₁ ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hlow; linarith
    obtain ⟨p, ζ, g, -, -, hg, hfac⟩ := exists_factorization (ρ := 1 / 3) (by norm_num) (by norm_num)
      hF (w₀ := w₁) (by rw [hw₁]; norm_num) hne
    obtain ⟨r, hr, hrz⟩ : ∃ r ∈ Ioo (1 / 4 : ℝ) (1 / 3), r ∉ range fun i => ‖ζ i‖ :=
      ((Ioo_infinite (by norm_num)).sdiff (finite_range _)).nonempty
    have hr0 : 0 < r := by linarith [hr.1]
    have hclean : Clean (logMean a) 1 r := ⟨hF, hr0, by linarith [hr.2], fun w hw => by
      rw [hfac]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ h0 => hrz ⟨i, ?_⟩)
        (hg w (by linarith [hr.2]))
      simp only
      rw [← hw, sub_eq_zero.1 h0]⟩
    obtain ⟨w₀, hw₀, hlow₀⟩ : ∃ w₀ : ℂ, ‖w₀‖ = r ∧ (logMean a w₀).re < Real.log R := by
      by_contra hno
      push Not at hno
      have := re_le_of_circle hF.neg hr0 (by linarith [hr.2])
        (C := -Real.log R) (fun w hw => by
          rw [Pi.neg_apply, Complex.neg_re]; linarith [hno w hw]) (w := w₁) (by linarith [hr.1])
      rw [Pi.neg_apply, Complex.neg_re] at this; linarith
    refine hfin (posDisk (logMean a) r) (fun w hw => ⟨by linarith [hw.1, hr.2], by linarith [hw.2]⟩)
      (volume_posDisk_ne_top _ _) (area_of_count hclean (logMean_zero a) hr.1.le hX0 fun s hs => ?_)
    have hc1' := card_zeros_le_degree hn han hr0 (by linarith [hr.2]) hw₀ (by linarith) s hs
    have hc2 := le_pow_card_zeros han hr.2.le hw₀ hr0 s hs
    have hc3 : c ≤ zeroRatio ^ s.card := by
      refine le_trans ?_ hc2
      rw [abs_of_neg (by linarith)]; linarith
    have hlr : 0 < Real.log (1 / zeroRatio) :=
      Real.log_pos (by rw [lt_div_iff₀ zeroRatio_pos, one_mul]; exact zeroRatio_lt_one)
    have hc4 : (s.card : ℝ) * Real.log (1 / zeroRatio) ≤ Real.log (1 / c) := by
      have := Real.log_le_log hc hc3
      rw [Real.log_pow] at this
      rw [one_div, one_div, Real.log_inv, Real.log_inv]; linarith
    have hK0 : 0 ≤ zeroConst := by linarith
    rw [hX, mul_min_of_nonneg _ _ hK0]
    refine le_min ?_ ?_
    · have : (s.card : ℝ) ≤ 2 * n := by exact_mod_cast hc1'
      nlinarith
    · rw [← le_div_iff₀ hlr] at hc4
      refine hc4.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      gcongr
      exact le_max_right _ _

end

end ErdosContinuumLemniscateArea
