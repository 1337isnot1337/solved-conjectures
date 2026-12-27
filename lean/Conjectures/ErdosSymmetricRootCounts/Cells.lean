import Conjectures.ErdosSymmetricRootCounts.Construct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MeanInequalities

/-!
# Discretizing a density of the form `sqrt (y - b) / (y sqrt (1 - y))` into unit cells

One point, the mean, is put in each cell of mass one.
-/

namespace ErdosSymmetricRootCounts

open Real MeasureTheory

/-- The model density on `(b,1)`. -/
noncomputable def wden (b y : ℝ) : ℝ := sqrt (y - b) / (y * sqrt (1 - y))

lemma integrable_rpow_abs_sub {p τ : ℝ} (hp : -1 < p) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u => |τ - u| ^ p) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, |τ - u| ^ p = (τ ^ (p + 1) + (1 - τ) ^ (p + 1)) / (p + 1) := by
  have h1 : Set.EqOn (fun u => |τ - u| ^ p) (fun u => (τ - u) ^ p) (Set.uIcc 0 τ) := by
    intro u hu
    rw [Set.uIcc_of_le hτ.1] at hu
    simp only [abs_of_nonneg (sub_nonneg.2 hu.2)]
  have h2 : Set.EqOn (fun u => |τ - u| ^ p) (fun u => (u - τ) ^ p) (Set.uIcc τ 1) := by
    intro u hu
    rw [Set.uIcc_of_le hτ.2] at hu
    simp only [abs_of_nonpos (sub_nonpos.2 hu.1), neg_sub]
  have i1 : IntervalIntegrable (fun u => (τ - u) ^ p) volume 0 τ := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := τ) (b := 0) hp).comp_sub_left τ
    simpa using this
  have i2 : IntervalIntegrable (fun u => (u - τ) ^ p) volume τ 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - τ) hp).comp_sub_right τ
    simpa using this
  have j1 := i1.congr (h1.symm.mono Set.uIoc_subset_uIcc)
  have j2 := i2.congr (h2.symm.mono Set.uIoc_subset_uIcc)
  have hp1 : p + 1 ≠ 0 := by linarith
  refine ⟨j1.trans j2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2,
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_comp_sub_left (fun u => u ^ p) τ,
    intervalIntegral.integral_comp_sub_right (fun u => u ^ p) τ, sub_self, sub_zero,
    integral_rpow (Or.inl hp), integral_rpow (Or.inl hp), zero_rpow hp1]
  ring

/-- `1 / sqrt (u (1-u))` and its `3/2` power, against the powers of `u` and `1-u`. -/
lemma rpow_mul_one_sub_le {u p : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hp : p ≤ 0) (hp1 : -1 ≤ p) :
    (u * (1 - u)) ^ p ≤ 2 * (|0 - u| ^ p + |1 - u| ^ p) := by
  have h0 : |0 - u| = u := by rw [zero_sub, abs_neg, abs_of_pos hu.1]
  have h1 : |1 - u| = 1 - u := abs_of_pos (sub_pos.2 hu.2)
  rw [h0, h1]
  have hv : 0 < 1 - u := sub_pos.2 hu.2
  have h2 : (2 : ℝ) ^ (-p) ≤ 2 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (by linarith : -p ≤ 1)).trans_eq (rpow_one 2)
  have key : ∀ v : ℝ, 0 < v → v / 2 ≤ u * (1 - u) → (u * (1 - u)) ^ p ≤ 2 * v ^ p := by
    intro v hv0 h
    refine (rpow_le_rpow_of_nonpos (by positivity) h hp).trans ?_
    rw [div_rpow hv0.le zero_le_two, div_eq_mul_inv, ← rpow_neg zero_le_two, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (rpow_nonneg hv0.le _)
  have a := rpow_nonneg hu.1.le p
  have b := rpow_nonneg hv.le p
  rcases le_total u (1 / 2) with h | h
  · have := key u hu.1 (by nlinarith [hu.1])
    linarith
  · have := key (1 - u) hv (by nlinarith)
    linarith

lemma integrable_rpow_mul_one_sub {p : ℝ} (hp : p ≤ 0) (hp1 : -1 < p) :
    IntervalIntegrable (fun u => (u * (1 - u)) ^ p) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, (u * (1 - u)) ^ p ≤ 4 / (p + 1) := by
  have h0 := integrable_rpow_abs_sub hp1 (τ := 0) (by norm_num)
  have h1 := integrable_rpow_abs_sub hp1 (τ := 1) (by norm_num)
  have hp2 : p + 1 ≠ 0 := by linarith
  have hd := (h0.1.add h1.1).const_mul 2
  have hb : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (u * (1 - u)) ^ p ≤ 2 * (|0 - u| ^ p + |1 - u| ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact rpow_mul_one_sub_le hu hp hp1.le
  have hi : IntervalIntegrable (fun u => (u * (1 - u)) ^ p) volume 0 1 := by
    refine hd.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with u h hu
    rwa [Real.norm_of_nonneg (rpow_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) _)]
  refine ⟨hi, ?_⟩
  refine (intervalIntegral.integral_mono_ae_restrict zero_le_one hi hd ?_).trans_eq ?_
  · rwa [← restrict_Ioo_eq_restrict_Icc]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h0.1 h1.1, h0.2, h1.2,
      sub_self, sub_zero, one_rpow, zero_rpow hp2]
    ring

/-- A uniform bound for the logarithmic potential against the arcsine weight. -/
lemma integral_log_arcsine_ge {τ : ℝ} {g : ℝ → ℝ} {C₀ : ℝ}
    (hg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g u ∧ g u ≤ C₀ * (u * (1 - u)) ^ (-(1 / 2) : ℝ))
    (hC : 0 ≤ C₀)
    (hi : IntervalIntegrable (fun u => log |τ - u| * g u) volume 0 1) :
    -(56 * C₀) ≤ ∫ u in (0 : ℝ)..1, log |τ - u| * g u := by
  set τ' := max 0 (min τ 1) with hτ'
  have hτ'm : τ' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have A := integrable_rpow_abs_sub (p := -(3 / 4)) (by norm_num) hτ'm
  have B := integrable_rpow_mul_one_sub (p := -(3 / 4)) (by norm_num) (by norm_num)
  set dom : ℝ → ℝ := fun u => -(4 * C₀) *
    ((1 / 3) * |τ' - u| ^ (-(3 / 4) : ℝ) + (2 / 3) * (u * (1 - u)) ^ (-(3 / 4) : ℝ)) with hdom
  have hdi : IntervalIntegrable dom volume 0 1 :=
    ((A.1.const_mul _).add (B.1.const_mul _)).const_mul _
  have hle : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), dom u ≤ log |τ - u| * g u := by
    have hne : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u ≠ τ ∧ u ≠ τ' := by
      refine ae_restrict_of_ae ?_
      filter_upwards [Measure.ae_ne volume τ, Measure.ae_ne volume τ'] with u h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with u hne hu
    have hv : 0 < |τ' - u| := abs_pos.2 (sub_ne_zero.2 hne.2.symm)
    have hv2 : |τ' - u| ≤ |τ - u| := by
      rcases le_total τ 0 with h | h
      · have e : τ' = 0 := by
          rw [hτ', min_eq_left (h.trans zero_le_one), max_eq_left h]
        rw [e, zero_sub, abs_neg, abs_of_pos hu.1, abs_of_neg (by linarith [hu.1])]
        linarith
      rcases le_total τ 1 with h' | h'
      · rw [hτ', min_eq_left h', max_eq_right h]
      · have e : τ' = 1 := by rw [hτ', min_eq_right h', max_eq_right zero_le_one]
        rw [e, abs_of_pos (sub_pos.2 hu.2), abs_of_pos (by linarith [hu.2])]
        linarith
    have huu : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu.2)
    set v := |τ' - u| with hvd
    have hlog : -(4 * v ^ (-(1 / 4) : ℝ)) ≤ log |τ - u| := by
      have h1 := log_le_self (rpow_nonneg hv.le (-(1 / 4) : ℝ))
      rw [log_rpow hv] at h1
      have h2 := log_le_log hv hv2
      linarith
    have hy := Real.young_inequality_of_nonneg (rpow_nonneg hv.le (-(1 / 4) : ℝ))
      (rpow_nonneg huu.le (-(1 / 2) : ℝ))
      (show (3 : ℝ).HolderConjugate (3 / 2) from
        Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    rw [← rpow_mul hv.le, ← rpow_mul huu.le] at hy
    norm_num only at hy
    have h3 := (hg u hu)
    have h4 : -(4 * v ^ (-(1 / 4) : ℝ)) * g u ≤ log |τ - u| * g u :=
      mul_le_mul_of_nonneg_right hlog h3.1
    refine le_trans ?_ h4
    have h5 := mul_le_mul_of_nonneg_left h3.2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (rpow_nonneg hv.le (-(1 / 4) : ℝ)))
    have h6 := mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
    simp only [hdom]
    norm_num only at h5 h6 ⊢
    nlinarith
  have h := intervalIntegral.integral_mono_ae_restrict zero_le_one hdi hi
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  refine le_trans ?_ h
  simp only [hdom]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (A.1.const_mul _) (B.1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, A.2]
  have h1 : τ' ^ (-(3 / 4) + 1 : ℝ) ≤ 1 := rpow_le_one hτ'm.1 hτ'm.2 (by norm_num)
  have h2 : (1 - τ') ^ (-(3 / 4) + 1 : ℝ) ≤ 1 :=
    rpow_le_one (sub_nonneg.2 hτ'm.2) (by linarith [hτ'm.1]) (by norm_num)
  have h3 := B.2
  norm_num only at h1 h2 h3 ⊢
  have h4 : (τ' ^ (1 / 4 : ℝ) + (1 - τ') ^ (1 / 4 : ℝ)) / (1 / 4) ≤ 8 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h5 := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2 / 3)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
  nlinarith

/-! ### One cell -/

section Cell

variable {b m K l r : ℝ} {σ : ℝ → ℝ}

/-- The hypotheses on the density. -/
structure Dens (b m K : ℝ) (σ : ℝ → ℝ) : Prop where
  b0 : 0 ≤ b
  b1 : b < 1
  m0 : 0 < m
  K1 : 1 ≤ K
  lower : ∀ y ∈ Set.Ioo b 1, m * wden b y ≤ σ y
  upper : ∀ y ∈ Set.Ioo b 1, σ y ≤ K * m * wden b y
  int : IntervalIntegrable σ volume b 1

lemma Dens.nonneg (h : Dens b m K σ) {y : ℝ} (hy : y ∈ Set.Ioo b 1) : 0 ≤ σ y := by
  refine le_trans (mul_nonneg h.m0.le ?_) (h.lower y hy)
  exact div_nonneg (sqrt_nonneg _) (mul_nonneg (h.b0.trans hy.1.le) (sqrt_nonneg _))

lemma Dens.int_sub (h : Dens b m K σ) (hl : b ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable σ volume l r := by
  refine h.int.mono_set ?_
  rw [Set.uIcc_of_le hlr, Set.uIcc_of_le h.b1.le]
  exact Set.Icc_subset_Icc hl hr

/-- The mass of a cell from below. -/
lemma Dens.mass_ge (h : Dens b m K σ) (hl : b ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    m * (r - l) * sqrt (r - b) / (r * sqrt (1 - l)) ≤ 3 * ∫ y in l..r, σ y := by
  have hr0 : 0 < r := h.b0.trans_lt (hl.trans_lt hlr)
  have hl1 : 0 < 1 - l := by linarith
  set c := (l + r) / 2 with hc
  have hlc : l ≤ c := by linarith
  have hcr : c ≤ r := by linarith
  set v := m * (sqrt ((r - b) / 2) / (r * sqrt (1 - l))) with hv
  have hmono : ∫ _ in c..r, v ≤ ∫ y in c..r, σ y := by
    refine intervalIntegral.integral_mono_ae_restrict hcr intervalIntegrable_const
      (h.int_sub (hl.trans hlc) hcr hr) ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy1 : y ∈ Set.Ioo b 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h.m0.le) (h.lower y hy1)
    have hy0 : 0 < y := h.b0.trans_lt hy1.1
    have h1y : 0 < 1 - y := sub_pos.2 hy1.2
    refine div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (by linarith [hy.1]))
      (mul_pos hy0 (sqrt_pos.2 h1y)) ?_
    exact mul_le_mul hy.2.le (sqrt_le_sqrt (by linarith [hy.1])) (sqrt_nonneg _) hr0.le
  have hsplit : ∫ y in c..r, σ y ≤ ∫ y in l..r, σ y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.int_sub hl hlc (hcr.trans hr))
      (h.int_sub (hl.trans hlc) hcr hr)]
    have : 0 ≤ ∫ y in l..c, σ y := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hlc ?_
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact h.nonneg ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have h2 : sqrt (r - b) ≤ 3 / 2 * sqrt ((r - b) / 2) := by
    have e : 3 / 2 * sqrt ((r - b) / 2) = sqrt (9 / 4 * ((r - b) / 2)) := by
      rw [sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    rw [e]
    exact sqrt_le_sqrt (by linarith)
  have hd : 0 < r * sqrt (1 - l) := mul_pos hr0 (sqrt_pos.2 hl1)
  have e : (r - c) * v = m * (r - l) / (2 * (r * sqrt (1 - l))) * sqrt ((r - b) / 2) := by
    rw [hv, hc]
    ring
  have e2 : m * (r - l) * sqrt (r - b) / (r * sqrt (1 - l)) =
      2 * (m * (r - l) / (2 * (r * sqrt (1 - l))) * sqrt (r - b)) := by ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ m * (r - l) / (2 * (r * sqrt (1 - l))) from
      div_nonneg (mul_nonneg h.m0.le (by linarith)) (by positivity))
  nlinarith

/-- The density of a cell, rescaled to `(0,1)`, is dominated by the arcsine density. -/
lemma Dens.rescaled_le (h : Dens b m K σ) (hl : b ≤ l) (hlr : l < r) (hr : r ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (r - l) * σ (l + (r - l) * u) ∧
      (r - l) * σ (l + (r - l) * u) ≤
        K * (m * (r - l) * sqrt (r - b) / (r * sqrt (1 - l))) *
          (u * (1 - u)) ^ (-(1 / 2) : ℝ) := by
  set t := l + (r - l) * u with ht
  have hh : 0 < r - l := sub_pos.2 hlr
  have h1 := mul_pos hh hu.1
  have h2 := mul_pos hh (sub_pos.2 hu.2)
  have htl : l < t := by linarith
  have htr : t < r := by linarith
  have htm : t ∈ Set.Ioo b 1 := ⟨hl.trans_lt htl, htr.trans_le hr⟩
  refine ⟨mul_nonneg hh.le (h.nonneg htm), ?_⟩
  have hr0 : 0 < r := h.b0.trans_lt (hl.trans_lt hlr)
  have ht0 : 0 < t := h.b0.trans_lt htm.1
  have hl1 : 0 < 1 - l := by linarith
  have h1t : 0 < 1 - t := sub_pos.2 htm.2
  have huu : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu.2)
  have hw : wden b t ≤ sqrt (r - b) / (r * sqrt (1 - l) * sqrt (u * (1 - u))) := by
    have htb : 0 ≤ t - b := sub_nonneg.2 htm.1.le
    have hrb : 0 ≤ r - b := by linarith
    have hru : r * u ≤ t := by
      have := mul_nonneg (h.b0.trans hl) (sub_nonneg.2 hu.2.le)
      nlinarith
    have h1u : (1 - l) * (1 - u) ≤ 1 - t := by
      have := mul_nonneg (sub_nonneg.2 hr) hu.1.le
      nlinarith
    have h3 : (t - b) * r ≤ (r - b) * t := by
      have := mul_nonneg h.b0 (sub_nonneg.2 htr.le)
      nlinarith
    unfold wden
    rw [div_le_div_iff₀ (mul_pos ht0 (sqrt_pos.2 h1t))
      (mul_pos (mul_pos hr0 (sqrt_pos.2 hl1)) (sqrt_pos.2 huu))]
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : (sqrt (t - b) * (r * sqrt (1 - l) * sqrt (u * (1 - u)))) ^ 2 =
        (t - b) * r * (r * u) * ((1 - l) * (1 - u)) := by
      rw [mul_pow, mul_pow, mul_pow, sq_sqrt htb, sq_sqrt hl1.le, sq_sqrt huu.le]
      ring
    have e2 : (sqrt (r - b) * (t * sqrt (1 - t))) ^ 2 = (r - b) * t * t * (1 - t) := by
      rw [mul_pow, mul_pow, sq_sqrt hrb, sq_sqrt h1t.le]
      ring
    rw [e1, e2]
    refine mul_le_mul (mul_le_mul h3 hru (mul_nonneg hr0.le hu.1.le) ?_) h1u
      (mul_nonneg hl1.le (sub_nonneg.2 hu.2.le)) ?_
    · exact mul_nonneg hrb ht0.le
    · exact mul_nonneg (mul_nonneg hrb ht0.le) ht0.le
  have h4 := (h.upper t htm).trans (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (zero_le_one.trans h.K1) h.m0.le))
  refine (mul_le_mul_of_nonneg_left h4 hh.le).trans_eq ?_
  rw [rpow_neg huu.le, ← sqrt_eq_rpow]
  ring

lemma Dens.integral_rescale (l r : ℝ) (g : ℝ → ℝ) :
    ∫ y in l..r, g y = ∫ u in (0 : ℝ)..1, (r - l) * g (l + (r - l) * u) := by
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_add_mul g (a := 0) (b := 1) (r - l) l
  rw [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at h
  exact h.symm

/-- The mass of a cell from above. -/
lemma Dens.mass_le (h : Dens b m K σ) (hl : b ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    ∫ y in l..r, σ y ≤ 8 * K * (m * (r - l) * sqrt (r - b) / (r * sqrt (1 - l))) := by
  set C := K * (m * (r - l) * sqrt (r - b) / (r * sqrt (1 - l))) with hC
  have hr0 : 0 < r := h.b0.trans_lt (hl.trans_lt hlr)
  have hC0 : 0 ≤ C := by
    refine mul_nonneg (zero_le_one.trans h.K1) (div_nonneg ?_ (by positivity))
    exact mul_nonneg (mul_nonneg h.m0.le (sub_nonneg.2 hlr.le)) (sqrt_nonneg _)
  have B := integrable_rpow_mul_one_sub (p := -(1 / 2)) (by norm_num) (by norm_num)
  have hi : IntervalIntegrable (fun u => (r - l) * σ (l + (r - l) * u)) volume 0 1 := by
    have h1 := (h.int_sub hl hlr.le hr).comp_add_left l
    rw [sub_self] at h1
    have h2 := h1.comp_mul_left (c := r - l)
    rw [zero_div, div_self (sub_pos.2 hlr).ne'] at h2
    exact h2.const_mul _
  rw [Dens.integral_rescale l r σ]
  refine (intervalIntegral.integral_mono_ae_restrict zero_le_one hi (B.1.const_mul C) ?_).trans ?_
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (h.rescaled_le hl hlr hr hu).2
  · rw [intervalIntegral.integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left B.2 hC0
    norm_num only at h1 ⊢
    refine h1.trans_eq ?_
    rw [hC]
    ring

/-- The near-field lower bound for a cell of mass one. -/
lemma Dens.integral_log_ge (h : Dens b m K σ) (hl : b ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hmass : ∫ y in l..r, σ y = 1) {s : ℝ}
    (hi : IntervalIntegrable (fun y => log |s - y| * σ y) volume l r) :
    log (r - l) - 168 * K ≤ ∫ y in l..r, log |s - y| * σ y := by
  have hh : 0 < r - l := sub_pos.2 hlr
  set τ := (s - l) / (r - l) with hτ
  set g : ℝ → ℝ := fun u => (r - l) * σ (l + (r - l) * u) with hg
  have h3 := h.mass_ge hl hlr hr
  rw [hmass, mul_one] at h3
  have hK0 : 0 ≤ K := zero_le_one.trans h.K1
  have hgb : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g u ∧ g u ≤ 3 * K * (u * (1 - u)) ^ (-(1 / 2) : ℝ) := by
    intro u hu
    have h1 := h.rescaled_le hl hlr hr hu
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg
      (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) _))⟩
    rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left h3 hK0
  have hgi : IntervalIntegrable g volume 0 1 := by
    have h1 := (h.int_sub hl hlr.le hr).comp_add_left l
    rw [sub_self] at h1
    have h2 := h1.comp_mul_left (c := r - l)
    rw [zero_div, div_self hh.ne'] at h2
    exact h2.const_mul _
  have hFi : IntervalIntegrable
      (fun u => (r - l) * (log |s - (l + (r - l) * u)| * σ (l + (r - l) * u))) volume 0 1 := by
    have h1 := hi.comp_add_left l
    rw [sub_self] at h1
    have h2 := h1.comp_mul_left (c := r - l)
    rw [zero_div, div_self hh.ne'] at h2
    exact h2.const_mul _
  have hae : ∀ᵐ u : ℝ, (r - l) * (log |s - (l + (r - l) * u)| * σ (l + (r - l) * u)) =
      log (r - l) * g u + log |τ - u| * g u := by
    filter_upwards [Measure.ae_ne volume τ] with u hu
    have e : s - (l + (r - l) * u) = (r - l) * (τ - u) := by
      rw [hτ]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hh, log_mul hh.ne' (abs_ne_zero.2 (sub_ne_zero.2 hu.symm))]
    simp only [hg]
    ring
  have hlg : IntervalIntegrable (fun u => log |τ - u| * g u) volume 0 1 := by
    refine (hFi.sub (hgi.const_mul (log (r - l)))).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with u hu
    rw [hu]
    ring
  have key := integral_log_arcsine_ge hgb (mul_nonneg (by norm_num) hK0) hlg
  have hm1 : ∫ u in (0 : ℝ)..1, g u = 1 := (Dens.integral_rescale l r σ).symm.trans hmass
  rw [Dens.integral_rescale l r (fun y => log |s - y| * σ y),
    intervalIntegral.integral_congr_ae (hae.mono fun u hu _ => hu),
    intervalIntegral.integral_add (hgi.const_mul _) hlg, intervalIntegral.integral_const_mul, hm1]
  linarith

end Cell

lemma log_one_add_ge {t : ℝ} (ht : |t| ≤ 1 / 2) : t - 2 * t ^ 2 ≤ log (1 + t) := by
  have h := abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, abs_neg, sub_neg_eq_add, zero_add, pow_one, Nat.cast_zero,
    div_one] at h
  have h2 : |t| ^ (1 + 1) / (1 - |t|) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ (by linarith), show (1 + 1 : ℕ) = 2 from rfl, sq_abs]
    have := mul_le_mul_of_nonneg_left ht (sq_nonneg t)
    nlinarith
  have h3 := (abs_le.1 (h.trans h2)).1
  linarith

/-- The far-field bound for a cell of mass one, with the point at the mean. -/
lemma log_sub_mean_le {σ : ℝ → ℝ} {l r s z : ℝ} (hlr : l < r)
    (hσ : ∀ y ∈ Set.Ioo l r, 0 ≤ σ y) (hσi : IntervalIntegrable σ volume l r)
    (hmass : ∫ y in l..r, σ y = 1) (hz : ∫ y in l..r, y * σ y = z) (hzm : z ∈ Set.Icc l r)
    (hi : IntervalIntegrable (fun y => log |s - y| * σ y) volume l r) {a : ℝ} (ha : 0 < a)
    (haf : 2 * (r - l) ≤ a) (hdist : ∀ y ∈ Set.Icc l r, a ≤ |s - y|) :
    log |s - z| - ∫ y in l..r, log |s - y| * σ y ≤ 2 * ((r - l) / a) ^ 2 := by
  have hsz : s - z ≠ 0 := abs_pos.1 (ha.trans_le (hdist z hzm))
  set h := r - l with hh
  set e := (h / a) ^ 2 with he
  have hzi : IntervalIntegrable (fun y => y * σ y) volume l r :=
    hσi.continuousOn_mul continuousOn_id
  have hmono : ∫ y in l..r, ((log |s - z| - 2 * e) * σ y + (z * σ y - y * σ y) / (s - z)) ≤
      ∫ y in l..r, log |s - y| * σ y := by
    refine intervalIntegral.integral_mono_ae_restrict hlr.le
      ((hσi.const_mul _).add (((hσi.const_mul _).sub hzi).div_const _)) hi ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    set t := (z - y) / (s - z) with ht
    have ht1 : |t| ≤ h / a := by
      rw [ht, abs_div]
      refine div_le_div₀ (sub_nonneg.2 hlr.le) ?_ ha (hdist z hzm)
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, hzm.1, hzm.2]
    have ht2 : |t| ≤ 1 / 2 := by
      refine ht1.trans ?_
      rw [div_le_iff₀ ha]
      linarith
    have esy : s - y = (s - z) * (1 + t) := by
      rw [ht]
      field_simp
      ring
    have h1t : 0 < 1 + t := by linarith [(abs_le.1 ht2).1]
    have hlog : log |s - z| + t - 2 * e ≤ log |s - y| := by
      rw [esy, abs_mul, abs_of_pos h1t, log_mul (abs_ne_zero.2 hsz) h1t.ne']
      have h3 := log_one_add_ge ht2
      have h4 : t ^ 2 ≤ e := by
        rw [he, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
      linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hlog (hσ y hy))
    rw [ht]
    ring
  rw [intervalIntegral.integral_add (hσi.const_mul _) (((hσi.const_mul _).sub hzi).div_const _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hσi.const_mul _) hzi, intervalIntegral.integral_const_mul,
    hmass, hz] at hmono
  rw [mul_one, mul_one, sub_self, zero_div, add_zero] at hmono
  linarith

/-! ### All the cells -/

lemma sum_shift_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f) (t : Finset ℕ)
    (φ : ℕ → ℕ) (hφ : Set.InjOn φ t) : ∑ i ∈ t, f (φ i) ≤ ∑' k, f k := by
  rw [← Finset.sum_image (f := f) hφ]
  exact hs.sum_le_tsum _ fun k _ => hf k

set_option maxHeartbeats 2000000 in
/-- **Discretization.** The points are the means of the unit cells. -/
theorem exists_discretization (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, ∀ (b m : ℝ) (σ : ℝ → ℝ) (J : ℕ),
    Dens b m K σ → ∫ y in b..1, σ y = J →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun y => log |s - y| * σ y) volume b 1) →
    ∃ z : ℕ → ℝ, StrictMonoOn z (Set.Iio J) ∧ (∀ i < J, z i ∈ Set.Ioo b 1) ∧
      ∫ y in b..1, log y * σ y ≤ ∑ i ∈ Finset.range J, log (z i) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (∀ i < J, s ≠ z i) →
        ∑ i ∈ Finset.range J, log |s - z i| ≤ (∫ y in b..1, log |s - y| * σ y) + C := by
  set D : ℝ := 1728 * K ^ 2 with hD
  set Cn : ℝ := log 3 + 168 * K with hCn
  set E : ℝ := max (9 / 2 * D ^ (2 / 3 : ℝ)) (Cn * (27 * D) ^ (2 / 3 : ℝ)) with hE
  set g : ℕ → ℝ := fun k => ((k : ℝ) ^ (4 / 3 : ℝ))⁻¹ with hg
  have hgs : Summable g := summable_nat_rpow_inv.2 (by norm_num)
  have hg0 : ∀ k, 0 ≤ g k := fun k => inv_nonneg.2 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hK0 : 0 < K := by linarith
  have hD0 : 0 < D := by positivity
  have hCn0 : 0 ≤ Cn := add_nonneg (log_nonneg (by norm_num)) (by positivity)
  have hE0 : 0 ≤ E := le_max_of_le_left (by positivity)
  refine ⟨2 * (E * ∑' k, g k) + Cn, fun b m σ J h htot hlog => ?_⟩
  set F : ℝ → ℝ := fun y => ∫ t in b..y, σ t with hF
  have hFsub : ∀ x y, b ≤ x → x ≤ y → y ≤ 1 → F y - F x = ∫ t in x..y, σ t := by
    intro x y hx hxy hy
    rw [hF]
    exact intervalIntegral.integral_interval_sub_left
      (h.int_sub le_rfl (hx.trans hxy) hy) (h.int_sub le_rfl hx (hxy.trans hy))
  have hFmono : StrictMonoOn F (Set.Icc b 1) := by
    intro x hx y hy hxy
    have h1 := h.mass_ge hx.1 hxy hy.2
    rw [← hFsub x y hx.1 hxy.le hy.2] at h1
    have h2 : 0 < m * (y - x) * sqrt (y - b) / (y * sqrt (1 - x)) := by
      have hyb : 0 < y - b := by linarith [hx.1]
      have hy0 : 0 < y := by linarith [h.b0]
      have hx1 : 0 < 1 - x := by linarith [hy.2]
      exact div_pos (mul_pos (mul_pos h.m0 (sub_pos.2 hxy)) (sqrt_pos.2 hyb))
        (mul_pos hy0 (sqrt_pos.2 hx1))
    linarith
  have hFc : ContinuousOn F (Set.Icc b 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := b) (b := 1) (f := σ)
      (μ := volume) (by rw [← intervalIntegrable_iff' ]; exact h.int)
    rwa [Set.uIcc_of_le h.b1.le] at this
  have hFb : F b = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = J := htot
  have hex : ∀ i : ℕ, ∃ x : ℝ, i ≤ J → x ∈ Set.Icc b 1 ∧ F x = i := by
    intro i
    by_cases hi : i ≤ J
    · have h1 := intermediate_value_Icc h.b1.le hFc
      rw [hFb, hF1] at h1
      obtain ⟨x, hx, e⟩ := h1 ⟨Nat.cast_nonneg i, by exact_mod_cast hi⟩
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose L hL using hex
  have hLmono : ∀ i j, i < j → j ≤ J → L i < L j := by
    intro i j hij hj
    have h1 := hL i (hij.le.trans hj)
    have h2 := hL j hj
    rw [← hFmono.lt_iff_lt h1.1 h2.1, h1.2, h2.2]
    exact_mod_cast hij
  have hLle : ∀ i j, i ≤ j → j ≤ J → L i ≤ L j := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | h
    exacts [(hLmono i j h hj).le, h ▸ le_rfl]
  have hL0 : L 0 = b := by
    refine hFmono.injOn (hL 0 (Nat.zero_le _)).1 ⟨le_rfl, h.b1.le⟩ ?_
    rw [(hL 0 (Nat.zero_le _)).2, hFb, Nat.cast_zero]
  have hLJ : L J = 1 := by
    refine hFmono.injOn (hL J le_rfl).1 ⟨h.b1.le, le_rfl⟩ ?_
    rw [(hL J le_rfl).2, hF1]
  have hmassL : ∀ i j, i ≤ j → j ≤ J → ∫ t in L i..L j, σ t = (j : ℝ) - i := by
    intro i j hij hj
    have h1 := hL i (hij.trans hj)
    have h2 := hL j hj
    rw [← hFsub _ _ h1.1.1 (hLle i j hij hj) h2.1.2, h1.2, h2.2]
  have hcell : ∀ i < J, b ≤ L i ∧ L i < L (i + 1) ∧ L (i + 1) ≤ 1 ∧
      ∫ t in L i..L (i + 1), σ t = 1 := by
    intro i hi
    refine ⟨(hL i hi.le).1.1, hLmono i (i + 1) (Nat.lt_succ_self _) hi, (hL _ hi).1.2, ?_⟩
    rw [hmassL i (i + 1) (Nat.le_succ _) hi]
    push_cast
    ring
  have hlogc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i < J,
      IntervalIntegrable (fun y => log |s - y| * σ y) volume (L i) (L (i + 1)) := by
    intro s hs i hi
    obtain ⟨c1, c2, c3, _⟩ := hcell i hi
    refine (hlog s hs).mono_set ?_
    rw [Set.uIcc_of_le c2.le, Set.uIcc_of_le h.b1.le]
    exact Set.Icc_subset_Icc c1 c3
  have hsumcells : ∀ f : ℝ → ℝ, (∀ i < J, IntervalIntegrable f volume (L i) (L (i + 1))) →
      ∑ i ∈ Finset.range J, ∫ y in L i..L (i + 1), f y = ∫ y in b..1, f y := by
    intro f hf
    rw [intervalIntegral.sum_integral_adjacent_intervals hf, hL0, hLJ]
  set z : ℕ → ℝ := fun i => ∫ y in L i..L (i + 1), y * σ y with hz
  have hzi : ∀ i < J, IntervalIntegrable (fun y => y * σ y) volume (L i) (L (i + 1)) := by
    intro i hi
    obtain ⟨c1, c2, c3, _⟩ := hcell i hi
    exact (h.int_sub c1 c2.le c3).continuousOn_mul continuousOn_id
  have hzm : ∀ i < J, z i ∈ Set.Ioo (L i) (L (i + 1)) := by
    intro i hi
    obtain ⟨c1, c2, c3, c4⟩ := hcell i hi
    have hσi := h.int_sub c1 c2.le c3
    have pos : ∀ f : ℝ → ℝ, Continuous f → (∀ y ∈ Set.Ioo (L i) (L (i + 1)), 0 < f y) →
        0 < ∫ y in L i..L (i + 1), f y * σ y := by
      intro f hf hfp
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hσi.continuousOn_mul hf.continuousOn) (fun y hy => mul_pos (hfp y hy) ?_) c2
      have hy1 : y ∈ Set.Ioo b 1 := ⟨c1.trans_lt hy.1, hy.2.trans_le c3⟩
      refine lt_of_lt_of_le (mul_pos h.m0 ?_) (h.lower y hy1)
      exact div_pos (sqrt_pos.2 (sub_pos.2 hy1.1))
        (mul_pos (h.b0.trans_lt hy1.1) (sqrt_pos.2 (sub_pos.2 hy1.2)))
    have e : ∀ c : ℝ, ∫ y in L i..L (i + 1), (y - c) * σ y = z i - c := by
      intro c
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (hzi i hi) (hσi.const_mul c),
        intervalIntegral.integral_const_mul, c4, mul_one]
    have e' : ∀ c : ℝ, ∫ y in L i..L (i + 1), (c - y) * σ y = c - z i := by
      intro c
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (hσi.const_mul c) (hzi i hi),
        intervalIntegral.integral_const_mul, c4, mul_one]
    constructor
    · have := pos (fun y => y - L i) (by fun_prop) fun y hy => sub_pos.2 hy.1
      rw [e] at this
      linarith
    · have := pos (fun y => L (i + 1) - y) (by fun_prop) fun y hy => sub_pos.2 hy.2
      rw [e'] at this
      linarith
  have hzb : ∀ i < J, z i ∈ Set.Ioo b 1 := by
    intro i hi
    obtain ⟨c1, _, c3, _⟩ := hcell i hi
    exact ⟨c1.trans_lt (hzm i hi).1, (hzm i hi).2.trans_le c3⟩
  refine ⟨z, ?_, hzb, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' : i < J := hi
    have hj' : j < J := hj
    exact (hzm i hi').2.trans_le ((hLle (i + 1) j hij hj'.le).trans (hzm j hj').1.le)
  · have hl0 : ∀ i < J, IntervalIntegrable (fun y => log y * σ y) volume (L i) (L (i + 1)) := by
      intro i hi
      refine (hlogc 0 (by norm_num) i hi).congr fun y _ => ?_
      simp only [zero_sub, abs_neg, log_abs]
    rw [← hsumcells _ hl0]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    obtain ⟨c1, c2, c3, c4⟩ := hcell i hi
    have hσi := h.int_sub c1 c2.le c3
    have hz0 : 0 < z i := h.b0.trans_lt (hzb i hi).1
    have hr : IntervalIntegrable (fun y => log (z i) * σ y + (y * σ y - z i * σ y) / z i)
        volume (L i) (L (i + 1)) :=
      (hσi.const_mul _).add (((hzi i hi).sub (hσi.const_mul _)).div_const _)
    refine (intervalIntegral.integral_mono_ae_restrict c2.le (hl0 i hi) hr ?_).trans_eq ?_
    · rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy1 : y ∈ Set.Ioo b 1 := ⟨c1.trans_lt hy.1, hy.2.trans_le c3⟩
      have hy0 : 0 < y := h.b0.trans_lt hy1.1
      have h1 := log_le_sub_one_of_pos (div_pos hy0 hz0)
      rw [log_div hy0.ne' hz0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right
        (show log y ≤ log (z i) + (y / z i - 1) by linarith) (h.nonneg hy1)
      refine h2.trans_eq ?_
      field_simp
    · rw [intervalIntegral.integral_add (hσi.const_mul _)
        (((hzi i hi).sub (hσi.const_mul _)).div_const _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_sub (hzi i hi) (hσi.const_mul _),
        intervalIntegral.integral_const_mul, c4, mul_one, mul_one]
      change log (z i) + (z i - z i) / z i = log (z i)
      rw [sub_self, zero_div, add_zero]
  · intro s hs hsz
    have hex0 : ∃ i, s ≤ L i := ⟨J, hLJ ▸ hs.2⟩
    set i0 := Nat.find hex0 with hi0
    set i1 := Nat.findGreatest (fun i => L i ≤ s) J with hi1
    set err : ℕ → ℝ := fun i => log |s - z i| - ∫ y in L i..L (i + 1), log |s - y| * σ y with herr
    -- the near field
    have near : ∀ i < J, (∃ y ∈ Set.Icc (L i) (L (i + 1)), |s - y| ≤ 2 * (L (i + 1) - L i)) →
        err i ≤ Cn := by
      intro i hi ⟨y, hy, hyd⟩
      obtain ⟨c1, c2, c3, c4⟩ := hcell i hi
      have hh : 0 < L (i + 1) - L i := sub_pos.2 c2
      have h1 := h.integral_log_ge c1 c2 c3 c4 (hlogc s hs i hi)
      have h2 : |s - z i| ≤ 3 * (L (i + 1) - L i) := by
        have h3 := abs_sub_le s y (z i)
        have h4 : |y - z i| ≤ L (i + 1) - L i := by
          have := hzm i hi
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, this.1, this.2]
        linarith
      have h5 := log_le_log (abs_pos.2 (sub_ne_zero.2 (hsz i hi))) h2
      rw [log_mul (by norm_num) hh.ne'] at h5
      simp only [herr, hCn]
      linarith
    -- the two sides
    have side : ∀ i < J, ∀ k : ℕ, 1 ≤ k → ∀ l' r' : ℝ, b ≤ l' → l' ≤ L i → L (i + 1) ≤ r' →
        r' ≤ 1 → ∫ t in l'..r', σ t = k → ∀ a : ℝ, 0 ≤ a →
        (∀ y ∈ Set.Icc (L i) (L (i + 1)), a ≤ |s - y|) →
        (∃ y ∈ Set.Icc (L i) (L (i + 1)), |s - y| ≤ a) →
        r' - l' ≤ a + (L (i + 1) - L i) → err i ≤ E * g k := by
      intro i hi k hk l' r' hl' hli hir hr' hmass' a ha hdist hatt hwidth
      obtain ⟨c1, c2, c3, c4⟩ := hcell i hi
      set l := L i with hl
      set r := L (i + 1) with hr
      have hh : 0 < r - l := sub_pos.2 c2
      set H := r' - l' with hH
      have hH0 : 0 < H := by linarith
      set ρ := (r - l) / H with hρ
      have hρ0 : 0 < ρ := div_pos hh hH0
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hρ3 : ρ ^ 3 ≤ D / (k : ℝ) ^ 2 := by
        have h1 := h.mass_ge c1 c2 c3
        rw [c4, mul_one] at h1
        have h2 := h.mass_le hl' (show l' < r' by linarith) hr'
        rw [hmass', ← hH] at h2
        have hr0 : 0 < r := h.b0.trans_lt (c1.trans_lt c2)
        have hr'0 : 0 < r' := hr0.trans_le hir
        have hl1 : 0 < 1 - l := by linarith
        have hl'1 : 0 < 1 - l' := by linarith
        have hrb : 0 < r - b := by linarith
        have hr'b : 0 < r' - b := by linarith
        set P := sqrt (r - b) with hP
        set P' := sqrt (r' - b) with hP'
        set Q := r * sqrt (1 - l) with hQ
        set Q' := r' * sqrt (1 - l') with hQ'
        have hP0 : 0 < P := sqrt_pos.2 hrb
        have hP'0 : 0 < P' := sqrt_pos.2 hr'b
        have hQ0 : 0 < Q := mul_pos hr0 (sqrt_pos.2 hl1)
        have hQQ : Q ≤ Q' := mul_le_mul hir (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _) hr'0.le
        have hQ'0 : 0 < Q' := hQ0.trans_le hQQ
        rw [div_le_iff₀ hQ0] at h1
        have h2' : (k : ℝ) * Q' ≤ 8 * K * (m * H * P') := by
          rw [mul_div_assoc', le_div_iff₀ hQ'0] at h2
          exact h2
        have h3 : (k : ℝ) * ((r - l) * P) ≤ 24 * K * (H * P') := by
          have h4 : (k : ℝ) * (m * (r - l) * P) ≤ (k : ℝ) * (3 * Q') :=
            mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hk0.le
          have h5 : m * ((k : ℝ) * ((r - l) * P)) ≤ m * (24 * K * (H * P')) := by nlinarith
          exact le_of_mul_le_mul_left h5 h.m0
        have h6 : ρ / 2 * (r' - b) ≤ r - b := by
          rw [hρ, div_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hH0 two_pos)]
          have h7 : r' - b ≤ H + (r - b) := by linarith
          have h8 : r - l ≤ r - b := by linarith
          have h9 : r - l ≤ H := by linarith
          have h10 := mul_le_mul_of_nonneg_left h7 hh.le
          have h11 := mul_le_mul_of_nonneg_right h8 hH0.le
          have h12 := mul_le_mul_of_nonneg_right h9 hrb.le
          nlinarith
        have h13 : ρ / 2 * P' ^ 2 ≤ P ^ 2 := by
          rwa [sq_sqrt hr'b.le, sq_sqrt hrb.le]
        have h14 : (k : ℝ) * ρ * P ≤ 24 * K * P' := by
          have e : (r - l) = ρ * H := by rw [hρ, div_mul_cancel₀ _ hH0.ne']
          rw [e] at h3
          refine le_of_mul_le_mul_left ?_ hH0
          linear_combination h3
        have h15 := pow_le_pow_left₀ (by positivity) h14 2
        have h16 : (k : ℝ) ^ 2 * ρ ^ 3 / 2 * P' ^ 2 ≤ (24 * K) ^ 2 * P' ^ 2 := by
          have h17 := mul_le_mul_of_nonneg_left h13
            (show (0 : ℝ) ≤ (k : ℝ) ^ 2 * ρ ^ 2 by positivity)
          nlinarith
        have h18 := le_of_mul_le_mul_right h16 (pow_pos hP'0 2)
        rw [le_div_iff₀ (pow_pos hk0 2), hD]
        nlinarith [sq_nonneg K]
      have hgk : ∀ c : ℝ, 0 ≤ c → (c / (k : ℝ) ^ 2) ^ (2 / 3 : ℝ) = c ^ (2 / 3 : ℝ) * g k := by
        intro c hc
        rw [div_rpow hc (sq_nonneg _), ← rpow_natCast (k : ℝ) 2, ← rpow_mul hk0.le]
        norm_num [hg, div_eq_mul_inv]
      have hρ2 : ρ ^ 2 = (ρ ^ 3) ^ (2 / 3 : ℝ) := by
        rw [← rpow_natCast ρ 3, ← rpow_mul hρ0.le]
        norm_num
      by_cases hfar : 2 * (r - l) < a
      · have ha0 : 0 < a := by linarith
        have h1 := log_sub_mean_le (σ := σ) (s := s) (z := z i) c2
          (fun y hy => h.nonneg ⟨c1.trans_lt hy.1, hy.2.trans_le c3⟩)
          (h.int_sub c1 c2.le c3) c4 rfl (Set.Ioo_subset_Icc_self (hzm i hi))
          (hlogc s hs i hi) ha0 hfar.le hdist
        have h2 : (r - l) / a ≤ 3 / 2 * ρ := by
          rw [hρ, mul_div_assoc', div_le_div_iff₀ ha0 hH0]
          have h3 : H ≤ 3 / 2 * a := by linarith
          have := mul_le_mul_of_nonneg_left h3 hh.le
          nlinarith
        have h4 : ((r - l) / a) ^ 2 ≤ 9 / 4 * ρ ^ 2 := by
          refine (pow_le_pow_left₀ (div_nonneg hh.le ha0.le) h2 2).trans_eq ?_
          ring
        have h5 : ρ ^ 2 ≤ D ^ (2 / 3 : ℝ) * g k := by
          rw [hρ2, ← hgk D hD0.le]
          exact rpow_le_rpow (by positivity) hρ3 (by norm_num)
        have h6 : err i ≤ 9 / 2 * D ^ (2 / 3 : ℝ) * g k := by
          simp only [herr]
          linear_combination h1 + 2 * h4 + (9 / 2) * h5
        exact h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 k))
      · have hfar := not_lt.1 hfar
        obtain ⟨y, hy, hyd⟩ := hatt
        have h1 := near i hi ⟨y, hy, hyd.trans hfar⟩
        have h2 : 1 / 3 ≤ ρ := by
          rw [hρ, le_div_iff₀ hH0]
          linarith
        have h3 : 1 ≤ 27 * D / (k : ℝ) ^ 2 := by
          have h4 := (pow_le_pow_left₀ (by norm_num) h2 3).trans hρ3
          have h5 : 27 * D / (k : ℝ) ^ 2 = 27 * (D / (k : ℝ) ^ 2) := by ring
          rw [h5]
          linarith
        have h6 : 1 ≤ (27 * D) ^ (2 / 3 : ℝ) * g k := by
          rw [← hgk _ (by positivity)]
          exact one_le_rpow h3 (by norm_num)
        have h7 := mul_le_mul_of_nonneg_left h6 hCn0
        rw [mul_one, ← mul_assoc] at h7
        exact h1.trans (h7.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg0 k)))
    have right : ∀ i < J, s ≤ L i → err i ≤ E * g (i + 1 - i0) := by
      intro i hi hsi
      have h0 : i0 ≤ i := Nat.find_min' hex0 hsi
      have hsL : s ≤ L i0 := Nat.find_spec hex0
      obtain ⟨c1, c2, c3, c4⟩ := hcell i hi
      refine side i hi (i + 1 - i0) (by omega) (L i0) (L (i + 1)) (hL i0 (h0.trans hi.le)).1.1
        (hLle i0 i h0 hi.le) le_rfl c3 ?_ (L i - s) (sub_nonneg.2 hsi) ?_ ?_ ?_
      · rw [hmassL i0 (i + 1) (by omega) hi, Nat.cast_sub (by omega)]
      · intro y hy
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.1]
      · refine ⟨L i, ⟨le_rfl, c2.le⟩, ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsi)]
      · linarith
    have left : ∀ i < J, L (i + 1) ≤ s → err i ≤ E * g (i1 - i) := by
      intro i hi hsi
      have h0 : i + 1 ≤ i1 := Nat.le_findGreatest hi hsi
      have h1 : i1 ≤ J := Nat.findGreatest_le _
      have hsL : L i1 ≤ s := Nat.findGreatest_spec (P := fun i => L i ≤ s) hi hsi
      obtain ⟨c1, c2, c3, c4⟩ := hcell i hi
      refine side i hi (i1 - i) (by omega) (L i) (L i1) c1 le_rfl (hLle _ _ h0 h1)
        (hL i1 h1).1.2 ?_ (s - L (i + 1)) (sub_nonneg.2 hsi) ?_ ?_ ?_
      · rw [hmassL i i1 (by omega) h1, Nat.cast_sub (by omega)]
      · intro y hy
        rw [abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.2]
      · refine ⟨L (i + 1), ⟨c2.le, le_rfl⟩, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.2 hsi)]
      · linarith
    have each : ∀ i ∈ Finset.range J, err i ≤
        (if s ≤ L i then E * g (i + 1 - i0) else 0) +
        (if L (i + 1) ≤ s then E * g (i1 - i) else 0) +
        (if L i < s ∧ s < L (i + 1) then Cn else 0) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have n1 : ∀ k, 0 ≤ E * g k := fun k => mul_nonneg hE0 (hg0 k)
      have nn : ∀ (p : Prop) [Decidable p] (x : ℝ), 0 ≤ x → 0 ≤ if p then x else 0 := by
        intro p _ x hx
        split_ifs
        exacts [hx, le_rfl]
      have a1 := nn (s ≤ L i) _ (n1 (i + 1 - i0))
      have a2 := nn (L (i + 1) ≤ s) _ (n1 (i1 - i))
      have a3 := nn (L i < s ∧ s < L (i + 1)) _ hCn0
      rcases le_or_gt s (L i) with h1 | h1
      · simp only [h1, ite_true] at a1 ⊢
        linarith [right i hi h1]
      rcases le_or_gt (L (i + 1)) s with h2 | h2
      · simp only [h2, ite_true] at a2 ⊢
        linarith [left i hi h2]
      · have h3 : err i ≤ Cn := by
          refine near i hi ⟨s, ⟨h1.le, h2.le⟩, ?_⟩
          rw [sub_self, abs_zero]
          linarith [(hcell i hi).2.1]
        simp only [h1, h2, and_self, ite_true]
        linarith
    have hs1 : ∑ i ∈ Finset.range J, (if s ≤ L i then E * g (i + 1 - i0) else 0) ≤
        E * ∑' k, g k := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_shift_le hg0 hgs _ _ fun x hx y hy e => ?_) hE0
      have h1 : i0 ≤ x := Nat.find_min' hex0 (Finset.mem_filter.1 hx).2
      have h2 : i0 ≤ y := Nat.find_min' hex0 (Finset.mem_filter.1 hy).2
      omega
    have hs2 : ∑ i ∈ Finset.range J, (if L (i + 1) ≤ s then E * g (i1 - i) else 0) ≤
        E * ∑' k, g k := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_shift_le hg0 hgs _ _ fun x hx y hy e => ?_) hE0
      have key : ∀ x ∈ (Finset.range J).filter (fun i => L (i + 1) ≤ s), x + 1 ≤ i1 := by
        intro x hx
        have h := Finset.mem_filter.1 hx
        exact Nat.le_findGreatest (Finset.mem_range.1 h.1) h.2
      have h1 := key x hx
      have h2 := key y hy
      omega
    have hs3 : ∑ i ∈ Finset.range J, (if L i < s ∧ s < L (i + 1) then Cn else 0) ≤ Cn := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.range J).filter fun i => L i < s ∧ s < L (i + 1)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun x hx y hy => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        have hx1 := Finset.mem_range.1 hx1
        have hy1 := Finset.mem_range.1 hy1
        rcases lt_trichotomy x y with h | h | h
        · have := hLle (x + 1) y h hy1.le
          linarith [hx2.2, hy2.1]
        · exact h
        · have := hLle (y + 1) x h hx1.le
          linarith [hy2.2, hx2.1]
      exact mul_le_of_le_one_left hCn0 (by exact_mod_cast hc)
    have htotal := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htotal
    have e : ∑ i ∈ Finset.range J, err i = ∑ i ∈ Finset.range J, log |s - z i| -
        ∫ y in b..1, log |s - y| * σ y := by
      simp only [herr]
      rw [Finset.sum_sub_distrib, hsumcells _ fun i hi => hlogc s hs i hi]
    rw [e] at htotal
    linarith

end ErdosSymmetricRootCounts
