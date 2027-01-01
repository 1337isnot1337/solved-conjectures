import Conjectures.ExcursionCoverage.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Quantitative properties of the transforms `F` and `B` -/

open MeasureTheory Set

namespace ExcursionCoverage

lemma exp_expand (z : ℝ) : |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  rcases le_or_gt |z| 1 with h | h
  · refine (Real.abs_exp_sub_one_sub_id_le h).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg z) (Real.one_le_exp (abs_nonneg z))
  · have h1 : 0 ≤ Real.exp z - 1 - z := by linarith [Real.add_one_le_exp z]
    rw [abs_of_nonneg h1]
    have h2 : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.2 (le_abs_self z)
    have h3 : 1 ≤ z ^ 2 := by rw [← sq_abs]; nlinarith
    have h4 : -1 - z ≤ 0 ∨ z < -1 := by
      rcases le_or_gt (-1) z with h | h
      · left; linarith
      · right; exact h
    rcases h4 with h4 | h4
    · nlinarith [Real.exp_pos |z|]
    · have h5 : Real.exp z ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h6 : |z| + 1 ≤ Real.exp |z| := Real.add_one_le_exp _
      rw [abs_of_neg (by linarith : z < 0)] at *
      nlinarith

section F

variable {t t' : ℝ}

lemma neg_div_sq (t u : ℝ) : -t / u ^ 2 = -(t * (u ^ 2)⁻¹) := by ring

lemma meas_F (t : ℝ) : Measurable fun u : ℝ => Real.exp (-t / u ^ 2) := by fun_prop

lemma F_le_one_ptw (ht : 0 ≤ t) (u : ℝ) : Real.exp (-t / u ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_div_sq, neg_nonpos]; positivity

lemma intble_of_le {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ u, |f u| ≤ C) :
    IntegrableOn f (Ioo 0 1) :=
  Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => h u)

lemma intble_F (ht : 0 ≤ t) : IntegrableOn (fun u : ℝ => Real.exp (-t / u ^ 2)) (Ioo 0 1) :=
  intble_of_le (meas_F t) 1 fun u => by
    rw [abs_of_pos (Real.exp_pos _)]; exact F_le_one_ptw ht u

lemma setInt_const (c : ℝ) : ∫ _ in Ioo (0 : ℝ) 1, c = c := by simp

lemma F_pos (ht : 0 ≤ t) : 0 < F t := by
  rw [F, integral_pos_iff_support_of_nonneg (fun u => (Real.exp_pos _).le) (intble_F ht)]
  have : Function.support (fun u : ℝ => Real.exp (-t / u ^ 2)) = univ := by
    ext u; simp [(Real.exp_pos _).ne']
  rw [this]; simp

lemma F_le_one (ht : 0 ≤ t) : F t ≤ 1 := by
  refine le_trans ?_ (setInt_const 1).le
  exact integral_mono (intble_F ht) (integrable_const _) fun u => F_le_one_ptw ht u

lemma F_sub (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    F t - F t' = ∫ u in Ioo (0 : ℝ) 1, (Real.exp (-t / u ^ 2) - Real.exp (-t' / u ^ 2)) :=
  (integral_sub (intble_F ht) (intble_F ht')).symm

lemma F_anti (ht : 0 ≤ t) (h : t ≤ t') : F t' ≤ F t := by
  refine integral_mono (intble_F (ht.trans h)) (intble_F ht) fun u => ?_
  refine Real.exp_le_exp.2 ?_
  rw [neg_div_sq, neg_div_sq, neg_le_neg_iff]; gcongr

/-- `F` decreases at least linearly on bounded intervals. -/
lemma F_sub_ge (ht : 0 ≤ t) (h : t ≤ t') {t1 : ℝ} (h1 : t' ≤ t1) :
    Real.exp (-(4 * t1)) / 2 * (t' - t) ≤ F t - F t' := by
  have ht' := ht.trans h
  rw [F_sub ht ht']
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (-t / u ^ 2) - Real.exp (-t' / u ^ 2)) (Ioo 0 1) :=
    (intble_F ht).sub (intble_F ht')
  have h3 : ∀ u : ℝ, 0 ≤ Real.exp (-t / u ^ 2) - Real.exp (-t' / u ^ 2) := fun u => by
    rw [sub_nonneg]; refine Real.exp_le_exp.2 ?_
    rw [neg_div_sq, neg_div_sq, neg_le_neg_iff]; gcongr
  calc _ = ∫ _ in Ioo (1 / 2 : ℝ) 1, Real.exp (-(4 * t1)) * (t' - t) := by
        rw [setIntegral_const]; simp; norm_num; ring
    _ ≤ ∫ u in Ioo (1 / 2 : ℝ) 1, (Real.exp (-t / u ^ 2) - Real.exp (-t' / u ^ 2)) := by
        refine setIntegral_mono_on (integrable_const _) (h2.mono_set (Ioo_subset_Ioo_left (by norm_num)))
          measurableSet_Ioo fun u hu => ?_
        have hu2 : 0 < u ^ 2 := by have := hu.1; positivity
        have j1 : 1 ≤ (u ^ 2)⁻¹ := (one_le_inv₀ hu2).2 (by nlinarith [hu.1, hu.2])
        have j2 : (u ^ 2)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ hu2 (by norm_num)]; nlinarith [hu.1]
        rw [neg_div_sq, neg_div_sq]
        set j := (u ^ 2)⁻¹
        have e1 : Real.exp (-(t * j)) = Real.exp (-(t' * j)) * Real.exp ((t' - t) * j) := by
          rw [← Real.exp_add]; ring_nf
        have e2 : Real.exp (-(4 * t1)) ≤ Real.exp (-(t' * j)) := by
          refine Real.exp_le_exp.2 ?_; nlinarith
        have e3 : (t' - t) * j + 1 ≤ Real.exp ((t' - t) * j) := Real.add_one_le_exp _
        have e4 : t' - t ≤ (t' - t) * j := le_mul_of_one_le_right (by linarith) j1
        have e5 := Real.exp_pos (-(t' * j))
        rw [e1]
        calc _ ≤ Real.exp (-(t' * j)) * (t' - t) := by gcongr
          _ ≤ Real.exp (-(t' * j)) * (Real.exp ((t' - t) * j) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) e5.le
          _ = _ := by ring
    _ ≤ _ := setIntegral_mono_set h2 (Filter.Eventually.of_forall h3)
        (Ioo_subset_Ioo_left (by norm_num)).eventuallyLE

/-- `F` is Lipschitz away from zero. -/
lemma F_sub_le {t0 : ℝ} (h0 : 0 < t0) (ht : t0 ≤ t) (h : t ≤ t') : F t - F t' ≤ (t' - t) / t0 := by
  have ht0 : 0 ≤ t := h0.le.trans ht
  rw [F_sub ht0 (ht0.trans h), ← setInt_const ((t' - t) / t0)]
  refine integral_mono ((intble_F ht0).sub (intble_F (ht0.trans h))) (integrable_const _) fun u => ?_
  dsimp only
  rw [neg_div_sq, neg_div_sq]
  set j := (u ^ 2)⁻¹
  have hj : 0 ≤ j := by positivity
  have e1 : Real.exp (-(t' * j)) = Real.exp (-(t * j)) * Real.exp (-((t' - t) * j)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 := Real.add_one_le_exp (-((t' - t) * j))
  have e3 : Real.exp (-(t * j)) * (t * j) ≤ 1 := by
    have := Real.add_one_le_exp (t * j)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  have e4 : Real.exp (-(t * j)) * (t0 * j) ≤ 1 := le_trans (by gcongr) e3
  rw [le_div_iff₀ h0, e1]
  calc _ = Real.exp (-(t * j)) * (1 - Real.exp (-((t' - t) * j))) * t0 := by ring
    _ ≤ Real.exp (-(t * j)) * ((t' - t) * j) * t0 := by gcongr; linarith
    _ = (t' - t) * (Real.exp (-(t * j)) * (t0 * j)) := by ring
    _ ≤ (t' - t) * 1 := by gcongr
    _ = _ := mul_one _

/-- `-F'(t)`. -/
noncomputable def F1 (t : ℝ) : ℝ := ∫ u in Ioo (0 : ℝ) 1, (u ^ 2)⁻¹ * Real.exp (-t / u ^ 2)

lemma F1_ptw {t0 : ℝ} (h0 : 0 < t0) (ht : t0 ≤ t) (u : ℝ) :
    |(u ^ 2)⁻¹ * Real.exp (-t / u ^ 2)| ≤ 1 / t0 := by
  rw [neg_div_sq]
  set j := (u ^ 2)⁻¹
  have hj : 0 ≤ j := by positivity
  rw [abs_of_nonneg (by positivity), le_div_iff₀ h0]
  have := Real.add_one_le_exp (t * j)
  have h1 : t0 * j ≤ t * j := by gcongr
  rw [Real.exp_neg, mul_assoc, mul_comm, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith

lemma intble_F1 {t0 : ℝ} (h0 : 0 < t0) (ht : t0 ≤ t) :
    IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹ * Real.exp (-t / u ^ 2)) (Ioo 0 1) :=
  intble_of_le (by fun_prop) _ (F1_ptw h0 ht)

lemma F_expand {t0 h : ℝ} (h0 : 0 < t0) (ht : t0 ≤ t) (hh : |h| ≤ t0 / 2) :
    |F (t + h) - F t + h * F1 t| ≤ 8 / t0 ^ 2 * h ^ 2 := by
  have hh' := abs_le.1 hh
  have i1 := intble_F (t := t + h) (by linarith)
  have i2 := intble_F (t := t) (by linarith)
  have i3 := (intble_F1 h0 ht).const_mul h
  have e : F (t + h) - F t + h * F1 t = ∫ u in Ioo (0 : ℝ) 1,
      (Real.exp (-(t + h) / u ^ 2) - Real.exp (-t / u ^ 2) +
        h * ((u ^ 2)⁻¹ * Real.exp (-t / u ^ 2))) := by
    have e1 := integral_add (i1.sub i2) i3
    simp only [Pi.sub_apply] at e1
    rw [e1, integral_sub i1 i2, integral_const_mul]; rfl
  rw [e, ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (C := 8 / t0 ^ 2 * h ^ 2) (f := fun u : ℝ => (Real.exp (-(t + h) / u ^ 2) -
      Real.exp (-t / u ^ 2) + h * ((u ^ 2)⁻¹ * Real.exp (-t / u ^ 2)))) (by simp) fun u _ => ?_
  · simpa using this
  rw [neg_div_sq, neg_div_sq, Real.norm_eq_abs]
  set j := (u ^ 2)⁻¹
  have hj : 0 ≤ j := by positivity
  have e1 : Real.exp (-((t + h) * j)) = Real.exp (-(t * j)) * Real.exp (-(h * j)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-((t + h) * j)) - Real.exp (-(t * j)) + h * (j * Real.exp (-(t * j))) =
      Real.exp (-(t * j)) * (Real.exp (-(h * j)) - 1 - -(h * j)) := by rw [e1]; ring
  rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
  have e3 := exp_expand (-(h * j))
  have e4 : |-(h * j)| ≤ t0 / 2 * j := by rw [abs_neg, abs_mul, abs_of_nonneg hj]; gcongr
  calc _ ≤ Real.exp (-(t * j)) * ((-(h * j)) ^ 2 * Real.exp (t0 / 2 * j)) := by
        gcongr; exact e3.trans (by gcongr)
    _ ≤ Real.exp (-(t0 * j)) * ((-(h * j)) ^ 2 * Real.exp (t0 / 2 * j)) := by gcongr
    _ = h ^ 2 * (j ^ 2 * Real.exp (-(t0 / 2 * j))) := by
        have : Real.exp (-(t0 * j)) = Real.exp (-(t0 / 2 * j)) * Real.exp (-(t0 / 2 * j)) := by
          rw [← Real.exp_add]; ring_nf
        rw [this]
        have : Real.exp (-(t0 / 2 * j)) * Real.exp (t0 / 2 * j) = 1 := by
          rw [← Real.exp_add]; simp
        linear_combination h ^ 2 * j ^ 2 * Real.exp (-(t0 / 2 * j)) * this
    _ ≤ h ^ 2 * (8 / t0 ^ 2) := by
        gcongr
        have h1 := Real.quadratic_le_exp_of_nonneg (x := t0 / 2 * j) (by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        nlinarith [mul_nonneg h0.le hj]
    _ = _ := by ring

lemma F_le_small (ht : 0 < t) (ht1 : t ≤ 1) : F t ≤ 1 - √t / 2 := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have h1 : IntegrableOn (fun u : ℝ => 1 - Real.exp (-t / u ^ 2)) (Ioo 0 1) :=
    (integrable_const _).sub (intble_F ht.le)
  have h2 : √t / 2 ≤ ∫ u in Ioo (0 : ℝ) 1, (1 - Real.exp (-t / u ^ 2)) := by
    calc _ = ∫ _ in Ioo (0 : ℝ) (√t), (1 / 2 : ℝ) := by simp [hs.le]; ring
      _ ≤ ∫ u in Ioo (0 : ℝ) (√t), (1 - Real.exp (-t / u ^ 2)) := by
          refine setIntegral_mono_on (integrable_const _) (h1.mono_set (Ioo_subset_Ioo_right hs1))
            measurableSet_Ioo fun u hu => ?_
          have hu2 : 0 < u ^ 2 := by have := hu.1; positivity
          have : u ^ 2 ≤ t := by
            have := hu.1
            calc u ^ 2 ≤ √t ^ 2 := by gcongr; exact hu.2.le
              _ = t := Real.sq_sqrt ht.le
          have h3 : -t / u ^ 2 ≤ -1 := by rw [div_le_iff₀ hu2]; linarith
          have h4 : Real.exp (-t / u ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.2 h3
          have h5 : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
          linarith
      _ ≤ _ := setIntegral_mono_set h1
          (Filter.Eventually.of_forall fun u => sub_nonneg.2 (F_le_one_ptw ht.le u))
          (Ioo_subset_Ioo_right hs1).eventuallyLE
  rw [integral_sub (integrable_const _) (intble_F ht.le), setInt_const] at h2
  change √t / 2 ≤ 1 - F t at h2
  linarith

lemma F_near_one {e : ℝ} (he : 0 < e) : ∃ t0 > 0, ∀ t, 0 ≤ t → t ≤ t0 → 1 - e < F t := by
  wlog he1 : e ≤ 1 generalizing e
  · obtain ⟨t0, h0, h⟩ := this one_pos le_rfl
    exact ⟨t0, h0, fun t ht ht' => lt_of_le_of_lt (by linarith) (h t ht ht')⟩
  refine ⟨(e / 4) ^ 2 * (e / 4), by positivity, fun t ht ht' => ?_⟩
  have h1 := intble_F ht
  have h2 : ∫ _ in Ioo (e / 4) 1, (1 - e / 4) ≤ ∫ u in Ioo (e / 4) 1, Real.exp (-t / u ^ 2) := by
    refine setIntegral_mono_on (integrable_const _) (h1.mono_set (Ioo_subset_Ioo_left (by positivity)))
      measurableSet_Ioo fun u hu => ?_
    have h3 : t / u ^ 2 ≤ e / 4 := by
      have : (e / 4) ^ 2 ≤ u ^ 2 := by gcongr; exact hu.1.le
      have h0 : 0 < u ^ 2 := lt_of_lt_of_le (by positivity) this
      rw [div_le_iff₀ h0]; nlinarith
    have := Real.add_one_le_exp (-t / u ^ 2)
    rw [neg_div] at *
    linarith
  have h3 : ∫ u in Ioo (e / 4) 1, Real.exp (-t / u ^ 2) ≤ F t :=
    setIntegral_mono_set h1 (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
      (Ioo_subset_Ioo_left (by positivity)).eventuallyLE
  rw [setIntegral_const] at h2
  simp only [Real.volume_real_Ioo_of_le (show e / 4 ≤ 1 by linarith), smul_eq_mul] at h2
  nlinarith

end F

section B

variable {s s' : ℝ}

lemma intble_inv_sq {c : ℝ} (hc : 0 < c) : IntegrableOn (fun v : ℝ => 1 / v ^ 2) (Ioi c) := by
  have := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc
  refine this.congr_fun (fun v hv => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg (hc.trans hv).le]; norm_num

lemma int_inv_sq {c : ℝ} (hc : 0 < c) : ∫ v in Ioi c, 1 / v ^ 2 = 1 / c := by
  have := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hc
  rw [← setIntegral_congr_fun measurableSet_Ioi (f := fun v : ℝ => v ^ (-2 : ℝ)), this]
  · norm_num [Real.rpow_neg_one]
  · intro v hv
    dsimp only
    rw [Real.rpow_neg (hc.trans hv).le]; norm_num

lemma B_ptw {v : ℝ} (hv : 1 < v) (hs : 0 ≤ s) :
    0 ≤ Real.exp (s / v ^ 2) - 1 ∧ Real.exp (s / v ^ 2) - 1 ≤ s * Real.exp s * (1 / v ^ 2) := by
  have hv2 : 0 < v ^ 2 := by positivity
  have h1 : (1 / v ^ 2) ≤ 1 := by rw [div_le_one hv2]; nlinarith
  have h2 : 0 ≤ s / v ^ 2 := by positivity
  refine ⟨by linarith [Real.one_le_exp h2], ?_⟩
  have h3 := Real.add_one_le_exp (-(s / v ^ 2))
  have h4 : Real.exp (s / v ^ 2) * Real.exp (-(s / v ^ 2)) = 1 := by rw [← Real.exp_add]; simp
  have h5 : Real.exp (s / v ^ 2) ≤ Real.exp s := Real.exp_le_exp.2 (by
    rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hs h1)
  have h6 : Real.exp (s / v ^ 2) - 1 ≤ Real.exp (s / v ^ 2) * (s / v ^ 2) := by
    nlinarith [Real.exp_pos (s / v ^ 2)]
  calc _ ≤ Real.exp (s / v ^ 2) * (s / v ^ 2) := h6
    _ ≤ Real.exp s * (s / v ^ 2) := by gcongr
    _ = _ := by ring

lemma intble_of_inv_sq {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : 1 ≤ c) (C : ℝ)
    (h : ∀ v, 1 < v → |f v| ≤ C * (1 / v ^ 2)) : IntegrableOn f (Ioi c) := by
  refine Integrable.mono' ((intble_inv_sq (one_pos.trans_le hc)).const_mul C)
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact h v (hc.trans_lt hv)

lemma intble_B {c : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) :
    IntegrableOn (fun v : ℝ => Real.exp (s / v ^ 2) - 1) (Ioi c) :=
  intble_of_inv_sq (by fun_prop) hc (s * Real.exp s) fun v hv => by
    rw [abs_of_nonneg (B_ptw hv hs).1]; exact (B_ptw hv hs).2

@[simp] lemma B_zero : B 0 = 0 := by simp [B]

lemma B_nonneg (hs : 0 ≤ s) : 0 ≤ B s :=
  setIntegral_nonneg measurableSet_Ioi fun _ hv => (B_ptw hv hs).1

/-- The part of `B` beyond `c`. -/
lemma B_tail {c : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) :
    0 ≤ ∫ v in Ioi c, (Real.exp (s / v ^ 2) - 1) ∧
    ∫ v in Ioi c, (Real.exp (s / v ^ 2) - 1) ≤ s * Real.exp s * (1 / c) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun v hv => (B_ptw (hc.trans_lt hv) hs).1, ?_⟩
  rw [← int_inv_sq (one_pos.trans_le hc), ← integral_const_mul]
  exact setIntegral_mono_on (intble_B hc hs) ((intble_inv_sq (one_pos.trans_le hc)).const_mul _)
    measurableSet_Ioi fun v hv => (B_ptw (hc.trans_lt hv) hs).2

lemma B_le (hs : 0 ≤ s) : B s ≤ s * Real.exp s := by
  have := (B_tail le_rfl hs).2
  rwa [div_one, mul_one] at this

lemma B_sub_ge (hs : 0 ≤ s) (h : s ≤ s') : s' - s ≤ B s' - B s := by
  rw [B, B, ← integral_sub (intble_B le_rfl (hs.trans h)) (intble_B le_rfl hs)]
  have : s' - s = ∫ v in Ioi (1 : ℝ), (s' - s) * (1 / v ^ 2) := by
    rw [integral_const_mul, int_inv_sq one_pos]; simp
  rw [this]
  refine setIntegral_mono_on ((intble_inv_sq one_pos).const_mul _)
    ((intble_B le_rfl (hs.trans h)).sub (intble_B le_rfl hs)) measurableSet_Ioi fun v hv => ?_
  have e1 : Real.exp (s' / v ^ 2) = Real.exp (s / v ^ 2) * Real.exp ((s' - s) * (1 / v ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 := Real.add_one_le_exp ((s' - s) * (1 / v ^ 2))
  have e3 : 1 ≤ Real.exp (s / v ^ 2) := Real.one_le_exp (by positivity)
  have e4 : 0 ≤ (s' - s) * (1 / v ^ 2) := mul_nonneg (by linarith) (by positivity)
  rw [e1]; nlinarith

lemma B_sub_le (hs : 0 ≤ s) (h : s ≤ s') : B s' - B s ≤ (s' - s) * Real.exp s' := by
  rw [B, B, ← integral_sub (intble_B le_rfl (hs.trans h)) (intble_B le_rfl hs)]
  have : (s' - s) * Real.exp s' = ∫ v in Ioi (1 : ℝ), ((s' - s) * Real.exp s') * (1 / v ^ 2) := by
    rw [integral_const_mul, int_inv_sq one_pos]; simp
  rw [this]
  refine setIntegral_mono_on ((intble_B le_rfl (hs.trans h)).sub (intble_B le_rfl hs))
    ((intble_inv_sq one_pos).const_mul _) measurableSet_Ioi fun v hv => ?_
  have hv' : 1 < v := hv
  have h1 : (1 / v ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have e1 : Real.exp (s / v ^ 2) = Real.exp (s' / v ^ 2) * Real.exp (-((s' - s) * (1 / v ^ 2))) := by
    rw [← Real.exp_add]; ring_nf
  have e2 := Real.add_one_le_exp (-((s' - s) * (1 / v ^ 2)))
  have e3 : Real.exp (s' / v ^ 2) ≤ Real.exp s' := Real.exp_le_exp.2 (by
    rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right (hs.trans h) h1)
  have e4 : 0 ≤ (s' - s) * (1 / v ^ 2) := mul_nonneg (by linarith) (by positivity)
  calc _ = Real.exp (s' / v ^ 2) * (1 - Real.exp (-((s' - s) * (1 / v ^ 2)))) := by rw [e1]; ring
    _ ≤ Real.exp (s' / v ^ 2) * ((s' - s) * (1 / v ^ 2)) := by gcongr; linarith
    _ ≤ Real.exp s' * ((s' - s) * (1 / v ^ 2)) := by gcongr
    _ = _ := by ring

/-- `B'(s)`. -/
noncomputable def B1 (s : ℝ) : ℝ := ∫ v in Ioi (1 : ℝ), 1 / v ^ 2 * Real.exp (s / v ^ 2)

lemma B1_ptw {v : ℝ} (hv : 1 < v) (hs : 0 ≤ s) :
    |1 / v ^ 2 * Real.exp (s / v ^ 2)| ≤ Real.exp s * (1 / v ^ 2) := by
  have h1 : (1 / v ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  rw [abs_of_nonneg (by positivity), mul_comm]
  gcongr
  rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hs h1

lemma intble_B1 (hs : 0 ≤ s) :
    IntegrableOn (fun v : ℝ => 1 / v ^ 2 * Real.exp (s / v ^ 2)) (Ioi 1) :=
  intble_of_inv_sq (by fun_prop) le_rfl (Real.exp s) fun _ hv => B1_ptw hv hs

lemma B_expand {h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ s + h) :
    |B (s + h) - B s - h * B1 s| ≤ Real.exp (s + |h|) * h ^ 2 := by
  have i1 := intble_B (c := 1) le_rfl hh
  have i2 := intble_B (c := 1) le_rfl hs
  have i3 := (intble_B1 hs).const_mul h
  have e : B (s + h) - B s - h * B1 s = ∫ v in Ioi (1 : ℝ),
      ((Real.exp ((s + h) / v ^ 2) - 1) - (Real.exp (s / v ^ 2) - 1) -
        h * (1 / v ^ 2 * Real.exp (s / v ^ 2))) := by
    have e1 := integral_sub (i1.sub i2) i3
    simp only [Pi.sub_apply] at e1
    rw [e1, integral_sub i1 i2, integral_const_mul]; rfl
  have e' : Real.exp (s + |h|) * h ^ 2 =
      ∫ v in Ioi (1 : ℝ), Real.exp (s + |h|) * h ^ 2 * (1 / v ^ 2) := by
    rw [integral_const_mul, int_inv_sq one_pos]; simp
  rw [e, e', ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((intble_inv_sq one_pos).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 1 < v := hv
  have h1 : (1 / v ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h0 : 0 ≤ 1 / v ^ 2 := by positivity
  rw [Real.norm_eq_abs, div_eq_mul_one_div (s + h), div_eq_mul_one_div s]
  set l := 1 / v ^ 2
  have e1 : Real.exp ((s + h) * l) = Real.exp (s * l) * Real.exp (h * l) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((s + h) * l) - 1 - (Real.exp (s * l) - 1) - h * (l * Real.exp (s * l)) =
      Real.exp (s * l) * (Real.exp (h * l) - 1 - h * l) := by rw [e1]; ring
  rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
  have e4 : |h * l| ≤ |h| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right (abs_nonneg h) h1
  calc _ ≤ Real.exp s * ((h * l) ^ 2 * Real.exp |h|) := by
        gcongr
        · exact mul_le_of_le_one_right hs h1
        · exact (exp_expand _).trans (by gcongr)
    _ = Real.exp (s + |h|) * h ^ 2 * (l * l) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (s + |h|) * h ^ 2 * (1 * l) := by gcongr
    _ = _ := by rw [one_mul]

lemma B_mono (hs : 0 ≤ s) (h : s ≤ s') : B s ≤ B s' := by linarith [B_sub_ge hs h]

lemma B_lt (hs : 0 ≤ s) (h : s < s') : B s < B s' := by linarith [B_sub_ge hs h.le]

lemma B_contOn (M : ℝ) : ContinuousOn B (Icc 0 M) := by
  refine LipschitzOnWith.continuousOn (K := (Real.exp M).toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_)
  rw [Real.coe_toNNReal _ (Real.exp_pos M).le]
  have key : ∀ a b : ℝ, a ∈ Icc 0 M → b ∈ Icc 0 M → a ≤ b → dist (B a) (B b) ≤ Real.exp M * dist a b := by
    intro a b ha hb hab
    rw [dist_comm, dist_comm a, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [B_mono ha.1 hab]),
      abs_of_nonneg (by linarith), mul_comm]
    refine (B_sub_le ha.1 hab).trans ?_
    have : 0 ≤ b - a := by linarith
    gcongr; exact hb.2
  rcases le_total a b with h | h
  · exact key a b ha hb h
  · rw [dist_comm, dist_comm a]; exact key b a hb ha h

lemma exists_B_eq {r : ℝ} (hr : 0 ≤ r) : ∃ s, 0 ≤ s ∧ B s = r := by
  have h := intermediate_value_Icc hr (B_contOn r)
  have h1 : r ≤ B r := by have := B_sub_ge le_rfl hr; simpa using this
  rw [B_zero] at h
  obtain ⟨s, hs, hs'⟩ := h ⟨hr, h1⟩
  exact ⟨s, hs.1, hs'⟩

end B

end ExcursionCoverage
