module

public import Conjectures.PereiraPloskerTrumping.Laplace
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Integrability of the cumulative sum from integrability of a positive combination -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {J : Type*}

/-- The distribution function of the exponential law. -/
noncomputable def psi (t : ℝ) : ℝ := max (1 - Real.exp (-t)) 0

lemma psi_of_nonneg {t : ℝ} (h : 0 ≤ t) : psi t = 1 - Real.exp (-t) :=
  max_eq_left (by simpa using h)

lemma psi_of_nonpos {t : ℝ} (h : t ≤ 0) : psi t = 0 := max_eq_right (by simpa using h)

lemma continuous_psi : Continuous psi := by unfold psi; fun_prop

lemma psi_mem (t : ℝ) : 0 ≤ psi t ∧ psi t ≤ 1 := hinge_mem _

lemma hh_eq (a lam : J → ℝ) (t : ℝ) : hh a lam t = ∑' j, a j * psi (t - lam j) :=
  tsum_congr fun j => by rw [psi, neg_sub]

lemma summable_psi {a : J → ℝ} (ha : Summable fun j => |a j|) (g : J → ℝ) :
    Summable fun j => a j * psi (g j) :=
  Summable.of_norm_bounded ha fun _ => abs_mul_hinge_le _ _

lemma continuous_hh {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) :
    Continuous (hh a lam) := by
  have e : hh a lam = fun t => ∑' j, a j * psi (t - lam j) := funext (hh_eq a lam)
  rw [e]
  exact continuous_tsum (fun j => continuous_const.mul (continuous_psi.comp (by fun_prop))) ha
    fun _ _ => abs_mul_hinge_le _ _

lemma abs_hh_le {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) (t : ℝ) :
    |hh a lam t| ≤ ∑' j, |a j| := abs_tsum_le ha fun _ => abs_mul_hinge_le _ _

lemma hh_eq_zero {a lam : J → ℝ} (hlam : ∀ j, 0 ≤ lam j) {t : ℝ} (ht : t ≤ 0) :
    hh a lam t = 0 := by
  rw [hh_eq]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  rw [psi_of_nonpos (by linarith [hlam j]), mul_zero]

lemma psi_diff_integrable {v : ℝ} (hv : 0 ≤ v) : Integrable fun t => psi t - psi (t - v) := by
  have h1 : Integrable ((Icc 0 v).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi v).indicator fun t : ℝ => Real.exp v * Real.exp (-t)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_neg_Ioi v).const_mul _)
  refine (h1.add h2).mono' (continuous_psi.sub
    (continuous_psi.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  rcases lt_or_ge t 0 with ht | ht
  · rw [psi_of_nonpos ht.le, psi_of_nonpos (by linarith), sub_zero, abs_zero]
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => by positivity) _)
  · rcases le_or_gt t v with h | h
    · rw [indicator_of_mem (mem_Icc.2 ⟨ht, h⟩), indicator_of_notMem (by simpa using h), add_zero,
        abs_le]
      have := psi_mem t; have := psi_mem (t - v)
      constructor <;> linarith
    · rw [indicator_of_notMem (fun h' => absurd h'.2 (not_le.2 h)), indicator_of_mem (mem_Ioi.2 h),
        zero_add, psi_of_nonneg ht, psi_of_nonneg (by linarith), ← Real.exp_add,
        show -(t - v) = v + -t by ring, abs_le]
      have h3 : Real.exp (-t) ≤ Real.exp (v + -t) := Real.exp_le_exp.2 (by linarith)
      constructor <;> linarith [Real.exp_pos (-t)]

lemma psi_sub_step_integrable : Integrable fun t : ℝ => psi t - if 0 ≤ t then 1 else 0 := by
  have h1 : Integrable ((Ici 0).indicator fun t : ℝ => Real.exp (-t)) :=
    (integrable_indicator_iff measurableSet_Ici).2
      ((integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_neg_Ioi 0))
  refine h1.mono' ((continuous_psi.measurable.sub (Measurable.ite measurableSet_Ici
    measurable_const measurable_const)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  rcases lt_or_ge t 0 with ht | ht
  · rw [psi_of_nonpos ht.le, ite_eq_right (not_le.2 ht), sub_zero, abs_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  · rw [psi_of_nonneg ht, ite_eq_left ht, indicator_of_mem (mem_Ici.2 ht), abs_le]
    constructor <;> linarith [Real.exp_pos (-t)]

lemma translates_integrable [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|)
    {g S : ℝ → ℝ} (hg : Integrable g) (hS : Measurable S)
    (h : ∀ t, S t = ∑' j, a j * g (t - lam j)) : Integrable S := by
  refine integrable_tsum_of (F := fun j t => a j * g (t - lam j))
    (fun j => (hg.comp_sub_right (lam j)).const_mul _) ?_ hS.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [h]; exact enorm_tsum_le_tsum_enorm)
  have e : ∀ j, ∫ t, ‖a j * g (t - lam j)‖ = |a j| * ∫ t, ‖g t‖ := fun j => by
    simp only [norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => |g t|)]
  simp only [e]
  exact ha.mul_right _

lemma hh_diff_integrable [Countable J] {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ)
    {v : ℝ} (hv : 0 ≤ v) : Integrable fun t => hh a lam t - hh a lam (t - v) := by
  have hc := continuous_hh ha lam
  refine translates_integrable (lam := lam) ha (psi_diff_integrable hv)
    (hc.sub (hc.comp (by fun_prop))).measurable fun t => ?_
  rw [hh_eq, hh_eq, ← (summable_psi ha _).tsum_sub (summable_psi ha _)]
  refine tsum_congr fun j => ?_
  rw [show t - v - lam j = t - lam j - v by ring]; ring

lemma hh_sub_cum_integrable [Countable J] {a : J → ℝ} (ha : Summable fun j => |a j|) (lam : J → ℝ) :
    Integrable fun t => hh a lam t - cum a lam t := by
  refine translates_integrable (lam := lam) ha psi_sub_step_integrable
    ((continuous_hh ha lam).measurable.sub (measurable_cum ha lam)) fun t => ?_
  rw [hh_eq, cum, ← (summable_psi ha _).tsum_sub (summable_ite ha _)]
  refine tsum_congr fun j => ?_
  simp only [sub_nonneg]
  split_ifs <;> ring

lemma shift_integral_le {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t)
    (hneg : ∀ t ≤ 0, f t = 0) {v T : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, f (t - v) ≤ ∫ t in Ioc 0 T, f t := by
  rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right f v]
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (0 - v) (T - v)) (hi (T - v) T)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (0 - v) 0) (hi 0 T)
  have h3 : ∫ t in (0 - v)..0, f t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le (by linarith)] at ht; exact hneg t ht.2
  have h4 : 0 ≤ ∫ t in (T - v)..T, f t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
  linarith

/-- The majority argument: a positive combination of right translates which is integrable
forces integrability. -/
theorem integrable_hh_of_combo [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|)
    (hlam : ∀ j, 0 ≤ lam j) {β κ : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k) (hβs : Summable β)
    (hκ : ∀ k, 0 ≤ κ k) (hβ0 : 0 < ∑' k, β k)
    (hF : IntegrableOn (fun t => ∑' k, β k * hh a lam (t - κ k)) (Ioi 0)) :
    IntegrableOn (hh a lam) (Ioi 0) := by
  set h := hh a lam with hh'
  set F := fun t => ∑' k, β k * h (t - κ k) with hFdef
  set V := ∑' j, |a j| with hV
  have hc : Continuous h := continuous_hh ha lam
  have hb : ∀ t, |h t| ≤ V := abs_hh_le ha lam
  have hz : ∀ t ≤ 0, h t = 0 := fun t ht => hh_eq_zero hlam ht
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hb 0)
  obtain ⟨N, hN⟩ := ((hβs.hasSum.tendsto_sum_nat).eventually
    (lt_mem_nhds (half_lt_self hβ0))).exists
  set p := ∑ k ∈ Finset.range N, β k with hp
  set q := ∑' k, β (k + N) with hq
  have hpq : p + q = ∑' k, β k := hβs.sum_add_tsum_nat_add N
  have hpq' : 0 < p - q := by linarith
  have hβs' : Summable fun k => β (k + N) := (summable_nat_add_iff N).2 hβs
  set D := fun t => ∑ k ∈ Finset.range N, β k * (h t - h (t - κ k)) with hD
  have hDi : Integrable D := integrable_finsetSum _ fun k _ =>
    (hh_diff_integrable ha lam (hκ k)).const_mul _
  set E := fun t => ∑' k, β (k + N) * |h (t - κ (k + N))| with hE
  have hEb : ∀ k t, ‖β (k + N) * |h (t - κ (k + N))|‖ ≤ β (k + N) * V := fun k t => by
    rw [Real.norm_of_nonneg (mul_nonneg (hβ _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb _) (hβ _)
  have hEc : Continuous E := continuous_tsum
    (fun k => continuous_const.mul ((hc.comp (by fun_prop)).abs)) (hβs'.mul_right V) hEb
  have hpt : ∀ t, p * |h t| ≤ |F t| + |D t| + E t := by
    intro t
    have hs : Summable fun k => β k * h (t - κ k) := by
      refine Summable.of_norm_bounded (hβs.mul_right V) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ _)]
      exact mul_le_mul_of_nonneg_left (hb _) (hβ _)
    have e1 : p * h t = F t + D t - ∑' k, β (k + N) * h (t - κ (k + N)) := by
      have := hs.sum_add_tsum_nat_add N
      simp only [hFdef, hD, hp]
      rw [← this, Finset.sum_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have e2 : |∑' k, β (k + N) * h (t - κ (k + N))| ≤ E t := by
      refine abs_tsum_le (Summable.of_norm_bounded (hβs'.mul_right V) fun k => hEb k t) fun k => ?_
      rw [abs_mul, abs_of_nonneg (hβ _)]
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun k _ => hβ k
    calc p * |h t| = |p * h t| := by rw [abs_mul, abs_of_nonneg hp0]
      _ ≤ |F t| + |D t| + |∑' k, β (k + N) * h (t - κ (k + N))| := by
          rw [e1]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  set A := (∫ t in Ioi (0 : ℝ), |F t|) + ∫ t, |D t| with hA
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := fun T : ℝ => T)
    (A / (p - q)) 0 (fun T => (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_of_le hT, le_div_iff₀ hpq']
  simp only [Real.norm_eq_abs]
  set M := ∫ t in Ioc 0 T, |h t| with hM
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn g (Ioc 0 T) := fun hg =>
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hEi : ∫ t in Ioc 0 T, E t ≤ q * M := by
    have hle : ∀ k, ∫ t in Ioc 0 T, ‖β (k + N) * |h (t - κ (k + N))|‖ ≤ β (k + N) * M := by
      intro k
      have : ∀ t, ‖β (k + N) * |h (t - κ (k + N))|‖ = β (k + N) * |h (t - κ (k + N))| := fun t =>
        Real.norm_of_nonneg (mul_nonneg (hβ _) (abs_nonneg _))
      simp only [this]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (shift_integral_le (f := fun t => |h t|) hc.abs
        (fun _ => abs_nonneg _) (fun t ht => by simp [hz t ht]) (hκ _) hT) (hβ _)
    have hs : Summable fun k => ∫ t in Ioc 0 T, ‖β (k + N) * |h (t - κ (k + N))|‖ :=
      Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hle
        (hβs'.mul_right M)
    have hi : ∀ k, IntegrableOn (fun t => β (k + N) * |h (t - κ (k + N))|) (Ioc 0 T) := fun k =>
      hci (continuous_const.mul ((hc.comp (by fun_prop)).abs))
    change ∫ t in Ioc 0 T, ∑' k, β (k + N) * |h (t - κ (k + N))| ≤ q * M
    rw [← integral_tsum_of_summable_integral_norm hi hs, hq, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ (hβs'.mul_right M)
    · exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hle k))
    · exact Summable.of_norm_bounded hs fun k => norm_integral_le_integral_norm _
  have hFa : IntegrableOn (fun t => |F t|) (Ioi 0) := hF.abs
  have hFi : IntegrableOn (fun t => |F t|) (Ioc 0 T) := hFa.mono_set Ioc_subset_Ioi_self
  have hDi' : IntegrableOn (fun t => |D t|) (Ioc 0 T) := hDi.abs.integrableOn
  have key : p * M ≤ (∫ t in Ioc 0 T, |F t|) + (∫ t in Ioc 0 T, |D t|) + ∫ t in Ioc 0 T, E t := by
    rw [← integral_add hFi hDi', hM, ← integral_const_mul]
    have hFD : IntegrableOn (fun t => |F t| + |D t|) (Ioc 0 T) := hFi.add hDi'
    rw [← integral_add hFD (hci hEc)]
    exact integral_mono ((hci hc.abs).const_mul p) (hFD.add (hci hEc)) hpt
  have h1 : ∫ t in Ioc 0 T, |F t| ≤ ∫ t in Ioi (0 : ℝ), |F t| :=
    setIntegral_mono_set hF.abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ h => h.1)
  have h2 : ∫ t in Ioc 0 T, |D t| ≤ ∫ t, |D t| :=
    setIntegral_le_integral hDi.abs (Eventually.of_forall fun _ => abs_nonneg _)
  nlinarith

/-! ### The transform of the smoothed sum -/

lemma lap_psi {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) :
    IntegrableOn (fun t => Real.exp (-(u * t)) * psi (t - c)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * psi (t - c) = Real.exp (-(u * c)) / (u * (1 + u)) := by
  have i1 : IntegrableOn (fun t : ℝ => Real.exp (-u * t)) (Ioi c) :=
    integrableOn_exp_mul_Ioi (by linarith) c
  have i2 : IntegrableOn (fun t : ℝ => Real.exp c * Real.exp (-(1 + u) * t)) (Ioi c) :=
    (integrableOn_exp_mul_Ioi (by linarith) c).const_mul _
  have e : (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-(u * t)) * psi (t - c)) =
      (Ioi c).indicator fun t => Real.exp (-u * t) - Real.exp c * Real.exp (-(1 + u) * t) := by
    funext t
    by_cases h : c < t
    · rw [indicator_of_mem (mem_Ioi.2 (hc.trans_lt h)), indicator_of_mem (mem_Ioi.2 h),
        psi_of_nonneg (by linarith), mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring_nf
    · rw [indicator_of_notMem (s := Ioi c) (by simpa using h)]
      by_cases h' : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h', psi_of_nonpos (by push Not at h; linarith), mul_zero]
      · rw [indicator_of_notMem h']
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, e, integrable_indicator_iff measurableSet_Ioi]
    exact i1.sub i2
  · rw [← integral_indicator measurableSet_Ioi, e, integral_indicator measurableSet_Ioi,
      integral_sub i1 i2, integral_const_mul, integral_exp_mul_Ioi (by linarith),
      integral_exp_mul_Ioi (by linarith)]
    have h1 : Real.exp c * (-Real.exp (-(1 + u) * c) / -(1 + u)) = Real.exp (-u * c) / (1 + u) := by
      rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
    rw [h1, neg_mul]
    field_simp
    ring

lemma lap_hh [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|) (hlam : ∀ j, 0 ≤ lam j)
    {u : ℝ} (hu : 0 < u) :
    lap (hh a lam) 0 u = (∑' j, a j * Real.exp (-(u * lam j))) / (u * (1 + u)) := by
  have hpos : 0 < u * (1 + u) := by positivity
  have hi : ∀ j, IntegrableOn (fun t => a j * (Real.exp (-(u * t)) * psi (t - lam j))) (Ioi 0) :=
    fun j => (lap_psi (hlam j) hu).1.const_mul _
  have hn : ∀ j, ∫ t in Ioi (0 : ℝ), ‖a j * (Real.exp (-(u * t)) * psi (t - lam j))‖ =
      |a j| * (Real.exp (-(u * lam j)) / (u * (1 + u))) := fun j => by
    rw [← (lap_psi (hlam j) hu).2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (psi_mem _).1)]
  have h := hasSum_integral_of_summable_integral_norm hi (by
    simp only [hn]
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (ha.mul_right (1 / (u * (1 + u))))
    have := Real.exp_le_one_iff.2 (show -(u * lam j) ≤ 0 by nlinarith [hlam j])
    gcongr)
  have e1 : ∀ t, ∑' j, a j * (Real.exp (-(u * t)) * psi (t - lam j)) =
      t ^ 0 * Real.exp (-(u * t)) * hh a lam t := fun t => by
    rw [hh_eq, pow_zero, one_mul, ← tsum_mul_left]
    exact tsum_congr fun j => by ring
  simp only [e1] at h
  unfold lap
  rw [← h.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun j => ?_
  rw [integral_const_mul, (lap_psi (hlam j) hu).2, mul_div_assoc]

end PereiraPloskerTrumping
