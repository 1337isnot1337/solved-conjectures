import Conjectures.Erdos77RamseyLimit.Statistics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# The area identity

Integrals of functions of `n(x) = ⌈2 ^ x⌉`, the area identity with an error uniform in the upper
endpoint, the series test, and the passage from a subexponential gap to logarithmic density zero.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset MeasureTheory

/-- `n(x) = ⌈2 ^ x⌉`. -/
noncomputable def nx (x : ℝ) : ℕ := ⌈(2 : ℝ) ^ x⌉₊

/-- Truncation of `t` to the interval `[a, b]`. -/
noncomputable def clamp (a b t : ℝ) : ℝ := min b (max a t)

theorem nx_le_iff {x : ℝ} {m : ℕ} (hm : 1 ≤ m) : nx x ≤ m ↔ x ≤ lg m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [nx, Nat.ceil_le]
  constructor
  · intro h; have := lg_mono (by positivity) h; rwa [lg_two_rpow] at this
  · intro h
    calc (2 : ℝ) ^ x ≤ 2 ^ lg m := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      _ = m := two_rpow_lg hm0

theorem one_le_nx (x : ℝ) : 1 ≤ nx x := Nat.one_le_ceil_iff.2 (by positivity)

theorem two_le_nx {x : ℝ} (hx : 1 ≤ x) : 2 ≤ nx x := by
  by_contra h
  have h1 : nx x ≤ 1 := by omega
  rw [nx_le_iff le_rfl] at h1
  simp [lg] at h1; linarith

theorem le_lg_nx (x : ℝ) : x ≤ lg (nx x) := (nx_le_iff (one_le_nx x)).1 le_rfl

theorem nx_mono {x y : ℝ} (h : x ≤ y) : nx x ≤ nx y :=
  (nx_le_iff (one_le_nx y)).2 (h.trans (le_lg_nx y))

theorem lg_nx_le {x : ℝ} (hx : 1 ≤ x) : lg (nx x) ≤ x + 1 := by
  have h1 : (nx x : ℝ) ≤ 2 ^ (x + 1) := by
    have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ x by positivity)
    have h3 : (1 : ℝ) ≤ 2 ^ x := Real.one_le_rpow (by norm_num) (by linarith)
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    unfold nx; linarith
  have := lg_mono (by exact_mod_cast one_le_nx x) h1
  rwa [lg_two_rpow] at this

theorem measurable_nx : Measurable nx :=
  Nat.measurable_ceil.comp (by fun_prop)

theorem int_nx (φ : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => φ (nx x)) volume a b := by
  have hm : Measurable (fun x => φ (nx x)) := (measurable_of_countable φ).comp measurable_nx
  refine (intervalIntegrable_const (c := ∑ n ∈ range (nx (max a b) + 1), |φ n|)).mono_fun'
    hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun x hx => ?_)
  simp only [Real.norm_eq_abs]
  refine single_le_sum (f := fun n => |φ n|) (fun _ _ => abs_nonneg _) ?_
  have : x ≤ max a b := by
    rcases Set.mem_uIoc.1 hx with h | h
    · exact h.2.trans (le_max_right _ _)
    · exact h.2.trans (le_max_left _ _)
  have := nx_mono this
  simp; omega

theorem integral_step (φ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (lg n)..(lg (n + 1 : ℕ)), φ (nx x) = φ (n + 1) * (lg (n + 1 : ℕ) - lg n) := by
  have h : lg n ≤ lg (n + 1 : ℕ) := lg_mono (by exact_mod_cast hn) (by push_cast; linarith)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => φ (n + 1)), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]
  refine .of_forall fun x hx => ?_
  rw [Set.uIoc_of_le h] at hx
  have h1 := (nx_le_iff (by omega)).2 hx.2
  have h2 : ¬ nx x ≤ n := fun hc => absurd ((nx_le_iff hn).1 hc) (not_le.2 hx.1)
  rw [show nx x = n + 1 by omega]

theorem integral_sum (φ : ℕ → ℝ) {N M : ℕ} (hN : 1 ≤ N) (hM : N ≤ M) :
    ∫ x in (lg N)..(lg M), φ (nx x) = ∑ n ∈ Ioc N M, φ n * (lg n - lg (n - 1 : ℕ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp),
      ← intervalIntegral.integral_add_adjacent_intervals (int_nx φ _ (lg M)) (int_nx φ _ _), ih,
      integral_step φ (by omega), add_comm]
    simp

theorem step_length {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ≤ lg n - lg (n - 1 : ℕ) ∧ lg n - lg (n - 1 : ℕ) ≤ 3 / n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [Nat.add_sub_cancel, ← lg_div (by positivity) (by positivity)]
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) / m := by rw [one_le_div (by positivity)]; push_cast; linarith
  have h2 := log_le_lg h1
  have h3 := lg_le_log h1
  have h4 := Real.log_le_sub_one_of_pos (show 0 < ((m + 1 : ℕ) : ℝ) / m by positivity)
  have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < ((m + 1 : ℕ) : ℝ) / m by positivity)
  constructor
  · refine le_trans (le_of_eq ?_) (h5.trans h2)
    push_cast; field_simp; ring
  · refine h3.trans ?_
    have h6 : ((m + 1 : ℕ) : ℝ) / m - 1 ≤ 2 / (m + 1 : ℕ) := by
      have : ((m + 1 : ℕ) : ℝ) / m - 1 = 1 / m := by push_cast; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    have h7 : (3 : ℝ) / (m + 1 : ℕ) = 3 / 2 * (2 / (m + 1 : ℕ)) := by ring
    rw [h7]; gcongr; linarith

/-! ### The truncated series -/

theorem hasSum_tail {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ => if m ≤ k then 1 / ((k : ℝ) * (k + 1)) else 0) (1 / m) := by
  have h0 : ∀ k : ℕ, (0 : ℝ) ≤ if m ≤ k then 1 / ((k : ℝ) * (k + 1)) else 0 := fun k => by
    split_ifs <;> positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  have h1 : ∀ j, ∑ k ∈ range (m + j), (if m ≤ k then 1 / ((k : ℝ) * (k + 1)) else 0)
      = 1 / m - 1 / (m + j : ℕ) := by
    intro j
    induction j with
    | zero => simp only [add_zero, sub_self]
              exact sum_eq_zero fun k hk => ite_eq_right (by simp at hk; omega)
    | succ j ih =>
      rw [← add_assoc, sum_range_succ, ih, ite_eq_left (by omega)]
      have : (0 : ℝ) < (m + j : ℕ) := by exact_mod_cast (by omega : 0 < m + j)
      push_cast at this ⊢; field_simp; ring
  rw [← tendsto_add_atTop_iff_nat m]
  have h2 : Tendsto (fun j : ℕ => (1 : ℝ) / m - 1 / (m + j : ℕ)) atTop (𝓝 (1 / m - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have := (tendsto_add_atTop_iff_nat m).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact this.congr fun j => by rw [add_comm]
  rw [sub_zero] at h2
  exact h2.congr fun j => by rw [← h1, add_comm]

theorem summable_coef : Summable (fun k : ℕ => 1 / ((k : ℝ) * (k + 1))) := by
  refine (hasSum_tail le_rfl).summable.congr fun k => ?_
  split_ifs with h
  · rfl
  · rw [show k = 0 by omega]; simp

theorem tsum_coef : ∑' k : ℕ, 1 / ((k : ℝ) * (k + 1)) = 1 := by
  have := (hasSum_tail le_rfl).tsum_eq
  rw [Nat.cast_one, div_one] at this
  refine Eq.trans (tsum_congr fun k => ?_) this
  split_ifs with h
  · rfl
  · rw [show k = 0 by omega]; simp

theorem clamp_mono (a b : ℝ) {s t : ℝ} (h : s ≤ t) : clamp a b s ≤ clamp a b t := by
  unfold clamp; gcongr

theorem clamp_ge {a b : ℝ} (hab : a ≤ b) (t : ℝ) : a ≤ clamp a b t := le_min hab (le_max_left _ _)
theorem clamp_le (a b t : ℝ) : clamp a b t ≤ b := min_le_left _ _

theorem clamp_sub_le (a b : ℝ) {s t : ℝ} (h : s ≤ t) : clamp a b t - clamp a b s ≤ t - s := by
  unfold clamp
  rcases le_total a t with h1 | h1 <;> rcases le_total a s with h2 | h2 <;>
  simp only [max_eq_left, max_eq_right, h1, h2] <;>
  rcases min_cases b t with h3 | h3 <;> rcases min_cases b s with h4 | h4 <;>
  rcases min_cases b a with h5 | h5 <;> linarith

theorem integral_indicator {a b : ℝ} (hab : a ≤ b) (t c : ℝ) :
    ∫ x in Set.Ioc a b, (if x ≤ t then c else 0) = (clamp a b t - a) * c := by
  have h1 : (fun x => if x ≤ t then c else 0) = (Set.Iic t).indicator (fun _ => c) := by
    ext x; simp [Set.indicator_apply]
  rw [h1, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  congr 1
  have h2 : Set.Ioc a b ∩ Set.Iic t = Set.Ioc a (min b t) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]; tauto
  rw [h2, Real.volume_real_Ioc]
  unfold clamp
  rcases le_total a t with h | h
  · rw [max_eq_right h, max_eq_left (by rw [sub_nonneg]; exact le_min hab h)]
  · rw [max_eq_left h, min_eq_right hab, sub_self, min_eq_right (h.trans hab), max_eq_right (by linarith)]

theorem clamp_term {a b : ℝ} (hab : a ≤ b) (t : ℝ) (k : ℕ) :
    0 ≤ (clamp a b t - a) * (1 / ((k : ℝ) * (k + 1))) ∧
    (clamp a b t - a) * (1 / ((k : ℝ) * (k + 1))) ≤ (b - a) * (1 / ((k : ℝ) * (k + 1))) := by
  have h1 := clamp_ge hab t
  have h2 := clamp_le a b t
  constructor
  · exact mul_nonneg (by linarith) (by positivity)
  · gcongr

namespace Row

variable (X : Row)

theorem hasSum_ceil {a b : ℝ} (hab : a ≤ b) :
    HasSum (fun k : ℕ => (clamp a b (lg (X.T k)) - a) * (1 / ((k : ℝ) * (k + 1))))
      (∫ x in a..b, 1 / (⌈X.H (nx x)⌉₊ : ℝ)) := by
  rw [intervalIntegral.integral_of_le hab]
  have h1 : ∀ x, 1 / (⌈X.H (nx x)⌉₊ : ℝ)
      = ∑' k : ℕ, if x ≤ lg (X.T k) then 1 / ((k : ℝ) * (k + 1)) else 0 := by
    intro x
    rw [← (hasSum_tail (X.ceil_pos (one_le_nx x))).tsum_eq]
    refine tsum_congr fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h2 : ⌈X.H (nx x)⌉₊ ≤ k ↔ x ≤ lg (X.T k) := by
        rw [Nat.ceil_le, X.thr (one_le_nx x) hk, nx_le_iff (X.T_pos hk)]
      simp only [h2]
  simp_rw [h1]
  have hi : ∀ k : ℕ, Integrable (fun x => if x ≤ lg (X.T k) then 1 / ((k : ℝ) * (k + 1)) else 0)
      (volume.restrict (Set.Ioc a b)) := fun k => by
    refine (integrable_const (1 / ((k : ℝ) * (k + 1)))).mono'
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      (.of_forall fun x => ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  have hn : ∀ k : ℕ, ∫ x in Set.Ioc a b, ‖(if x ≤ lg (X.T k) then 1 / ((k : ℝ) * (k + 1)) else 0 : ℝ)‖
      = (clamp a b (lg (X.T k)) - a) * (1 / ((k : ℝ) * (k + 1))) := fun k => by
    rw [← integral_indicator hab]
    congr 1; ext x
    exact Real.norm_of_nonneg (by split_ifs <;> positivity)
  have h3 := hasSum_integral_of_summable_integral_norm hi (by
    simp_rw [hn]
    exact Summable.of_nonneg_of_le (fun k => (clamp_term hab _ k).1)
      (fun k => (clamp_term hab _ k).2) (summable_coef.mul_left _))
  simpa only [integral_indicator hab] using h3

theorem rt_v_le_one {n : ℕ} (hn : 1 ≤ n) : X.rt (X.v n) ≤ 1 := by
  have h : X.v n ≤ 1 := by
    have h1 := X.v_mul hn
    have h2 : ∑ j ∈ Icc 1 n, X.u j ≤ ∑ j ∈ Icc 1 n, (1 : ℝ) :=
      sum_le_sum fun j hj => X.u_le_one (mem_Icc.1 hj).1
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h2
    have : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  exact Real.rpow_le_one (X.v_nonneg n) h (by positivity)

/-- Replacing the normalized cover by the reciprocal of the rounded obstruction costs `O(1 / a)`
in integral, uniformly in the upper endpoint. -/
theorem integral_error {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (∫ x in a..b, (X.rt (X.F (nx x) / nx x) - 1 / (⌈X.H (nx x)⌉₊ : ℝ))) ∧
    (∫ x in a..b, (X.rt (X.F (nx x) / nx x) - 1 / (⌈X.H (nx x)⌉₊ : ℝ))) ≤ 400 / a := by
  have hsplit : ∀ x, X.rt (X.F (nx x) / nx x) - 1 / (⌈X.H (nx x)⌉₊ : ℝ)
      = (X.rt (X.F (nx x) / nx x) - (X.H (nx x))⁻¹)
        + ((X.H (nx x))⁻¹ - 1 / (⌈X.H (nx x)⌉₊ : ℝ)) := fun x => by ring
  have h1 : ∀ x, 0 ≤ X.rt (X.F (nx x) / nx x) - (X.H (nx x))⁻¹ := fun x =>
    X.rt_diff_nonneg (one_le_nx x)
  have h2 : ∀ x, 0 ≤ (X.H (nx x))⁻¹ - 1 / (⌈X.H (nx x)⌉₊ : ℝ) := fun x => by
    rw [one_div, sub_nonneg]
    exact inv_anti₀ (X.H_pos (one_le_nx x)) (Nat.le_ceil _)
  have i1 := int_nx (fun n => X.rt (X.F n / n) - (X.H n)⁻¹) a b
  have i2 := int_nx (fun n => (X.H n)⁻¹ - 1 / (⌈X.H n⌉₊ : ℝ)) a b
  constructor
  · exact intervalIntegral.integral_nonneg hab fun x _ => by rw [hsplit]; exact add_nonneg (h1 x) (h2 x)
  have b2 : (∫ x in a..b, ((X.H (nx x))⁻¹ - 1 / (⌈X.H (nx x)⌉₊ : ℝ))) ≤ 36 / a := by
    have hz : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
    have e : ∫ x in a..b, 36 * x ^ (-2 : ℤ) = 36 * (a⁻¹ - b⁻¹) := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (.inr ⟨by norm_num, hz⟩)]
      norm_num [zpow_neg]; ring
    have hi : IntervalIntegrable (fun x : ℝ => 36 * x ^ (-2 : ℤ)) volume a b :=
      (intervalIntegral.intervalIntegrable_zpow (.inr hz)).const_mul _
    have h3 := intervalIntegral.integral_mono_on hab i2 hi fun x hx => by
      have hx1 : 1 ≤ x := ha.trans hx.1
      have hp := X.H_pos (one_le_nx x)
      have h4 := Nat.ceil_lt_add_one hp.le
      have h5 := X.lg_le_H (one_le_nx x)
      have h6 := le_lg_nx x
      have hc : X.H (nx x) ≤ ⌈X.H (nx x)⌉₊ := Nat.le_ceil _
      have hc0 : (0 : ℝ) < ⌈X.H (nx x)⌉₊ := hp.trans_le hc
      calc (X.H (nx x))⁻¹ - 1 / (⌈X.H (nx x)⌉₊ : ℝ)
          = (⌈X.H (nx x)⌉₊ - X.H (nx x)) / (X.H (nx x) * ⌈X.H (nx x)⌉₊) := by field_simp
        _ ≤ 1 / (X.H (nx x) * X.H (nx x)) := by gcongr; linarith
        _ ≤ 1 / (x / 6 * (x / 6)) := by gcongr <;> linarith
        _ = 36 * x ^ (-2 : ℤ) := by rw [zpow_neg]; field_simp; norm_num
    rw [e] at h3
    have : 0 ≤ b⁻¹ := by have : 0 < b := by linarith
                         positivity
    have h7 : 36 / a = 36 * a⁻¹ := by ring
    linarith
  have b1 : (∫ x in a..b, (X.rt (X.F (nx x) / nx x) - (X.H (nx x))⁻¹)) ≤ 324 / a := by
    obtain ⟨N, hN⟩ : ∃ N, nx a = N + 1 := ⟨nx a - 1, by have := one_le_nx a; omega⟩
    have hN1 : 1 ≤ N := by have := two_le_nx ha; omega
    have hNa : lg N ≤ a := by
      by_contra hc
      have := (nx_le_iff hN1).2 (not_le.1 hc).le
      omega
    have hbM := le_lg_nx b
    have hNM : N ≤ nx b := by have := nx_mono hab; omega
    have hle : (∫ x in a..b, (X.rt (X.F (nx x) / nx x) - (X.H (nx x))⁻¹))
        ≤ ∫ x in (lg N)..(lg (nx b)), (X.rt (X.F (nx x) / nx x) - (X.H (nx x))⁻¹) :=
      intervalIntegral.integral_mono_interval hNa hab hbM (.of_forall fun x => h1 x)
        (int_nx (fun n => X.rt (X.F n / n) - (X.H n)⁻¹) _ _)
    have hs := integral_sum (fun n => X.rt (X.F n / n) - (X.H n)⁻¹) hN1 hNM
    have h3 : ∑ n ∈ Ioc N (nx b), (X.rt (X.F n / n) - (X.H n)⁻¹) * (lg n - lg (n - 1 : ℕ))
        ≤ 9 * X.rt (X.v N) := by
      calc _ ≤ ∑ n ∈ Ioc N (nx b), 3 * ((X.rt (X.F n / n) - (X.H n)⁻¹) / n) := by
            refine sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := by simp at hn; omega
            have := X.rt_diff_nonneg (n := n) (by omega)
            calc _ ≤ (X.rt (X.F n / n) - (X.H n)⁻¹) * (3 / n) := by gcongr; exact (step_length hn2).2
              _ = _ := by ring
        _ ≤ 3 * (3 * X.rt (X.v N)) := by rw [← mul_sum]; gcongr; exact X.tail_finite hN1 hNM
        _ = _ := by ring
    refine hle.trans (hs.le.trans (h3.trans ?_))
    rcases le_or_gt a 2 with h4 | h4
    · have := X.rt_v_le_one hN1
      rw [le_div_iff₀ (by linarith)]
      have h0 := X.rt_nonneg (X.v_nonneg N)
      nlinarith
    · have h5 : a - 1 ≤ lg N := by
        have h6 := le_lg_nx a
        rw [hN] at h6
        have h7 : lg (N + 1 : ℕ) ≤ 1 + lg N := by
          rw [← lg_two, ← lg_mul (by norm_num) (by exact_mod_cast hN1)]
          refine lg_mono (by positivity) ?_
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          push_cast; linarith
        linarith
      have hN2 : 2 ≤ N := by
        by_contra hc
        rw [show N = 1 by omega] at h5; simp [lg] at h5; linarith
      have h6 := X.rt_v_le hN2
      have h7 : 18 / lg N ≤ 36 / a := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc 9 * X.rt (X.v N) ≤ 9 * (36 / a) := by gcongr; exact h6.trans h7
        _ = _ := by ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add i1 i2]
  have : (400 : ℝ) / a = 324 / a + 36 / a + 40 / a := by ring
  have h0 : 0 ≤ 40 / a := by positivity
  linarith

end Row

/-- The terms of the area series. -/
noncomputable def areaTerm (a b : ℝ) (k : ℕ) : ℝ :=
  (clamp a b (lg (q k)) - clamp a b (lg (r k))) / ((k : ℝ) * (k + 1))

theorem areaTerm_nonneg (a b : ℝ) (k : ℕ) : 0 ≤ areaTerm a b k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [areaTerm]
  · exact div_nonneg (sub_nonneg.2 (clamp_mono a b (lg_r_le_lg_q hk))) (by positivity)

theorem areaTerm_le (a b : ℝ) (k : ℕ) :
    areaTerm a b k ≤ (lg (q k) - lg (r k)) / ((k : ℝ) * (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [areaTerm]
  · exact div_le_div_of_nonneg_right (clamp_sub_le a b (lg_r_le_lg_q hk)) (by positivity)

/-- **The area identity.**  For `1 ≤ a < b` the integral of the normalized gap between the two
covering statistics is, up to an error `C / a` with `C` independent of `a` and `b`, the series of
the gaps between the two truncated thresholds.  The second part is the signed version.  The term
`k = 0` of the series is zero by the convention for division by zero. -/
theorem area_identity : ∃ C : ℝ, ∀ a b : ℝ, 1 ≤ a → a < b →
    Summable (areaTerm a b) ∧
    |(∫ x in a..b, |B (nx x) - A (nx x)| / lg (nx x)) - ∑' k, areaTerm a b k| ≤ C / a ∧
    |(∫ x in a..b, (B (nx x) - A (nx x)) / lg (nx x)) - ∑' k, areaTerm a b k| ≤ C / a := by
  refine ⟨800, fun a b ha hab => ?_⟩
  have sA := rowA.hasSum_ceil hab.le
  have sB := rowB.hasSum_ceil hab.le
  have iA := int_nx (fun n => 1 / (⌈rowA.H n⌉₊ : ℝ)) a b
  have iB := int_nx (fun n => 1 / (⌈rowB.H n⌉₊ : ℝ)) a b
  have s : HasSum (areaTerm a b)
      (∫ x in a..b, (1 / (⌈rowB.H (nx x)⌉₊ : ℝ) - 1 / (⌈rowA.H (nx x)⌉₊ : ℝ))) := by
    rw [intervalIntegral.integral_sub iB iA]
    convert sB.sub sA using 1
    ext k; simp only [areaTerm, rowA, rowB]; ring
  have eA := rowA.integral_error ha hab.le
  have eB := rowB.integral_error ha hab.le
  have jA := int_nx (fun n => rowA.rt (rowA.F n / n) - 1 / (⌈rowA.H n⌉₊ : ℝ)) a b
  have jB := int_nx (fun n => rowB.rt (rowB.F n / n) - 1 / (⌈rowB.H n⌉₊ : ℝ)) a b
  have hD : ∀ x ∈ Set.Icc a b, (B (nx x) - A (nx x)) / lg (nx x)
      = rowB.rt (rowB.F (nx x) / nx x) - rowA.rt (rowA.F (nx x) / nx x) := by
    intro x hx
    have : 0 < lg (nx x) := by linarith [le_lg_nx x, hx.1]
    rw [← rowA_D, ← rowB_D, Row.D, Row.D]; field_simp
  have hdom : ∀ x, 0 ≤ 1 / (⌈rowB.H (nx x)⌉₊ : ℝ) - 1 / (⌈rowA.H (nx x)⌉₊ : ℝ) := by
    intro x
    have h1 : rowB.H (nx x) ≤ rowA.H (nx x) := by
      have e : rowA.H (nx x) = h (nx x) := rfl
      rw [e]
      refine (Real.sqrt_le_left (Nat.cast_nonneg _)).2 ?_
      obtain ⟨G, hG⟩ := exists_h (nx x)
      have h2 := p_le G
      rw [Fintype.card_fin] at h2
      have h3 : G.indepNum * G.cliqueNum ≤ h (nx x) ^ 2 := by
        rw [sq, ← hG]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      exact_mod_cast h2.trans h3
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by exact_mod_cast rowB.ceil_pos (one_le_nx x))
      (by exact_mod_cast Nat.ceil_mono h1)
  have k1 := int_nx (fun n => |B n - A n| / lg n) a b
  have k2 := int_nx (fun n => (B n - A n) / lg n) a b
  have k3 := int_nx (fun n => 1 / (⌈rowB.H n⌉₊ : ℝ) - 1 / (⌈rowA.H n⌉₊ : ℝ)) a b
  have bound : ∀ g : ℕ → ℝ, (∀ x ∈ Set.Icc a b,
      |g (nx x) - (1 / (⌈rowB.H (nx x)⌉₊ : ℝ) - 1 / (⌈rowA.H (nx x)⌉₊ : ℝ))|
        ≤ (rowA.rt (rowA.F (nx x) / nx x) - 1 / (⌈rowA.H (nx x)⌉₊ : ℝ))
          + (rowB.rt (rowB.F (nx x) / nx x) - 1 / (⌈rowB.H (nx x)⌉₊ : ℝ))) →
      |(∫ x in a..b, g (nx x)) - ∑' k, areaTerm a b k| ≤ 800 / a := by
    intro g hg
    rw [s.tsum_eq, ← intervalIntegral.integral_sub (int_nx g a b) k3]
    refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
    refine (intervalIntegral.integral_mono_on hab.le ((int_nx g a b).sub k3).abs (jA.add jB) hg).trans ?_
    rw [intervalIntegral.integral_add jA jB]
    have : (800 : ℝ) / a = 400 / a + 400 / a := by ring
    linarith [eA.2, eB.2]
  have pos : ∀ (X : Row) x, 0 ≤ X.rt (X.F (nx x) / nx x) - 1 / (⌈X.H (nx x)⌉₊ : ℝ) := by
    intro X x
    have h1 := X.rt_diff_nonneg (one_le_nx x)
    have h2 : 1 / (⌈X.H (nx x)⌉₊ : ℝ) ≤ (X.H (nx x))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (X.H_pos (one_le_nx x)) (Nat.le_ceil _)
    linarith
  have signed : ∀ x ∈ Set.Icc a b,
      |(B (nx x) - A (nx x)) / lg (nx x)
        - (1 / (⌈rowB.H (nx x)⌉₊ : ℝ) - 1 / (⌈rowA.H (nx x)⌉₊ : ℝ))|
        ≤ (rowA.rt (rowA.F (nx x) / nx x) - 1 / (⌈rowA.H (nx x)⌉₊ : ℝ))
          + (rowB.rt (rowB.F (nx x) / nx x) - 1 / (⌈rowB.H (nx x)⌉₊ : ℝ)) := by
    intro x hx
    rw [hD x hx, abs_le]
    constructor <;> linarith [pos rowA x, pos rowB x]
  refine ⟨s.summable, bound (fun n => |B n - A n| / lg n) fun x hx => ?_,
    bound (fun n => (B n - A n) / lg n) signed⟩
  have hl : 0 < lg (nx x) := by linarith [le_lg_nx x, hx.1]
  have h1 := signed x hx
  have h2 : |B (nx x) - A (nx x)| / lg (nx x) = |(B (nx x) - A (nx x)) / lg (nx x)| := by
    rw [abs_div, abs_of_pos hl]
  rw [h2]
  nth_rewrite 1 [← abs_of_nonneg (hdom x)]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans h1

end Erdos77RamseyLimit
