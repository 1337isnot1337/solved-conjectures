module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# The centering root and scale for the prime-factor heights

`barrierRoot L` is the unique positive `u` with `√L φ(u) / u ^ 2 = 1`, where `φ` is the standard
normal density. The scale is `√L / u` and the center is `L + √L u`.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set
open scoped Topology

/-- The standard normal density `φ(u) = exp (-u ^ 2 / 2) / √(2π)`. -/
noncomputable def phi (u : ℝ) : ℝ := Real.exp (-u ^ 2 / 2) / √(2 * Real.pi)

/-- The left side of the equation which defines the root. -/
noncomputable def rootFun (L u : ℝ) : ℝ := √L * phi u / u ^ 2

theorem phi_pos (u : ℝ) : 0 < phi u := by unfold phi; positivity

theorem continuous_phi : Continuous phi := by unfold phi; fun_prop

theorem rootFun_strictAntiOn {L : ℝ} (hL : 0 < L) : StrictAntiOn (rootFun L) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have h1 : phi y ≤ phi x := by
    unfold phi
    have : -y ^ 2 / 2 ≤ -x ^ 2 / 2 := by nlinarith
    gcongr
  have h2 : x ^ 2 < y ^ 2 := by nlinarith
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hp := phi_pos x
  unfold rootFun
  calc √L * phi y / y ^ 2 ≤ √L * phi x / y ^ 2 := by gcongr
    _ < √L * phi x / x ^ 2 := by gcongr

/-- The defining equation has exactly one positive solution for every `L > 0`. -/
theorem existsUnique_root {L : ℝ} (hL : 0 < L) : ∃! u : ℝ, 0 < u ∧ √L * phi u / u ^ 2 = 1 := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hp1 := phi_pos 1
  -- a small point with value at least one, and a large one with value at most one
  set d : ℝ := min 1 (√L * phi 1) with hd
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdv : 1 ≤ rootFun L d := by
    have h1 : phi 1 ≤ phi d := by
      unfold phi
      have : -(1 : ℝ) ^ 2 / 2 ≤ -d ^ 2 / 2 := by nlinarith
      gcongr
    unfold rootFun
    rw [le_div_iff₀ (by positivity), one_mul]
    calc d ^ 2 ≤ d := by nlinarith
      _ ≤ √L * phi 1 := min_le_right _ _
      _ ≤ _ := by gcongr
  set e : ℝ := 1 + √L with he
  have he1 : 1 ≤ e := by linarith
  have hev : rootFun L e ≤ 1 := by
    have h1 : phi e ≤ 1 := by
      unfold phi
      rw [div_le_one (by positivity)]
      calc Real.exp (-e ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg e])
        _ ≤ √(2 * Real.pi) := by
            rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
    unfold rootFun
    rw [div_le_one (by positivity)]
    calc √L * phi e ≤ √L * 1 := by gcongr
      _ ≤ e ^ 2 := by nlinarith
  have hcont : ContinuousOn (rootFun L) (Icc d e) := by
    unfold rootFun
    refine ((continuous_const.mul continuous_phi).continuousOn).div (by fun_prop) ?_
    intro x hx
    have : 0 < x := hd0.trans_le hx.1
    positivity
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' (hd1.trans he1) hcont ⟨hev, hdv⟩
  have hu0 : 0 < u := hd0.trans_le hu.1
  refine ⟨u, ⟨hu0, hue⟩, fun v hv => ?_⟩
  exact (rootFun_strictAntiOn hL).injOn hv.1 hu0 (hv.2.trans hue.symm)

open Classical in
/-- The root `u_L`. Outside `L > 0`, where no equation is posed, the value is irrelevant. -/
noncomputable def barrierRoot (L : ℝ) : ℝ :=
  if h : 0 < L then (existsUnique_root h).choose else 1

theorem barrierRoot_spec {L : ℝ} (hL : 0 < L) :
    0 < barrierRoot L ∧ √L * phi (barrierRoot L) / barrierRoot L ^ 2 = 1 := by
  unfold barrierRoot
  rw [dite_eq_left hL]
  exact (existsUnique_root hL).choose_spec.1

/-- The scale `a = √L / u_L`. -/
noncomputable def barrierScale (L : ℝ) : ℝ := √L / barrierRoot L

/-- The center `b = L + √L u_L`. -/
noncomputable def barrierCenter (L : ℝ) : ℝ := L + √L * barrierRoot L

/-- `u_L ^ 2 = log L - 4 log u_L - log (2π)`. -/
theorem barrierRoot_sq {L : ℝ} (hL : 0 < L) :
    barrierRoot L ^ 2 = Real.log L - 4 * Real.log (barrierRoot L) - Real.log (2 * Real.pi) := by
  obtain ⟨hu, he⟩ := barrierRoot_spec hL
  set u := barrierRoot L
  rw [div_eq_one_iff_eq (by positivity)] at he
  have h := congrArg Real.log he
  unfold phi at h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt hL.le, Real.log_sqrt (by positivity), Real.log_pow] at h
  push_cast at h
  linarith

/-- The squared scale in exponential form. -/
theorem barrierScale_sq {L : ℝ} (hL : 0 < L) :
    barrierScale L ^ 2 = √L * (√(2 * Real.pi) * Real.exp (barrierRoot L ^ 2 / 2)) := by
  obtain ⟨hu, he⟩ := barrierRoot_spec hL
  set u := barrierRoot L with hudef
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hpi : 0 < √(2 * Real.pi) := by positivity
  unfold barrierScale phi at *
  rw [div_eq_one_iff_eq (by positivity)] at he
  have h1 : Real.exp (-u ^ 2 / 2) * Real.exp (u ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have h2 := Real.exp_pos (-u ^ 2 / 2)
  have h3 : Real.exp (u ^ 2 / 2) = (Real.exp (-u ^ 2 / 2))⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [← hudef, div_pow, h3]
  generalize Real.exp (-u ^ 2 / 2) = E at he h2
  rw [← he]
  field_simp

section Limits

variable {ι : Type*} {l : Filter ι} {L : ι → ℝ}

theorem barrierRoot_tendsto (hL : Tendsto L l atTop) :
    Tendsto (fun i => barrierRoot (L i)) l atTop := by
  rw [tendsto_atTop]
  intro K
  have hlog := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_gt_atTop 0,
    hlog.eventually_gt_atTop ((max K 1) ^ 2 + 4 * max K 1 + Real.log (2 * Real.pi))] with i h0 h1
  obtain ⟨hu, -⟩ := barrierRoot_spec h0
  have h2 := barrierRoot_sq h0
  by_contra! hlt
  have h3 := Real.log_le_sub_one_of_pos hu
  have h4 : barrierRoot (L i) < max K 1 := hlt.trans_le (le_max_left _ _)
  simp only [Function.comp] at h1
  nlinarith

theorem log_div_root_sq_tendsto (hL : Tendsto L l atTop) :
    Tendsto (fun i => Real.log (L i) / barrierRoot (L i) ^ 2) l (𝓝 1) := by
  have hu := barrierRoot_tendsto hL
  have h1 : Tendsto (fun i => 1 + 4 * (Real.log (barrierRoot (L i)) / barrierRoot (L i) ^ 2) +
      Real.log (2 * Real.pi) * (1 / barrierRoot (L i) ^ 2)) l (𝓝 (1 + 4 * 0 +
        Real.log (2 * Real.pi) * 0)) := by
    have e1 : Tendsto (fun x : ℝ => Real.log x / x ^ 2) atTop (𝓝 0) := by
      have := isLittleO_log_rpow_atTop (r := 2) (by norm_num)
      refine this.tendsto_div_nhds_zero.congr fun x => by simp
    have e2 : Tendsto (fun x : ℝ => 1 / x ^ 2) atTop (𝓝 0) := by
      exact (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).inv_tendsto_atTop.congr
        fun x => by simp
    exact (tendsto_const_nhds.add ((e1.comp hu).const_mul _)).add ((e2.comp hu).const_mul _)
  simp only [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with i h0
  obtain ⟨hu, -⟩ := barrierRoot_spec h0
  have h2 := barrierRoot_sq h0
  rw [eq_div_iff (by positivity)]
  field_simp
  linarith

/-- `u_L ~ √(log L)`. -/
theorem barrierRoot_div_sqrt_log_tendsto (hL : Tendsto L l atTop) :
    Tendsto (fun i => barrierRoot (L i) / √(Real.log (L i))) l (𝓝 1) := by
  have h := ((log_div_root_sq_tendsto hL).sqrt).inv₀ (by simp)
  simp only [Real.sqrt_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 1] with i h0
  obtain ⟨hu, -⟩ := barrierRoot_spec (zero_lt_one.trans h0)
  rw [Real.sqrt_div (Real.log_nonneg h0.le), Real.sqrt_sq hu.le, inv_div]

theorem log_le_root_sq (hL : Tendsto L l atTop) :
    ∀ᶠ i in l, Real.log (L i) ≤ 2 * barrierRoot (L i) ^ 2 ∧
      barrierRoot (L i) ^ 2 ≤ 2 * Real.log (L i) := by
  have h := log_div_root_sq_tendsto hL
  filter_upwards [h.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    h.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num), hL.eventually_gt_atTop 0]
    with i h1 h2 h0
  obtain ⟨hu, -⟩ := barrierRoot_spec h0
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  constructor <;> linarith

/-- Every fixed power of the root is negligible against `√L`. -/
theorem root_pow_div_sqrt_tendsto (hL : Tendsto L l atTop) (n : ℕ) :
    Tendsto (fun i => barrierRoot (L i) ^ n / √(L i)) l (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 2 ^ n * (Real.log x ^ n / √x)) atTop (𝓝 0) := by
    have := isLittleO_log_rpow_rpow_atTop (n : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
    have h := this.tendsto_div_nhds_zero.const_mul ((2 : ℝ) ^ n)
    rw [mul_zero] at h
    refine h.congr fun x => by rw [Real.rpow_natCast, Real.sqrt_eq_rpow]
  refine squeeze_zero' ?_ ?_ (h1.comp hL)
  · filter_upwards [hL.eventually_gt_atTop 0] with i h0
    have := (barrierRoot_spec h0).1
    positivity
  · filter_upwards [log_le_root_sq hL, (barrierRoot_tendsto hL).eventually_ge_atTop 1] with i h2 h3
    simp only [Function.comp]
    rw [← mul_div_assoc, ← mul_pow]
    have : barrierRoot (L i) ≤ 2 * Real.log (L i) := by nlinarith [h2.2]
    gcongr

theorem barrierScale_pos {x : ℝ} (hx : 0 < x) : 0 < barrierScale x :=
  div_pos (Real.sqrt_pos.2 hx) (barrierRoot_spec hx).1

theorem root_pow_div_scale_tendsto (hL : Tendsto L l atTop) (n : ℕ) :
    Tendsto (fun i => barrierRoot (L i) ^ n / barrierScale (L i)) l (𝓝 0) := by
  refine (root_pow_div_sqrt_tendsto hL (n + 1)).congr fun i => ?_
  unfold barrierScale
  rw [div_div_eq_mul_div, pow_succ]

theorem barrierScale_tendsto (hL : Tendsto L l atTop) :
    Tendsto (fun i => barrierScale (L i)) l atTop := by
  have h := (root_pow_div_scale_tendsto hL 0)
  simp only [pow_zero, one_div] at h
  have h2 : Tendsto (fun i => (barrierScale (L i))⁻¹) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0] with i h0
    exact inv_pos.2 (barrierScale_pos h0)
  exact h2.inv_tendsto_nhdsGT_zero.congr fun i => by simp

theorem log_pow_div_scale_tendsto (hL : Tendsto L l atTop) (n : ℕ) :
    Tendsto (fun i => Real.log (L i) ^ n / barrierScale (L i)) l (𝓝 0) := by
  have h := (root_pow_div_scale_tendsto hL (2 * n)).const_mul ((2 : ℝ) ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hL.eventually_gt_atTop 1] with i h0
    have := barrierScale_pos (zero_lt_one.trans h0)
    have := Real.log_nonneg h0.le
    positivity
  · filter_upwards [log_le_root_sq hL, hL.eventually_gt_atTop 1] with i h2 h0
    have := barrierScale_pos (zero_lt_one.trans h0)
    have := Real.log_nonneg h0.le
    rw [← mul_div_assoc, pow_mul, ← mul_pow]
    gcongr
    exact h2.1

/-- The scale is negligible against `√L`, hence against `L`. -/
theorem barrierScale_le_sqrt (hL : Tendsto L l atTop) :
    ∀ᶠ i in l, barrierScale (L i) ≤ √(L i) := by
  filter_upwards [(barrierRoot_tendsto hL).eventually_ge_atTop 1] with i h
  exact div_le_self (Real.sqrt_nonneg _) h

end Limits

end ErdosBarrierHeights
