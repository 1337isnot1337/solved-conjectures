import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The smoothed kernel on the half-plane and Lemma 4

`G ξ = ∫₀¹ 6σ(1-σ)/(ξ-σ) dσ` is bounded off `[0,1]`.  Lemma 4 of the written proof
approximates it on the closed right half-plane, outside a narrow strip, by a rational function whose
only pole is `-1`.  Runge's theorem is not used: the poles are pushed from `[0,1]` to `-1` by
geometric series inside a closed subalgebra of bounded continuous functions.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real BoundedContinuousFunction

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- The weight `6σ(1-σ)`. -/
def wt (σ : ℝ) : ℝ := 6 * σ * (1 - σ)

theorem wt_cont : Continuous wt := by unfold wt; fun_prop

theorem wt_nonneg {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1) : 0 ≤ wt σ :=
  mul_nonneg (by linarith [h.1]) (by linarith [h.2])

theorem integral_wt : ∫ σ in (0 : ℝ)..1, wt σ = 1 := by
  have : ∀ σ : ℝ, wt σ = 6 * σ - 6 * σ ^ 2 := fun σ => by unfold wt; ring
  simp only [this]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  norm_num

/-- The function `G` of the written proof. -/
def G (ξ : ℂ) : ℂ := ∫ σ in (0 : ℝ)..1, (wt σ : ℂ) * (ξ - σ)⁻¹

/-- `ξ` does not lie in the segment `[0,1]`. -/
def OffSeg (ξ : ℂ) : Prop := ∀ σ ∈ Icc (0 : ℝ) 1, ξ - σ ≠ 0

theorem contOn_kernel {ξ : ℂ} (h : OffSeg ξ) :
    ContinuousOn (fun σ : ℝ => (ξ - σ)⁻¹) (Icc 0 1) :=
  ContinuousOn.inv₀ (by fun_prop) h

theorem intble_kernel {ξ : ℂ} (h : OffSeg ξ) {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun σ : ℝ => (f σ : ℂ) * (ξ - σ)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.mul (by fun_prop) ((contOn_kernel h).mono ?_)
  exact uIcc_subset_Icc ha hb

theorem re_G {ξ : ℂ} (h : OffSeg ξ) :
    (G ξ).re = ∫ σ in (0 : ℝ)..1, wt σ * ((ξ - σ)⁻¹).re := by
  have hi := intble_kernel h wt_cont (a := 0) (b := 1) (by simp) (by simp)
  have := Complex.reCLM.intervalIntegral_comp_comm hi
  rw [G, ← Complex.reCLM_apply, ← this]
  simp

theorem intble_re {ξ : ℂ} (h : OffSeg ξ) :
    IntervalIntegrable (fun σ : ℝ => wt σ * ((ξ - σ)⁻¹).re) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact wt_cont.continuousOn.mul (Complex.continuous_re.comp_continuousOn (contOn_kernel h))

theorem re_G_le {ξ : ℂ} (h : OffSeg ξ) {c : ℝ} (hc : ∀ σ ∈ Icc (0 : ℝ) 1, ((ξ - σ)⁻¹).re ≤ c) :
    (G ξ).re ≤ c := by
  rw [re_G h]
  calc _ ≤ ∫ σ in (0 : ℝ)..1, wt σ * c :=
        intervalIntegral.integral_mono_on zero_le_one (intble_re h)
          ((wt_cont.mul continuous_const).intervalIntegrable _ _)
          fun σ hσ => mul_le_mul_of_nonneg_left (hc σ hσ) (wt_nonneg hσ)
    _ = c := by rw [intervalIntegral.integral_mul_const, integral_wt, one_mul]

theorem le_re_G {ξ : ℂ} (h : OffSeg ξ) {c : ℝ} (hc : ∀ σ ∈ Icc (0 : ℝ) 1, c ≤ ((ξ - σ)⁻¹).re) :
    c ≤ (G ξ).re := by
  rw [re_G h]
  calc c = ∫ σ in (0 : ℝ)..1, wt σ * c := by
        rw [intervalIntegral.integral_mul_const, integral_wt, one_mul]
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
          ((wt_cont.mul continuous_const).intervalIntegrable _ _) (intble_re h)
          fun σ hσ => mul_le_mul_of_nonneg_left (hc σ hσ) (wt_nonneg hσ)

theorem G_symm (ξ : ℂ) : G (1 - ξ) = -G ξ := by
  unfold G
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun σ : ℝ => (wt σ : ℂ) * (1 - ξ - σ)⁻¹) 1
  simp only [sub_zero, sub_self] at this
  rw [← this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have h1 : wt (1 - σ) = wt σ := by unfold wt; ring
  simp only [h1]
  rw [← mul_neg, ← inv_neg]
  congr 2; push_cast; ring

theorem kernel_bound {x y : ℝ} (hx : 0 ≤ x) (hy : y ≠ 0) :
    ‖∫ σ in (0 : ℝ)..(2 * x), ((⟨x, y⟩ : ℂ) - σ)⁻¹‖ ≤ π := by
  set f : ℝ → ℂ := fun t => ((⟨0, y⟩ : ℂ) - t)⁻¹ with hf
  have hne : ∀ t : ℝ, (⟨0, y⟩ : ℂ) - t ≠ 0 := fun t h => hy (by simpa using congrArg Complex.im h)
  have hfc : Continuous f := Continuous.inv₀ (by fun_prop) hne
  have e1 : ∫ σ in (0 : ℝ)..(2 * x), ((⟨x, y⟩ : ℂ) - σ)⁻¹ = ∫ t in (-x)..x, f t := by
    have := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2 * x) f x
    rw [zero_sub, show 2 * x - x = x by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hf]; congr 1
    apply Complex.ext <;> simp
  have e2 : ∫ t in (-x)..x, f t = ∫ t in (-x)..x, f (-t) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have e3 : (2 : ℂ) * ∫ t in (-x)..x, f t = ∫ t in (-x)..x, (f t + f (-t)) := by
    have h2 : IntervalIntegrable (fun t => f (-t)) volume (-x) x :=
      (hfc.comp continuous_neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) h2, ← e2]; ring
  have e4 : ∀ t, ‖f t + f (-t)‖ ≤ 2 * (|y| * (|y| ^ 2 + t ^ 2)⁻¹) := by
    intro t
    have hp : 0 < y ^ 2 + t ^ 2 := by positivity
    have : f t + f (-t) = (⟨0, -(2 * y * (y ^ 2 + t ^ 2)⁻¹)⟩ : ℂ) := by
      have a1 := hne t
      have a2 := hne (-t)
      simp only [hf]
      rw [← one_div, ← one_div, div_add_div _ _ a1 a2, div_eq_iff (mul_ne_zero a1 a2)]
      apply Complex.ext
      · simp; ring_nf; simp
      · simp; field_simp; ring
    rw [this, sq_abs, ← abs_of_pos (inv_pos.2 hp), ← abs_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [abs_zero, zero_add, abs_neg, abs_mul, abs_two]
    exact le_of_eq (by rw [abs_abs]; ring)
  have e5 : ∫ t in (-x)..x, |y| * (|y| ^ 2 + t ^ 2)⁻¹ ≤ π := by
    have hy' : |y| ≠ 0 := by simpa using hy
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hy', ← mul_assoc,
      mul_inv_cancel₀ hy', one_mul]
    linarith [Real.arctan_lt_pi_div_two (x / |y|), Real.neg_pi_div_two_lt_arctan (-x / |y|)]
  have e6 : ‖(2 : ℂ) * ∫ t in (-x)..x, f t‖ ≤ 2 * π := by
    rw [e3]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t _ => e4 t).trans ?_
    · exact ((hfc.add (hfc.comp continuous_neg)).norm).intervalIntegrable _ _
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => ?_))
      positivity
    · rw [intervalIntegral.integral_const_mul]; linarith
  rw [e1]
  rw [norm_mul, Complex.norm_ofNat] at e6
  linarith

/-- `G` is bounded by the absolute constant `18` off the segment `[0,1]`. -/
theorem G_bound {ξ : ℂ} (h : OffSeg ξ) : ‖G ξ‖ ≤ 18 := by
  wlog hx : ξ.re ≤ 1 / 2 generalizing ξ with H
  · have h' : OffSeg (1 - ξ) := by
      intro σ hσ h0
      refine h (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ ?_
      push_cast; linear_combination -h0
    have := H h' (by simp; linarith [not_le.1 hx])
    rwa [G_symm, norm_neg] at this
  have hn : ∀ σ : ℝ, |σ - ξ.re| ≤ ‖ξ - σ‖ := fun σ => by
    have := Complex.abs_re_le_norm (ξ - σ)
    rwa [Complex.sub_re, Complex.ofReal_re, abs_sub_comm] at this
  have hb : ∀ {c b : ℝ} {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → 0 ≤ c → |b| ≤ c * |σ - ξ.re| →
      ‖(b : ℂ) * (ξ - σ)⁻¹‖ ≤ c := by
    intro c b σ hσ hc hb
    have hp := norm_pos_iff.2 (h σ hσ)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, div_le_iff₀ hp]
    exact hb.trans (mul_le_mul_of_nonneg_left (hn σ) hc)
  rcases le_or_gt ξ.re 0 with h0 | h0
  · have : ‖G ξ‖ ≤ 6 * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      rw [uIoc_of_le zero_le_one] at hσ
      have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
      refine hb hσ' (by norm_num) ?_
      rw [abs_of_nonneg (wt_nonneg hσ'), abs_of_nonneg (by linarith [hσ.1])]
      unfold wt; nlinarith [hσ.1, hσ.2, mul_nonneg hσ.1.le hσ.1.le]
    norm_num at this; linarith
  · set x := ξ.re with hxd
    have hy : ξ.im ≠ 0 := by
      intro hy
      exact h x ⟨h0.le, by linarith⟩ (by apply Complex.ext <;> simp [hxd, hy])
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have m2 : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have s1 : G ξ = (∫ σ in (0 : ℝ)..(2 * x), (wt σ : ℂ) * (ξ - σ)⁻¹) +
        ∫ σ in (2 * x)..1, (wt σ : ℂ) * (ξ - σ)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals (intble_kernel h wt_cont m0 m2)
        (intble_kernel h wt_cont m2 m1)).symm
    have s2 : ∫ σ in (0 : ℝ)..(2 * x), (wt σ : ℂ) * (ξ - σ)⁻¹ =
        (∫ σ in (0 : ℝ)..(2 * x), ((wt σ - wt x : ℝ) : ℂ) * (ξ - σ)⁻¹) +
          wt x * ∫ σ in (0 : ℝ)..(2 * x), (ξ - σ)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (intble_kernel h (f := fun σ => wt σ - wt x) (wt_cont.sub continuous_const) m0 m2)
        (intble_kernel h (f := fun _ => wt x) continuous_const m0 m2)]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      push_cast; ring
    have b1 : ‖∫ σ in (0 : ℝ)..(2 * x), ((wt σ - wt x : ℝ) : ℂ) * (ξ - σ)⁻¹‖ ≤ 6 * |2 * x - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      rw [uIoc_of_le m2.1] at hσ
      refine hb ⟨hσ.1.le, hσ.2.trans m2.2⟩ (by norm_num) ?_
      have : wt σ - wt x = 6 * (σ - x) * (1 - σ - x) := by unfold wt; ring
      rw [this, abs_mul, abs_mul]
      have h1 : |1 - σ - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
      have h2 : |(6 : ℝ)| = 6 := by norm_num
      rw [h2]
      nlinarith [abs_nonneg (σ - x)]
    have b2 : ‖∫ σ in (2 * x)..1, (wt σ : ℂ) * (ξ - σ)⁻¹‖ ≤ 12 * |1 - 2 * x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      rw [uIoc_of_le m2.2] at hσ
      have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hσ.1], hσ.2⟩
      refine hb hσ' (by norm_num) ?_
      rw [abs_of_nonneg (wt_nonneg hσ'), abs_of_nonneg (by linarith [hσ.1])]
      unfold wt; nlinarith [hσ.1, hσ.2, mul_nonneg hσ'.1 hσ'.1]
    have b3 := kernel_bound (x := x) (y := ξ.im) h0.le hy
    have hξ : (⟨x, ξ.im⟩ : ℂ) = ξ := rfl
    rw [hξ] at b3
    have b4 : ‖(wt x : ℂ)‖ ≤ 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (wt_nonneg ⟨h0.le, by linarith⟩)]
      unfold wt; nlinarith [sq_nonneg (x - 1 / 2)]
    rw [abs_of_nonneg (by linarith)] at b1 b2
    have hπ := Real.pi_le_four
    have b5 : ‖(wt x : ℂ) * ∫ σ in (0 : ℝ)..(2 * x), (ξ - σ)⁻¹‖ ≤ 3 / 2 * 4 := by
      rw [norm_mul]
      exact mul_le_mul b4 (b3.trans hπ) (norm_nonneg _) (by norm_num)
    rw [s1, s2]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (∫ σ in (0 : ℝ)..(2 * x), ((wt σ - wt x : ℝ) : ℂ) * (ξ - σ)⁻¹)
      (wt x * ∫ σ in (0 : ℝ)..(2 * x), (ξ - σ)⁻¹)
    linarith

/-- The strip `S` of Lemma 4. -/
def strip (δ : ℝ) : Set ℂ := {ξ | ξ.re < 2 ∧ |ξ.im| < δ}

/-- The closed right half-plane without the strip. -/
abbrev Out (δ : ℝ) : Type := {ξ : ℂ // 0 ≤ ξ.re ∧ ξ ∉ strip δ}

theorem out_dist {δ : ℝ} (hδ : δ ≤ 1) (ξ : Out δ) {p : ℝ} (hp : p ≤ 1) : δ ≤ ‖(ξ : ℂ) - p‖ := by
  obtain ⟨ξ, -, h⟩ := ξ
  simp only [strip, mem_ofPred_eq, not_and_or, not_lt] at h
  rcases h with h | h
  · have := (le_abs_self _).trans (Complex.abs_re_le_norm (ξ - p))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  · have := Complex.abs_im_le_norm (ξ - p)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    exact h.trans this

theorem out_offSeg {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ 1) (ξ : Out δ) : OffSeg ξ := fun _ hσ =>
  norm_pos_iff.1 (h0.trans_le (out_dist hδ ξ hσ.2))

section Push

variable {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ 1)
include h0 hδ

theorem out_ne (ξ : Out δ) {p : ℝ} (hp : p ≤ 1) : (ξ : ℂ) - p ≠ 0 :=
  norm_pos_iff.1 (h0.trans_le (out_dist hδ ξ hp))

/-- The bounded continuous function `1 / (ξ - min p 1)`. -/
def cau (p : ℝ) : Out δ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ξ : Out δ => ((ξ : ℂ) - (min p 1 : ℝ))⁻¹)
    (Continuous.inv₀ (by fun_prop) fun ξ => out_ne h0 hδ ξ (min_le_right _ _)) δ⁻¹ fun ξ => by
      rw [norm_inv]; exact inv_anti₀ h0 (out_dist hδ ξ (min_le_right _ _))

theorem cau_apply {p : ℝ} (hp : p ≤ 1) (ξ : Out δ) : cau h0 hδ p ξ = ((ξ : ℂ) - p)⁻¹ := by
  change ((ξ : ℂ) - (min p 1 : ℝ))⁻¹ = _
  rw [min_eq_left hp]

theorem cau_norm (p : ℝ) : ‖cau h0 hδ p‖ ≤ δ⁻¹ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (inv_nonneg.2 h0.le) _

/-- Uniform limits of polynomials in `1 / (ξ + 1)`. -/
def alg : Subalgebra ℂ (Out δ →ᵇ ℂ) :=
  (Algebra.adjoin ℂ {cau h0 hδ (-1)}).topologicalClosure

theorem alg_closed : IsClosed (alg h0 hδ : Set (Out δ →ᵇ ℂ)) :=
  Subalgebra.isClosed_topologicalClosure _

/-- One pole-pushing step. -/
theorem push {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) (hpq : |q - p| ≤ δ / 2)
    (h : cau h0 hδ p ∈ alg h0 hδ) : cau h0 hδ q ∈ alg h0 hδ := by
  set w := cau h0 hδ p
  set x : Out δ →ᵇ ℂ := ((q - p : ℝ) : ℂ) • w with hx
  have hxn : ‖x‖ < 1 := by
    rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ δ / 2 * δ⁻¹ := mul_le_mul hpq (cau_norm h0 hδ p) (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hxA : x ∈ alg h0 hδ := (alg h0 hδ).smul_mem h _
  have hsum : (∑' i : ℕ, x ^ i) ∈ alg h0 hδ := by
    refine (alg_closed h0 hδ).mem_of_tendsto
      (summable_geometric_of_norm_lt_one hxn).hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ hxA i
  have hid : (1 - x) * cau h0 hδ q = w := by
    ext ξ
    have a1 := out_ne h0 hδ ξ hp
    have a2 := out_ne h0 hδ ξ hq
    change (1 - ((q - p : ℝ) : ℂ) * cau h0 hδ p ξ) * cau h0 hδ q ξ = cau h0 hδ p ξ
    rw [cau_apply h0 hδ hp, cau_apply h0 hδ hq]
    field_simp
    push_cast; ring
  have : cau h0 hδ q = (∑' i : ℕ, x ^ i) * w := by
    rw [← hid, ← mul_assoc, geom_series_mul_neg x hxn, one_mul]
  rw [this]
  exact (alg h0 hδ).mul_mem hsum h

theorem cau_mem {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) : cau h0 hδ q ∈ alg h0 hδ := by
  have key : ∀ n : ℕ, ∀ q ∈ Icc (-1 : ℝ) 1, q ≤ -1 + n * (δ / 2) → cau h0 hδ q ∈ alg h0 hδ := by
    intro n
    induction n with
    | zero =>
      intro q hq h
      have : q = -1 := le_antisymm (by simpa using h) hq.1
      rw [this]
      exact Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin rfl)
    | succ n ih =>
      intro q hq h
      push_cast at h
      have hm : max (-1) (q - δ / 2) ∈ Icc (-1 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hq.2])⟩
      refine push h0 hδ hm.2 hq.2 ?_ (ih _ hm (max_le ?_ (by linarith)))
      · rcases max_cases (-1 : ℝ) (q - δ / 2) with ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e, abs_le] <;>
          constructor <;> linarith [hq.1]
      · have : 0 ≤ n * (δ / 2) := by positivity
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / (δ / 2))
  refine key n q hq ?_
  rw [div_le_iff₀ (by positivity)] at hn
  linarith [hq.2]

theorem cau_lip (p q : ℝ) : ‖cau h0 hδ p - cau h0 hδ q‖ ≤ δ⁻¹ * δ⁻¹ * |min q 1 - min p 1| := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun ξ => ?_
  change ‖((ξ : ℂ) - (min p 1 : ℝ))⁻¹ - ((ξ : ℂ) - (min q 1 : ℝ))⁻¹‖ ≤ _
  have a1 := out_ne h0 hδ ξ (min_le_right p 1)
  have a2 := out_ne h0 hδ ξ (min_le_right q 1)
  have : ((ξ : ℂ) - (min p 1 : ℝ))⁻¹ - ((ξ : ℂ) - (min q 1 : ℝ))⁻¹ =
      ((ξ : ℂ) - (min p 1 : ℝ))⁻¹ * ((ξ : ℂ) - (min q 1 : ℝ))⁻¹ * ((min p 1 - min q 1 : ℝ) : ℂ) := by
    rw [inv_sub_inv a1 a2, div_eq_mul_inv, mul_inv]; push_cast; ring
  rw [this, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  gcongr
  · exact out_dist hδ ξ (min_le_right _ _)
  · exact out_dist hδ ξ (min_le_right _ _)

theorem cau_cont : Continuous (cau h0 hδ) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => cau_lip h0 hδ q p) ?_
  have : Continuous fun q : ℝ => δ⁻¹ * δ⁻¹ * |min p 1 - min q 1| := by fun_prop
  simpa using this.tendsto p

/-- **Lemma 4.** The rational function `T(1/(ξ+1)) / (ξ+1)`, whose only pole is `-1` and which
vanishes at infinity, approximates `G` on the closed right half-plane outside the strip. -/
theorem lemma4 {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℂ[X], ∀ ξ : ℂ, 0 ≤ ξ.re → ξ ∉ strip δ →
      ‖(ξ + 1)⁻¹ * T.eval (ξ + 1)⁻¹ - G ξ‖ ≤ ε / (1 + ‖ξ‖ ^ 2) := by
  set u := cau h0 hδ (-1) with hu
  set Φ : ℝ → (Out δ →ᵇ ℂ) := fun σ =>
    ((wt σ * (1 + σ) : ℝ) : ℂ) • (1 + ((1 + σ : ℝ) : ℂ) • cau h0 hδ σ) with hΦ
  have hΦc : Continuous Φ := by
    have := cau_cont h0 hδ
    have := wt_cont
    simp only [hΦ]; fun_prop
  have hΦi : IntervalIntegrable Φ volume 0 1 := hΦc.intervalIntegrable _ _
  set I := ∫ σ in (0 : ℝ)..1, Φ σ with hI
  have hIA : I ∈ alg h0 hδ := by
    have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [hI, intervalIntegral.integral_of_le zero_le_one]
    refine Convex.integral_mem (s := (alg h0 hδ : Set (Out δ →ᵇ ℂ))) ?_ (alg_closed h0 hδ) ?_ hΦi.1
    · exact ((alg h0 hδ).toSubmodule.restrictScalars ℝ).convex
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
      refine (alg h0 hδ).smul_mem ((alg h0 hδ).add_mem (one_mem _) ((alg h0 hδ).smul_mem ?_ _)) _
      exact cau_mem h0 hδ ⟨by linarith [hσ.1], hσ.2⟩
  have hIe : ∀ ξ : Out δ, I ξ = ((ξ : ℂ) + 1) ^ 2 * (G ξ - ((ξ : ℂ) + 1)⁻¹) := by
    intro ξ
    have ho := out_offSeg h0 hδ ξ
    have hne : (ξ : ℂ) + 1 ≠ 0 := by
      simpa using out_ne h0 hδ ξ (p := -1) (by norm_num)
    have h1 : I ξ = ∫ σ in (0 : ℝ)..1, Φ σ ξ :=
      ((BoundedContinuousFunction.evalCLM ℂ ξ).intervalIntegral_comp_comm hΦi).symm
    have h2 : ((ξ : ℂ) + 1)⁻¹ = ∫ σ in (0 : ℝ)..1, (wt σ : ℂ) * ((ξ : ℂ) + 1)⁻¹ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_wt]; simp
    have h3 : IntervalIntegrable (fun σ : ℝ => (wt σ : ℂ) * ((ξ : ℂ) + 1)⁻¹) volume 0 1 :=
      ((Complex.continuous_ofReal.comp wt_cont).mul continuous_const).intervalIntegrable _ _
    rw [h2, G, ← intervalIntegral.integral_sub (intble_kernel ho wt_cont (by simp) (by simp)) h3,
      ← intervalIntegral.integral_const_mul, h1]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le zero_le_one] at hσ
    have a1 := ho σ hσ
    change ((wt σ * (1 + σ) : ℝ) : ℂ) * (1 + ((1 + σ : ℝ) : ℂ) * cau h0 hδ σ ξ) = _
    rw [cau_apply h0 hδ hσ.2]
    field_simp
    push_cast; ring
  obtain ⟨y, hy, hyI⟩ := Metric.mem_closure_iff.1 hIA ε hε
  have hy' : y ∈ Algebra.adjoin ℂ {u} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨Q, hQ⟩ := hy'
  have hQe : ∀ ξ : Out δ, y ξ = Q.eval ((ξ : ℂ) + 1)⁻¹ := by
    intro ξ
    have h1 : u ξ = ((ξ : ℂ) + 1)⁻¹ := by
      rw [hu, cau_apply h0 hδ (by norm_num)]; simp
    have h2 : ∀ P : ℂ[X], (aeval u P : Out δ →ᵇ ℂ) ξ = P.eval (u ξ) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, BoundedContinuousFunction.add_apply, hp, hq, eval_add]
      | monomial n a =>
        rw [aeval_monomial, eval_monomial, ← Algebra.smul_def]
        rfl
    rw [← hQ, ← h1]
    exact h2 Q
  refine ⟨1 + X * Q, fun ξ h1 h2 => ?_⟩
  have hne : ξ + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  have h3 : ‖(I - y) ⟨ξ, h1, h2⟩‖ ≤ ε :=
    ((I - y).norm_coe_le_norm _).trans (by rw [← dist_eq_norm]; exact hyI.le)
  have h4 : (I - y) ⟨ξ, h1, h2⟩ = (ξ + 1) ^ 2 * (G ξ - (ξ + 1)⁻¹) - Q.eval (ξ + 1)⁻¹ := by
    rw [BoundedContinuousFunction.sub_apply, hIe, hQe]
  have h5 : (ξ + 1)⁻¹ * (1 + X * Q : ℂ[X]).eval (ξ + 1)⁻¹ - G ξ =
      -((I - y) ⟨ξ, h1, h2⟩) * ((ξ + 1) ^ 2)⁻¹ := by
    rw [h4]; simp only [eval_add, eval_one, eval_mul, eval_X]; field_simp; ring
  have h6 : 1 + ‖ξ‖ ^ 2 ≤ ‖ξ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  rw [h5, norm_mul, norm_neg, norm_inv, norm_pow, ← div_eq_mul_inv]
  gcongr

end Push

end

end RadialLimitsSmallCoefficients
