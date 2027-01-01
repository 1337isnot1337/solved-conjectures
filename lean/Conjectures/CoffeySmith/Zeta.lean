import Conjectures.ErdosTuranConjugacyClassOrders.ZetaStrip
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Facts about `(s - 1) ζ(s)` used for the Coffey–Smith disproof

`zetaE s = s + ∑ zetaTerm n s` is taken from the shared package. Here it is shown to be holomorphic
on `Re s > 1/16`, to agree with `(s - 1) ζ(s)` there (away from `s = 1`) and to grow at most
quadratically on `Re s ≥ 1/16`. The file also bounds `(s - 1) ζ(s)` from below on `Re s = 2` and
`ζ' / ζ` on `Re s ≥ 2`.
-/

open Complex Metric Set Filter Topology
open ErdosTuranConjugacyClassOrders (zetaE zetaTerm zetaTerm_eq zetaTerm_diff cpow_diff_le zetaE_eq)

namespace CoffeySmith

lemma zetaTerm_norm_le (n : ℕ) {s : ℂ} (hs : 1 / 16 ≤ s.re) :
    ‖zetaTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n + 1 : ℝ) ^ (-(17 / 16) : ℝ) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have ha : (0 : ℝ) < n + 1 := by positivity
  rcases eq_or_ne s 1 with rfl | h1
  · have h0 : zetaTerm n 1 = 0 := by simp [zetaTerm]
    simp [h0]
  rw [zetaTerm_eq n h1, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have key : ∀ x ∈ Set.uIoc (n + 1 : ℝ) (n + 2),
      ‖((n + 2 : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n + 1 : ℝ) ^ (-(17 / 16) : ℝ) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have h := cpow_diff_le (s := s) (a := n + 1) (x := x) (by linarith) ha
      ⟨hx.1.le, by linarith [hx.2]⟩
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const key).trans (le_of_eq ?_)
  rw [show (n + 2 : ℝ) - (n + 1) = 1 by ring, abs_one, mul_one]

lemma summable_zeta_exp : Summable fun n : ℕ => (n + 1 : ℝ) ^ (-(17 / 16) : ℝ) := by
  have := (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow.2 (by norm_num : (-(17 / 16) : ℝ) < -1))
  simpa using this

lemma zetaE_diffAt {s : ℂ} (hs : 1 / 16 < s.re) : DifferentiableAt ℂ zetaE s := by
  let U : Set ℂ := {w | 1 / 16 < w.re} ∩ ball 0 (‖s‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have h : DifferentiableOn ℂ (fun w => ∑' n, zetaTerm n w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_zeta_exp.mul_left ((‖s‖ + 1 + 1) * (‖s‖ + 1)))
      (fun n => (zetaTerm_diff n).differentiableOn) hU fun n w hw => ?_
    have h1 : ‖w‖ < ‖s‖ + 1 := mem_ball_zero_iff.1 hw.2
    have h2 : ‖w - 1‖ ≤ ‖s‖ + 1 + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h3 : 1 / 16 < w.re := hw.1
    refine (zetaTerm_norm_le n h3.le).trans ?_
    gcongr
  exact differentiableAt_id.add
    (h.differentiableAt (hU.mem_nhds ⟨hs, mem_ball_zero_iff.2 (by linarith)⟩))

lemma zetaE_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 16 ≤ s.re →
    ‖zetaE s‖ ≤ ‖s‖ + K * (‖s - 1‖ * ‖s‖) := by
  refine ⟨∑' n : ℕ, (n + 1 : ℝ) ^ (-(17 / 16) : ℝ), tsum_nonneg fun n => by positivity,
    fun s hs => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [mul_comm]
  exact tsum_of_norm_bounded (summable_zeta_exp.hasSum.mul_left _)
    fun n => zetaTerm_norm_le n hs

lemma zetaE_one : zetaE 1 = 1 := by simp [zetaE, zetaTerm]

/-- `zetaE s = (s - 1) ζ(s)` on `Re s > 1/16`, away from `s = 1`. -/
lemma zetaE_eq_mul_zeta {s : ℂ} (hs : 1 / 16 < s.re) (h1 : s ≠ 1) :
    zetaE s = (s - 1) * riemannZeta s := by
  set U : Set ℂ := {w | 1 / 16 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  set g : ℂ → ℂ := riemannZeta₁
  have hfa : AnalyticOnNhd ℂ zetaE U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (zetaE_diffAt hw).differentiableWithinAt) hU
  have hga : AnalyticOnNhd ℂ g U := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hmul : ∀ w : ℂ, w ≠ 1 → g w = (w - 1) * riemannZeta w := by
    intro w hw
    have : w - 1 ≠ 0 := sub_ne_zero.2 hw
    simp only [g, riemannZeta_eq_inv_sub_mul hw, mul_inv_cancel_left₀ this]
  have h2 : zetaE =ᶠ[𝓝 (2 : ℂ)] g := by
    have h3 : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [h3] with w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    rw [zetaE_eq hw, hmul w hw1]
  have := hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_halfSpace_re_gt _).isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) h2 hs
  rw [this, hmul s h1]

/-- A lower bound for `(s - 1) ζ(s)` on `Re s = 2`. -/
lemma zetaE_two_line (t : ℝ) : 1 / 3 ≤ ‖zetaE (2 + t * I)‖ := by
  set s : ℂ := 2 + t * I with hs
  have hre : s.re = 2 := by simp [hs]
  have h1re : 1 < s.re := by rw [hre]; norm_num
  have hs1 : 1 ≤ ‖s - 1‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp [hre]; norm_num
  rw [zetaE_eq h1re, norm_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) hs1)
  have hsum : Summable fun n : ℕ => 1 / (n + 1 : ℂ) ^ s := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h1re)
    simpa using this
  have htail : HasSum (fun n : ℕ => 1 / (n + 2 : ℂ) ^ s) (riemannZeta s - 1) := by
    have h2 := hsum.hasSum
    rw [← zeta_eq_tsum_one_div_nat_add_one_cpow h1re, ← hasSum_nat_add_iff' 1] at h2
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, div_one] at h2
    refine h2.congr_fun fun n => ?_
    push_cast; ring_nf
  have hz2 : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hle : ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [← htail.tsum_eq]
    refine tsum_of_norm_bounded hz2 fun n => le_of_eq ?_
    rw [norm_div, norm_one, show ((n : ℂ) + 2) = (((n + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity), hre, Real.rpow_two]
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have := norm_sub_norm_le (1 : ℂ) (riemannZeta s)
  rw [norm_one, norm_sub_rev] at this
  linarith

/-- For `Re s ≥ 2` the logarithmic derivative of `ζ` is `O(2^{-Re s})`. -/
lemma logDeriv_zeta_far : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (2 : ℝ) ^ (-s.re) := by
  have h2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  refine ⟨4 * ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖,
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => norm_nonneg _), fun s hs => ?_⟩
  have h1 : 1 < s.re := by linarith
  have e := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  rw [neg_div] at e
  rw [← norm_neg, ← e, LSeries]
  refine (tsum_of_norm_bounded ((h2.norm.hasSum).mul_left (4 * (2 : ℝ) ^ (-s.re)))
    fun n => ?_).trans (le_of_eq (by ring))
  rcases lt_or_ge n 2 with hn | hn
  · have : ArithmeticFunction.vonMangoldt n = 0 := by
      interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
    simp [LSeries.term, this]
  have hn0 : n ≠ 0 := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
    norm_natCast_cpow_of_pos (by omega), norm_natCast_cpow_of_pos (by omega),
    show (2 : ℂ).re = 2 by norm_num]
  have key : (n : ℝ) ^ (-s.re) ≤ 4 * (2 : ℝ) ^ (-s.re) * (n : ℝ) ^ (-(2 : ℝ)) := by
    have h3 : (n : ℝ) ^ (-(s.re - 2)) ≤ (2 : ℝ) ^ (-(s.re - 2)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by linarith)
    have h4 : (2 : ℝ) ^ (-(s.re - 2)) = 4 * (2 : ℝ) ^ (-s.re) := by
      rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_two]; norm_num
    rw [← h4, show -s.re = -(s.re - 2) + -(2 : ℝ) by ring, Real.rpow_add hnp]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  rw [Real.rpow_neg hnp.le, Real.rpow_neg hnp.le] at key
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left key (norm_nonneg _)).trans (le_of_eq (by ring))

end CoffeySmith
