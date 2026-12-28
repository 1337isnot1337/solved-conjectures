import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Power series in the unit disc

`coef f n` is the `n`-th Taylor coefficient of `f` at the origin. The file collects the
elementary rules for these coefficients that the later files use: uniqueness, products,
derivatives and absolute convergence.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology
noncomputable section

/-- The `n`-th Taylor coefficient of `f` at the origin. -/
def coef (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- `f` is the sum of the power series with coefficients `a` in the unit disc. -/
def Ser (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n => a n * z ^ n) (f z)

theorem ser_coef {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) : Ser (coef f) f := by
  intro z hz
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  simp only [sub_zero, smul_eq_mul] at h
  refine h.congr_fun fun n => ?_
  rw [coef]; ring

theorem Ser.summable_norm {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Ser a f) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r < 1) : Summable fun n => ‖a n‖ * r ^ n := by
  have := (h r (by simpa [abs_of_nonneg h0] using h1)).summable.norm
  simpa [abs_of_nonneg h0] using this

theorem Ser.hasFPowerSeriesOnBall {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Ser a f) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  refine ⟨?_, one_pos, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
    refine (h.summable_norm r.2 hr').of_nonneg_of_le (fun n => by positivity) fun n => ?_
    exact mul_le_mul_of_nonneg_right
      (FormalMultilinearSeries.ofScalars_norm (E := ℂ) a n).le (by positivity)
  · intro y hy
    have hy' : y ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_eball] at hy
      rw [Metric.mem_ball]
      rw [edist_dist] at hy
      exact (ENNReal.ofReal_lt_one).1 hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h y hy'

theorem Ser.differentiableOn {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Ser a f) :
    DifferentiableOn ℂ f (ball 0 1) := by
  have := h.hasFPowerSeriesOnBall.differentiableOn
  rwa [show (1 : ENNReal) = ENNReal.ofReal 1 by simp, Metric.eball_ofReal] at this

/-- The coefficients of a power series are determined by its sum. -/
theorem Ser.eq_coef {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Ser a f) : a = coef f := by
  have h1 := h.hasFPowerSeriesOnBall.hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  have h3 := h1.eq_formalMultilinearSeries h2
  funext n
  have h4 := congrArg (fun p => FormalMultilinearSeries.coeff p n) h3
  simpa [FormalMultilinearSeries.coeff_ofScalars, coef] using h4

theorem Ser.mul {a b : ℕ → ℂ} {f g : ℂ → ℂ} (hf : Ser a f) (hg : Ser b g) :
    Ser (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) (fun z => f z * g z) := by
  intro z hz
  have h1 := hasSum_sum_range_mul_of_summable_norm (hf z hz).summable.norm (hg z hz).summable.norm
  rw [(hf z hz).tsum_eq, (hg z hz).tsum_eq] at h1
  refine h1.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show z ^ n = z ^ k * z ^ (n - k) by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]]
  ring

theorem coef_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (n : ℕ) :
    coef (fun z => f z * g z) n = ∑ k ∈ Finset.range (n + 1), coef f k * coef g (n - k) :=
  (congrFun ((ser_coef hf).mul (ser_coef hg)).eq_coef n).symm

theorem Ser.add {a b : ℕ → ℂ} {f g : ℂ → ℂ} (hf : Ser a f) (hg : Ser b g) :
    Ser (fun n => a n + b n) (fun z => f z + g z) := fun z hz =>
  ((hf z hz).add (hg z hz)).congr_fun fun n => by ring

theorem Ser.const_mul {a : ℕ → ℂ} {f : ℂ → ℂ} (hf : Ser a f) (c : ℂ) :
    Ser (fun n => c * a n) (fun z => c * f z) := fun z hz =>
  ((hf z hz).mul_left c).congr_fun fun n => by ring

theorem coef_congr {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h : EqOn f g (ball 0 1)) : coef f = coef g := by
  have : Ser (coef f) g := fun z hz => by rw [← h hz]; exact ser_coef hf z hz
  exact this.eq_coef

theorem coef_deriv (f : ℂ → ℂ) (n : ℕ) : coef (deriv f) n = (n + 1) * coef f (n + 1) := by
  rw [coef, coef, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem coef_zero (f : ℂ → ℂ) : coef f 0 = f 0 := by simp [coef]

theorem coef_one (f : ℂ → ℂ) : coef f 1 = deriv f 0 := by simp [coef]

/-- The coefficients of `log (1 - z)`. -/
theorem ser_log : Ser (fun n => -(1 / (n : ℂ))) (fun z => Complex.log (1 - z)) := by
  intro z hz
  have := (Complex.hasSum_taylorSeries_neg_log (by simpa using hz : ‖z‖ < 1)).neg
  rw [neg_neg] at this
  exact this.congr_fun fun n => by ring

theorem deriv_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    DifferentiableOn ℂ (deriv f) (ball 0 1) := hf.deriv isOpen_ball

/-- A zero-free analytic function in the disc with value `1` at the origin has an analytic
logarithm that vanishes at the origin. -/
theorem exists_log {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) (h0 : q 0 = 1) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, q z = Complex.exp (L z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv q z / q z) (ball 0 1) :=
    (deriv_differentiableOn hq).div hq hne
  obtain ⟨L, hL0, hL⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hLd : DifferentiableOn ℂ L (ball 0 1) := fun z hz =>
    (hL z hz).differentiableAt.differentiableWithinAt
  refine ⟨L, hLd, hL0, fun z hz => ?_⟩
  have hc : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun w => q w * Complex.exp (-L w)) 0 w := by
    intro w hw
    have h1 := (hq.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2 := h1.mul (hL w hw).neg.cexp
    convert h2 using 1
    field_simp [hne w hw]
    ring
  have hconst := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun w => q w * Complex.exp (-L w))
    (fun w hw => (hc w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      ext
      simpa using (hc w hw).deriv) hz (mem_ball_self one_pos)
  simp only [h0, hL0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [Complex.exp_neg] at hconst
  field_simp at hconst
  exact hconst

end
end DurenTauberianCoefficients
