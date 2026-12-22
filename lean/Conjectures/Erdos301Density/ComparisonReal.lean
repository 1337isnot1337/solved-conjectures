import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Erdos301Density.Comparison

/-!
# Erdős 301 density: the comparison function at real arguments

`Bfun P x = c₁ - ∑_{p ≤ x} d_p ∫_1^x h_p(t) dt/t²` is the comparison function (6) in the variable
`x = e^X`. At integers it equals the finite sum `Bcmp`; it is nonincreasing and tends to `C`.
-/

namespace Erdos301Density

open Finset Filter Topology MeasureTheory

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

/-- The comparison function (6): `B(x) = c₁ - ∑_{p ≤ x} d_p ∫_1^x h_p(t) dt/t²`. The step function
`h_p` depends only on `⌊t⌋`, and it vanishes for `t < p`. -/
noncomputable def Bfun (P : Finset ℕ → Prop) (x : ℝ) : ℝ :=
  Bbound P 1 - ∑ p ∈ Nat.primesLE ⌊x⌋₊, dprod p * ∫ t in (1 : ℝ)..x, hR P p ⌊t⌋₊ / t ^ 2

theorem step_intervalIntegrable (h : ℕ → ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => h ⌊t⌋₊ / t ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable (fun t : ℝ => h ⌊t⌋₊ / t ^ 2) :=
    ((measurable_from_nat (f := h)).comp Nat.measurable_floor).div (measurable_id.pow_const 2)
  apply Measure.integrableOn_of_bounded (M := ∑ n ∈ Finset.range (⌊b⌋₊ + 1), |h n|)
    (by simp) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 ≤ t := ha.trans ht.1.le
  have h2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < t ^ 2)]
  refine (div_le_self (abs_nonneg _) h2).trans ?_
  exact Finset.single_le_sum (f := fun n => |h n|) (fun n _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ht.2)))

theorem step_integral_unit (h : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), h ⌊t⌋₊ / t ^ 2 = h n / ((n : ℝ) * (n + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1 : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), h ⌊t⌋₊ / t ^ 2 =
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), h n / t ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have : ⌊t⌋₊ = n := by
      rw [Nat.floor_eq_iff (by linarith [ht.1])]
      exact ⟨ht.1.le, by have := ht.2; push_cast at this; exact this⟩
    simp only [this]
  rw [h1]
  have h2 : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), h n / t ^ 2 =
      (-(h n) / ((n + 1 : ℕ) : ℝ)) - (-(h n) / (n : ℝ)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -(h n) / t)
    · intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have e : -(h n) * -(t ^ 2)⁻¹ = h n / t ^ 2 := by rw [neg_mul_neg, div_eq_mul_inv]
      exact ((hasDerivAt_inv ht0).const_mul (-(h n))).congr_deriv e
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht0 : t ^ 2 ≠ 0 := pow_ne_zero _ (by linarith [ht.1])
      exact (continuousAt_const.div (continuousAt_id.pow 2) ht0).continuousWithinAt
  rw [h2]
  push_cast
  field_simp
  ring

theorem step_integral (h : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∫ t in (1 : ℝ)..(N : ℝ), h ⌊t⌋₊ / t ^ 2 =
      ∑ t ∈ Finset.Ico 1 N, h t / ((t : ℝ) * (t + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Finset.sum_Ico_succ_top hN, ← ih, ← step_integral_unit h N hN]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (step_intervalIntegrable h le_rfl h1)
      (step_intervalIntegrable h h1 (by push_cast; linarith))).symm

/-- At an integer `N`, `B(N)` is the finite sum `Bcmp P N`. -/
theorem Bfun_natCast (N : ℕ) : Bfun P N = Bcmp P N := by
  unfold Bfun Bcmp
  rw [Nat.floor_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.primesLE_zero]
  · simp only [step_integral _ N hN]

include hP in
theorem Bfun_antitone : Antitone (Bfun P) := by
  have hnn : ∀ p, p.Prime → ∀ t : ℝ, 0 ≤ hR P p ⌊t⌋₊ / t ^ 2 :=
    fun p hp t => div_nonneg (hR_nonneg hP hp _) (sq_nonneg t)
  intro x y hxy
  unfold Bfun
  apply sub_le_sub_left
  have hone : ∀ z : ℝ, ∀ p ∈ Nat.primesLE ⌊z⌋₊, 1 ≤ z := by
    intro z p hp
    have h1 := Nat.le_of_mem_primesLE hp
    have h2 := (Nat.prime_of_mem_primesLE hp).one_lt
    exact Nat.one_le_floor_iff z |>.1 (by omega)
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, dprod p * ∫ t in (1 : ℝ)..x, hR P p ⌊t⌋₊ / t ^ 2
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, dprod p * ∫ t in (1 : ℝ)..y, hR P p ⌊t⌋₊ / t ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hx := hone x p hp
        apply mul_le_mul_of_nonneg_left _ (dprod_nonneg p)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (step_intervalIntegrable (hR P p) le_rfl hx) (step_intervalIntegrable (hR P p) hx hxy)]
        have := intervalIntegral.integral_nonneg (μ := volume) hxy
          (fun t _ => hnn p (Nat.prime_of_mem_primesLE hp) t)
        linarith
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Nat.primesLE_mono (Nat.floor_le_floor hxy))
        intro p hp _
        exact mul_nonneg (dprod_nonneg p) (intervalIntegral.integral_nonneg (hone y p hp)
          (fun t _ => hnn p (Nat.prime_of_mem_primesLE hp) t))

include hP in
theorem tendsto_Bfun : Tendsto (Bfun P) atTop (𝓝 (Cinf P)) := by
  have hlow : Tendsto (fun x : ℝ => Bcmp P (⌊x⌋₊ + 1)) atTop (𝓝 (Cinf P)) :=
    (tendsto_Bcmp hP).comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
  have hup : Tendsto (fun x : ℝ => Bcmp P ⌊x⌋₊) atTop (𝓝 (Cinf P)) :=
    (tendsto_Bcmp hP).comp tendsto_nat_floor_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards with x
    rw [← Bfun_natCast]
    exact Bfun_antitone hP (by push_cast; exact (Nat.lt_floor_add_one x).le)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [← Bfun_natCast]
    exact Bfun_antitone hP (Nat.floor_le hx)

end Erdos301Density
