import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# A discrete approximation to the positive stable Laplace transform

For each of n independent draws use the uniform grid (1/n, ..., n).
Counting grid points below a threshold gives a truncated floor function.
Integrating that count against the exponential density recovers the gamma
factor, without any assumption about the existence of a Poisson process.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace Conjectures.FerreiraSimonStochastic

def jump (a u : ℝ) (n i : ℕ) : ℝ :=
  (u * n / ((i : ℝ) + 1)) ^ a⁻¹

private def count (n : ℕ) (x : ℝ) : ℝ :=
  ((min (n ^ 2) ⌊x * n⌋₊ : ℕ) : ℝ) / n

private theorem count_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    count n x ∈ Icc 0 x := by
  constructor
  · unfold count
    positivity
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [count] using hx
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

private theorem count_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => count n x) atTop (𝓝 x) := by
  refine ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  have h : ⌊x * (n : ℝ)⌋₊ ≤ n ^ 2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow, sq]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hn (by positivity))
  simp [count, min_eq_right h]

private theorem gamma_limit {a c : ℝ} (ha : a < 1) (hc : 0 ≤ c) :
    Tendsto (fun n => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * count n (c * t ^ (-a)))
      atTop (𝓝 (c * Real.Gamma (1 - a))) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * (c * t ^ (-a))
  have he : g = fun t => c * (Real.exp (-t) * t ^ (1 - a - 1)) := by
    ext t
    rw [show 1 - a - 1 = -a by ring]
    unfold g
    ring
  have hi : IntegrableOn g (Ioi 0) := by
    rw [he]
    exact (Real.GammaIntegral_convergent (sub_pos.mpr ha)).const_mul c
  have hG : c * Real.Gamma (1 - a) = ∫ t in Ioi (0 : ℝ), g t := by
    rw [he, integral_const_mul, Real.Gamma_eq_integral (sub_pos.mpr ha)]
  rw [hG]
  refine tendsto_integral_of_dominated_convergence g ?_ hi ?_ ?_
  · intro n
    have hm : Measurable (fun k : ℕ => ((min (n ^ 2) k : ℕ) : ℝ) / n) :=
      measurable_of_countable _
    have hf : Measurable (Nat.floor : ℝ → ℕ) := (show Monotone (Nat.floor : ℝ → ℕ)
      from fun _ _ h => Nat.floor_mono h).measurable
    exact ((show Measurable (fun t : ℝ => Real.exp (-t)) by fun_prop).mul
      (hm.comp (hf.comp (show Measurable (fun t : ℝ => c * t ^ (-a) * n) by fun_prop)))).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h := count_bounds n (by positivity : 0 ≤ c * t ^ (-a))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h.1)]
    exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact (count_limit (by positivity : 0 ≤ c * t ^ (-a))).const_mul _

private theorem jump_iff {a u t : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (n i j : ℕ) :
    t ≤ j * jump a u n i ↔ i < ⌊u * (j : ℝ) ^ a * t ^ (-a) * n⌋₊ := by
  change _ ↔ i + 1 ≤ _
  rw [Nat.le_floor_iff (by positivity), Nat.cast_add, Nat.cast_one,
      ← Real.rpow_le_rpow_iff ht.le (by unfold jump; positivity) ha,
      Real.mul_rpow (by positivity) (by unfold jump; positivity), jump,
      Real.rpow_inv_rpow (by positivity) ha.ne', Real.rpow_neg ht.le]
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have ht0 : 0 < t ^ a := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hi, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ ht0]
  ring_nf

private theorem count_eq {a u t : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (n j : ℕ) :
    Real.exp (-t) * count n (u * (j : ℝ) ^ a * t ^ (-a)) =
    (∑ i ∈ Finset.range (n ^ 2), (Ioc 0 (j * jump a u n i)).indicator
        (fun s => Real.exp (-s)) t) / n := by
  let k := ⌊u * (j : ℝ) ^ a * t ^ (-a) * n⌋₊
  have h : (Finset.range (n ^ 2)).filter (fun i => i < k) =
      Finset.range (min (n ^ 2) k) := by ext; simp [lt_min_iff]
  change Real.exp (-t) * (((min (n ^ 2) k : ℕ) : ℝ) / n) = _
  rw [← mul_div_assoc]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range (n ^ 2), Real.exp (-t) * (if i < k then 1 else 0) := by
      rw [← Finset.mul_sum, Finset.sum_boole, h, Finset.card_range]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, ht, jump_iff ha hu ht, k]

private theorem integral_atom {z : ℝ} (hz : 0 ≤ z) :
    (∫ t in Ioi (0 : ℝ), (Ioc 0 z).indicator (fun s => Real.exp (-s)) t) =
      1 - Real.exp (-z) := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hz, ← intervalIntegral.integral_Ioi_sub_Ioi
        (integrableOn_exp_neg_Ioi 0) hz, integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi]

def atom (a u : ℝ) (n i : ℕ) : ℝ := Real.exp (-(jump a u n i))

def gridMoment (a u : ℝ) (n j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n ^ 2), (atom a u n i) ^ j) / (n : ℝ)^2

private theorem moment_eq {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    n * (gridMoment a u n j - 1) =
      -(∫ t in Ioi (0 : ℝ), Real.exp (-t) * count n (u * (j : ℝ) ^ a * t ^ (-a))) := by
  have he : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * count n (u * (j : ℝ) ^ a * t ^ (-a))) =
      ∫ t in Ioi (0 : ℝ), (∑ i ∈ Finset.range (n ^ 2),
        (Ioc 0 (j * jump a u n i)).indicator (fun s => Real.exp (-s)) t) / n := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun _ ht => count_eq ha hu ht n j
  rw [he, integral_div, integral_finsetSum]
  · have h (i : ℕ) : (∫ t in Ioi (0 : ℝ),
          (Ioc 0 (j * jump a u n i)).indicator (fun s => Real.exp (-s)) t) =
          1 - (atom a u n i) ^ j := by
      rw [integral_atom (by unfold jump; positivity), atom, ← Real.exp_nat_mul, mul_neg]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, mul_one, gridMoment]
    field_simp
    ring
  · intro i _
    exact (integrableOn_exp_neg_Ioi 0).integrable.indicator measurableSet_Ioc

/-- Convergence of every power moment of the product of n independent draws. -/
theorem grid_limit {a u : ℝ} (ha : 0 < a) (ha' : a < 1) (hu : 0 < u) (j : ℕ) :
    Tendsto (fun n => gridMoment a u n j ^ n) atTop
      (𝓝 (Real.exp (-(u * (j : ℝ) ^ a * Real.Gamma (1 - a))))) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (gridMoment a u n j - 1)) atTop
      (𝓝 (-(u * (j : ℝ) ^ a * Real.Gamma (1 - a)))) := by
    refine (gamma_limit ha' (by positivity : 0 ≤ u * (j : ℝ) ^ a)).neg.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (moment_eq ha hu hn j).symm
  simpa only [add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => gridMoment a u n j - 1) h

end Conjectures.FerreiraSimonStochastic
