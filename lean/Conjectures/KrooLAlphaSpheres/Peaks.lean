import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Sums of peaks on the unit interval

For `0 ≤ θ, ρ ≤ 1` let `peak θ ρ = (ρ / θ) ^ θ * ((1 - ρ) / (1 - θ)) ^ (1 - θ)`. This is
`exp (-D)`, where `D` is the relative entropy of the pair `(θ, 1 - θ)` with respect to
`(ρ, 1 - ρ)`. The sums

`peakSum w c n ρ = n ^ (-1/2) * ∑ m ≤ n, w (m / n) * peak (m / n) ρ ^ (c * n)`

are bounded uniformly in `n ≥ 1` and `ρ` for bounded weights `w` (`peakSum_le`). For the weight
`w θ = max 0 (θ * (1 - θ))` they converge uniformly on `[0, 1]` to an explicit function that is
positive on `(0, 1)` (`tendstoUniformlyOn_peakSum`). The sum is written as the integral of a step
function, and the limit is found by dominated convergence.
-/

open Filter Topology MeasureTheory Set

namespace KrooLAlphaSpheres

/-- The exponential of minus the relative entropy of `(θ, 1 - θ)` with respect to `(ρ, 1 - ρ)`. -/
noncomputable def peak (θ ρ : ℝ) : ℝ := (ρ / θ) ^ θ * ((1 - ρ) / (1 - θ)) ^ (1 - θ)

lemma peak_nonneg {θ ρ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 ≤ peak θ ρ :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg hρ.1 hθ.1) _)
    (Real.rpow_nonneg (div_nonneg (sub_nonneg.2 hρ.2) (sub_nonneg.2 hθ.2)) _)

lemma mul_sqrt_div_le {θ ρ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    θ * √(ρ / θ) ≤ (θ + ρ) / 2 - (θ - ρ) ^ 2 / 8 := by
  have h1 : θ * √(ρ / θ) = √θ * √ρ := by
    rcases hθ.1.eq_or_lt with h | h
    · simp [← h]
    · have h2 : √θ ≠ 0 := (Real.sqrt_pos.2 h).ne'
      rw [Real.sqrt_div hρ.1]
      nth_rewrite 1 [← Real.mul_self_sqrt hθ.1]
      field_simp
  rw [h1]
  have hs := Real.sq_sqrt hθ.1
  have hr := Real.sq_sqrt hρ.1
  have hs0 := Real.sqrt_nonneg θ
  have hr0 := Real.sqrt_nonneg ρ
  have hs1 : √θ ≤ 1 := Real.sqrt_le_one.2 hθ.2
  have hr1 : √ρ ≤ 1 := Real.sqrt_le_one.2 hρ.2
  set s := √θ
  set r := √ρ
  rw [← hs, ← hr]
  have h3 : (s + r) ^ 2 ≤ 4 := by nlinarith
  have h4 : (s ^ 2 - r ^ 2) ^ 2 = (s - r) ^ 2 * (s + r) ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (s - r))]

/-- A form of Pinsker's inequality for two-point distributions. -/
lemma peak_le {θ ρ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    peak θ ρ ≤ Real.exp (-(θ - ρ) ^ 2 / 2) := by
  have hθ' : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hρ' : 1 - ρ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have ha := div_nonneg hρ.1 hθ.1
  have hb := div_nonneg hρ'.1 hθ'.1
  have h1 := Real.geom_mean_le_arith_mean2_weighted hθ.1 hθ'.1 (Real.sqrt_nonneg (ρ / θ))
    (Real.sqrt_nonneg ((1 - ρ) / (1 - θ))) (by ring)
  have h2 := mul_sqrt_div_le hθ hρ
  have h3 := mul_sqrt_div_le hθ' hρ'
  have h4 : √(ρ / θ) ^ θ * √((1 - ρ) / (1 - θ)) ^ (1 - θ) ≤ Real.exp (-(θ - ρ) ^ 2 / 4) := by
    refine h1.trans ?_
    have := Real.add_one_le_exp (-(θ - ρ) ^ 2 / 4)
    nlinarith
  have h5 : peak θ ρ = (√(ρ / θ) ^ θ * √((1 - ρ) / (1 - θ)) ^ (1 - θ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
      ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm θ, mul_comm (1 - θ),
      Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_mul (Real.sqrt_nonneg _)]
    simp only [Nat.cast_ofNat, Real.rpow_two, Real.sq_sqrt ha, Real.sq_sqrt hb, peak]
  rw [h5]
  refine (pow_le_pow_left₀ (by positivity) h4 2).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The term with index `m` of a sum of peaks, extended by zero to all integers. -/
noncomputable def peakTerm (w : ℝ → ℝ) (c : ℝ) (n : ℕ) (ρ : ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m ∧ m ≤ n then w (m / n) * peak (m / n) ρ ^ (c * n) else 0

/-- The normalized sum of peaks with weight `w`. -/
noncomputable def peakSum (w : ℝ → ℝ) (c : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  (√n)⁻¹ * ∑ m ∈ Finset.range (n + 1), w (m / n) * peak (m / n) ρ ^ (c * n)

lemma integral_comp_floor (n : ℕ) (F : ℤ → ℝ) (hF : ∀ m : ℤ, ¬ (0 ≤ m ∧ m ≤ n) → F m = 0) :
    ∫ y : ℝ, F ⌊y⌋ = ∑ m ∈ Finset.range (n + 1), F m := by
  have h1 : (fun y : ℝ ↦ F ⌊y⌋) = fun y ↦ ∑ m ∈ Finset.range (n + 1),
      (Ico (m : ℝ) (m + 1)).indicator (fun _ ↦ F m) y := by
    funext y
    by_cases h : 0 ≤ ⌊y⌋ ∧ ⌊y⌋ ≤ n
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h.1
      rw [Finset.sum_eq_single k]
      · rw [indicator_of_mem, hk]
        have := Int.floor_eq_iff.1 hk
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      · intro m _ hm
        refine indicator_of_notMem (fun hy ↦ hm ?_) _
        have : ⌊y⌋ = (m : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
        omega
      · intro hk'
        exact absurd (Finset.mem_range.2 (by omega)) hk'
    · rw [hF _ h]
      refine (Finset.sum_eq_zero fun m hm ↦ indicator_of_notMem (fun hy ↦ h ?_) _).symm
      have : ⌊y⌋ = (m : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
      have := Finset.mem_range.1 hm
      omega
  rw [h1, integral_finsetSum _ fun m _ ↦ ?_]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ico]
    simp
  · exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))

lemma peakSum_eq_integral (w : ℝ → ℝ) (c : ℝ) (n : ℕ) (ρ : ℝ) :
    peakSum w c n ρ = ∫ v : ℝ, peakTerm w c n ρ ⌊n * ρ + √n * v⌋ := by
  have h1 := integral_comp_floor n (peakTerm w c n ρ) fun m hm ↦ ite_eq_right hm
  have h2 : ∑ m ∈ Finset.range (n + 1), peakTerm w c n ρ m =
      ∑ m ∈ Finset.range (n + 1), w (m / n) * peak (m / n) ρ ^ (c * n) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have := Finset.mem_range.1 hm
    rw [peakTerm, ite_eq_left ⟨by omega, by omega⟩]
    simp
  rw [peakSum, ← h2, ← h1,
    ← integral_add_left_eq_self (fun y : ℝ ↦ peakTerm w c n ρ ⌊y⌋) ((n : ℝ) * ρ),
    Measure.integral_comp_mul_left (fun y : ℝ ↦ peakTerm w c n ρ ⌊n * ρ + y⌋) √n]
  simp [abs_of_nonneg]

lemma floor_sub_bounds {n : ℕ} (hn : 0 < n) (ρ v : ℝ) :
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧
      ((⌊n * ρ + √n * v⌋ : ℤ) : ℝ) / n - ρ = v / √n - f / n := by
  refine ⟨Int.fract (n * ρ + √n * v), Int.fract_nonneg _, (Int.fract_lt_one _).le, ?_⟩
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < √n := Real.sqrt_pos.2 h0
  have h2 := Int.self_sub_fract (n * ρ + √n * v)
  rw [← h2]
  have h3 : v / √n = √n * v / n := by
    nth_rewrite 3 [← Real.mul_self_sqrt h0.le]
    field_simp
  rw [h3]
  field_simp
  ring

/-- The dominating function: every term is at most a fixed Gaussian. -/
lemma abs_peakTerm_le {w : ℝ → ℝ} {W c : ℝ} (hc : 0 < c) (hw : ∀ θ, |w θ| ≤ W) {n : ℕ}
    (hn : 0 < n) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    |peakTerm w c n ρ ⌊n * ρ + √n * v⌋| ≤ W * (Real.exp (c / 2) * Real.exp (-(c / 4) * v ^ 2)) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  rw [peakTerm]
  split_ifs with h
  swap
  · rw [abs_zero]; positivity
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨f, hf0, hf1, hf⟩ := floor_sub_bounds hn ρ v
  set m := ⌊n * ρ + √n * v⌋
  have hθ : (m : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by exact_mod_cast h.1) h0.le, (div_le_one h0).2 (by exact_mod_cast h.2)⟩
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (peak_nonneg hθ hρ) _)]
  refine mul_le_mul (hw _) ?_ (Real.rpow_nonneg (peak_nonneg hθ hρ) _) hW
  refine (Real.rpow_le_rpow (peak_nonneg hθ hρ) (peak_le hθ hρ) (by positivity)).trans ?_
  rw [← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [hf]
  have h1 : (0 : ℝ) < √n := Real.sqrt_pos.2 h0
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt h0.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have h2 : (v / √n - f / n) ^ 2 * n = (v - f / √n) ^ 2 := by
    nth_rewrite 2 3 [← hsq]
    field_simp
  have h3 : (f / √n) ^ 2 ≤ 1 := by
    have : f / √n ≤ 1 := (div_le_one h1).2 (hf1.trans hs1)
    have : 0 ≤ f / √n := by positivity
    nlinarith
  have h4 : v ^ 2 ≤ 2 * (v - f / √n) ^ 2 + 2 := by
    nlinarith [sq_nonneg (v - 2 * (f / √n))]
  calc -(v / √n - f / n) ^ 2 / 2 * (c * n)
      = -(c / 2) * ((v / √n - f / n) ^ 2 * n) := by ring
    _ = -(c / 2) * (v - f / √n) ^ 2 := by rw [h2]
    _ ≤ c / 2 + -(c / 4) * v ^ 2 := by nlinarith

lemma integrable_dominating {c : ℝ} (hc : 0 < c) (W : ℝ) :
    Integrable fun v : ℝ ↦ W * (Real.exp (c / 2) * Real.exp (-(c / 4) * v ^ 2)) :=
  ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _

/-- Sums of peaks with a bounded weight are bounded, uniformly in `n` and `ρ`. -/
lemma peakSum_le {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → ∀ ρ ∈ Icc (0 : ℝ) 1, peakSum (fun _ ↦ 1) c n ρ ≤ C := by
  refine ⟨(∫ v : ℝ, 1 * (Real.exp (c / 2) * Real.exp (-(c / 4) * v ^ 2))) + 1, ?_, ?_⟩
  · have : 0 ≤ ∫ v : ℝ, 1 * (Real.exp (c / 2) * Real.exp (-(c / 4) * v ^ 2)) :=
      integral_nonneg fun v ↦ by dsimp only [Pi.zero_apply]; positivity
    linarith
  · intro n hn ρ hρ
    rw [peakSum_eq_integral]
    have h1 := norm_integral_le_of_norm_le
      (f := fun v : ℝ ↦ peakTerm (fun _ ↦ 1) c n ρ ⌊n * ρ + √n * v⌋)
      (integrable_dominating hc 1) (ae_of_all volume fun v ↦
        abs_peakTerm_le (w := fun _ ↦ 1) (W := 1) hc (fun _ ↦ by simp) hn hρ v)
    exact ((le_abs_self _).trans h1).trans (le_add_of_nonneg_right zero_le_one)

/-! ## The local limit -/

/-- The remainder in the expansion of `(1 + s) * log (1 + s)` at `0`. -/
noncomputable def entropyRemainder (s : ℝ) : ℝ := (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2

lemma abs_entropyRemainder_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |entropyRemainder s| ≤ 4 * |s| ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h1
  norm_num at h1
  have h2 : |s| ^ 3 / (1 - |s|) ≤ 2 * |s| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg s) 3]
  have h3 := h1.trans h2
  set E := -s + s ^ 2 / 2 + Real.log (1 + s) with hE
  have h4 : entropyRemainder s = -(s ^ 3 / 2) + (1 + s) * E := by
    rw [entropyRemainder, hE]; ring
  have h5 : |1 + s| ≤ 3 / 2 := by
    have := abs_add_le 1 s
    rw [abs_one] at this
    linarith
  rw [h4]
  calc _ ≤ |-(s ^ 3 / 2)| + |(1 + s) * E| := abs_add_le _ _
    _ = |s| ^ 3 / 2 + |1 + s| * |E| := by
      rw [abs_neg, abs_div, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |s| ^ 3 / 2 + 3 / 2 * (2 * |s| ^ 3) := by gcongr
    _ ≤ _ := by linarith [pow_nonneg (abs_nonneg s) 3]

lemma log_peak {θ ρ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Real.log (peak θ ρ) = -((θ - ρ) ^ 2 * (1 / (2 * (ρ * (1 - ρ))))) -
      ρ * entropyRemainder ((θ - ρ) / ρ) -
      (1 - ρ) * entropyRemainder (-(θ - ρ) / (1 - ρ)) := by
  have h1 : 0 < 1 - θ := sub_pos.2 hθ.2
  have h2 : 0 < 1 - ρ := sub_pos.2 hρ.2
  have h3 := hθ.1
  have h4 := hρ.1
  have e1 : 1 + (θ - ρ) / ρ = θ / ρ := by field_simp; ring
  have e2 : 1 + -(θ - ρ) / (1 - ρ) = (1 - θ) / (1 - ρ) := by field_simp; ring
  rw [peak, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), entropyRemainder, entropyRemainder, e1, e2,
    Real.log_div h4.ne' h3.ne', Real.log_div h2.ne' h1.ne', Real.log_div h3.ne' h4.ne',
    Real.log_div h1.ne' h2.ne']
  field_simp
  ring

/-- If `n * u ^ 2` converges and `u` tends to zero, then `n` times the remainder at `u / a` tends
to zero, for `a` with a positive limit. -/
lemma tendsto_mul_entropyRemainder {ι : Type*} {l : Filter ι} {N u a : ι → ℝ} {V a₀ : ℝ}
    (hN : ∀ i, 0 ≤ N i) (hu : Tendsto u l (𝓝 0)) (hNu : Tendsto (fun i ↦ N i * u i ^ 2) l (𝓝 V))
    (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 0 < a₀) :
    Tendsto (fun i ↦ N i * (a i * entropyRemainder (u i / a i))) l (𝓝 0) := by
  have h1 : Tendsto (fun i ↦ u i / a i) l (𝓝 0) := by
    have := hu.div ha ha₀.ne'
    rwa [zero_div] at this
  have h2 : Tendsto (fun i ↦ |a i| * (4 * ((N i * u i ^ 2) * (|u i / a i| * ((a i)⁻¹) ^ 2)))) l
      (𝓝 0) := by
    have := (ha.abs).mul ((hNu.mul (h1.abs.mul ((ha.inv₀ ha₀.ne').pow 2))).const_mul 4)
    simpa using this
  refine squeeze_zero_norm' ?_ h2
  have h3 : ∀ᶠ i in l, |u i / a i| ≤ 1 / 2 :=
    h1.abs.eventually_le_const (by rw [abs_zero]; norm_num)
  filter_upwards [h3] with i hi
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hN i)]
  calc N i * (|a i| * |entropyRemainder (u i / a i)|)
      ≤ N i * (|a i| * (4 * |u i / a i| ^ 3)) := by
        have := abs_entropyRemainder_le hi
        have := hN i
        gcongr
    _ = _ := by
        have : |u i / a i| ^ 3 = |u i / a i| * (u i ^ 2 * (a i)⁻¹ ^ 2) := by
          rw [pow_succ', sq_abs, div_eq_mul_inv, mul_pow]
        rw [this]; ring

/-- The weight `θ (1 - θ)`, cut off at zero. -/
noncomputable def bump (θ : ℝ) : ℝ := max 0 (θ * (1 - θ))

lemma continuous_bump : Continuous bump := by unfold bump; fun_prop

lemma bump_nonneg (θ : ℝ) : 0 ≤ bump θ := le_max_left _ _

lemma bump_le_one (θ : ℝ) : bump θ ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (θ - 1 / 2)])

lemma abs_bump_le (θ : ℝ) : |bump θ| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg θ)]; exact bump_le_one θ

lemma bump_le_self {θ : ℝ} (hθ : 0 ≤ θ) : bump θ ≤ θ :=
  max_le hθ (by nlinarith)

lemma bump_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : 0 < bump θ :=
  lt_max_of_lt_right (mul_pos hθ.1 (sub_pos.2 hθ.2))

/-- The limit of the sums of peaks with weight `bump`. -/
noncomputable def peakLimit (c ρ : ℝ) : ℝ := bump ρ * √(Real.pi / (c / (2 * (ρ * (1 - ρ)))))

lemma peakLimit_pos {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < peakLimit c ρ := by
  have := hρ.1
  have : 0 < 1 - ρ := sub_pos.2 hρ.2
  exact mul_pos (bump_pos hρ) (Real.sqrt_pos.2 (by positivity))

lemma continuous_peakLimit (c : ℝ) : Continuous (peakLimit c) := by
  have : peakLimit c = fun ρ ↦ bump ρ * √(Real.pi * (2 * (ρ * (1 - ρ))) / c) := by
    funext ρ; rw [peakLimit, div_div_eq_mul_div]
  rw [this]
  exact continuous_bump.mul (by fun_prop)

lemma tendsto_peakTerm {c : ℝ} (hc : 0 < c) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    Tendsto (fun q : ℕ × ℝ ↦ peakTerm bump c q.1 q.2 ⌊q.1 * q.2 + √q.1 * v⌋)
      (atTop ×ˢ 𝓝[Icc 0 1] ρ)
      (𝓝 (bump ρ * Real.exp (-(c / (2 * (ρ * (1 - ρ)))) * v ^ 2))) := by
  set l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[Icc 0 1] ρ with hl
  set θ : ℕ × ℝ → ℝ := fun q ↦ ((⌊q.1 * q.2 + √q.1 * v⌋ : ℤ) : ℝ) / q.1 with hθ
  set N : ℕ × ℝ → ℝ := fun q ↦ (q.1 : ℝ) with hN
  have hr : Tendsto (fun q : ℕ × ℝ ↦ q.2) l (𝓝 ρ) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hmem : ∀ᶠ q : ℕ × ℝ in l, q.2 ∈ Icc (0 : ℝ) 1 := tendsto_snd.eventually self_mem_nhdsWithin
  have hpos : ∀ᶠ q : ℕ × ℝ in l, 0 < q.1 := tendsto_fst.eventually (eventually_gt_atTop 0)
  have hNt : Tendsto N l atTop := tendsto_natCast_atTop_atTop.comp tendsto_fst
  have hsN : Tendsto (fun q ↦ (√(N q))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNt)
  have hfr : Tendsto (fun q ↦ √(N q) * (θ q - q.2)) l (𝓝 v) := by
    have h1 : ∀ᶠ q : ℕ × ℝ in l, |√(N q) * (θ q - q.2) - v| ≤ (√(N q))⁻¹ := by
      filter_upwards [hpos] with q hq
      obtain ⟨f, hf0, hf1, hf⟩ := floor_sub_bounds hq q.2 v
      have h0 : (0 : ℝ) < q.1 := by exact_mod_cast hq
      have h1 : (0 : ℝ) < √(q.1 : ℝ) := Real.sqrt_pos.2 h0
      have h2 : √(q.1 : ℝ) * (v / √q.1 - f / q.1) - v = -(f * (√q.1)⁻¹) := by
        nth_rewrite 3 [← Real.mul_self_sqrt h0.le]
        field_simp
        ring
      simp only [hθ, hN]
      rw [hf, h2, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) hf1
    have h2 := squeeze_zero_norm' (f := fun q ↦ √(N q) * (θ q - q.2) - v) h1 hsN
    simpa using h2.add_const v
  have hu : Tendsto (fun q ↦ θ q - q.2) l (𝓝 0) := by
    have h1 := hsN.mul hfr
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with q hq
    have h0 : (0 : ℝ) < √(N q) := Real.sqrt_pos.2 (by simpa [hN] using hq)
    field_simp
  have hNu : Tendsto (fun q ↦ N q * (θ q - q.2) ^ 2) l (𝓝 (v ^ 2)) := by
    refine (hfr.pow 2).congr fun q ↦ ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hθt : Tendsto θ l (𝓝 ρ) := by simpa using hu.add hr
  have hb : Tendsto (fun q ↦ bump (θ q)) l (𝓝 (bump ρ)) := (continuous_bump.tendsto ρ).comp hθt
  by_cases hρ' : ρ ∈ Ioo (0 : ℝ) 1
  swap
  · -- at the end points the weight vanishes
    have hz : bump ρ = 0 := by
      have : ρ = 0 ∨ ρ = 1 := by
        by_contra hcon
        push Not at hcon
        exact hρ' ⟨lt_of_le_of_ne hρ.1 (Ne.symm hcon.1), lt_of_le_of_ne hρ.2 hcon.2⟩
      rcases this with h | h <;> simp [h, bump]
    rw [hz, zero_mul]
    rw [hz] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hmem, hpos] with q hq hq0
    rw [Real.norm_eq_abs, peakTerm]
    split_ifs with h
    · have h0 : (0 : ℝ) < q.1 := by exact_mod_cast hq0
      have hθq : θ q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by exact_mod_cast h.1) h0.le, (div_le_one h0).2 (by exact_mod_cast h.2)⟩
      have hp : peak (θ q) q.2 ≤ 1 := (peak_le hθq hq).trans
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (θ q - q.2)]))
      change |bump (θ q) * peak (θ q) q.2 ^ (c * q.1)| ≤ _
      rw [abs_of_nonneg (mul_nonneg (bump_nonneg _) (Real.rpow_nonneg (peak_nonneg hθq hq) _))]
      exact mul_le_of_le_one_right (bump_nonneg _)
        (Real.rpow_le_one (peak_nonneg hθq hq) hp (by positivity))
    · rw [abs_zero]; exact bump_nonneg _
  · have hρ1 : 0 < 1 - ρ := sub_pos.2 hρ'.2
    have hr1 : Tendsto (fun q : ℕ × ℝ ↦ 1 - q.2) l (𝓝 (1 - ρ)) := hr.const_sub 1
    have hN0 : ∀ q, 0 ≤ N q := fun q ↦ Nat.cast_nonneg q.1
    have hu' : Tendsto (fun q ↦ -(θ q - q.2)) l (𝓝 0) := by simpa only [neg_zero] using hu.neg
    have hNu' : Tendsto (fun q ↦ N q * (-(θ q - q.2)) ^ 2) l (𝓝 (v ^ 2)) :=
      hNu.congr fun q ↦ by rw [neg_sq]
    have h1 := tendsto_mul_entropyRemainder hN0 hu hNu hr hρ'.1
    have h2 := tendsto_mul_entropyRemainder hN0 hu' hNu' hr1 hρ1
    have h3 : Tendsto (fun q : ℕ × ℝ ↦ 1 / (2 * (q.2 * (1 - q.2)))) l
        (𝓝 (1 / (2 * (ρ * (1 - ρ))))) :=
      tendsto_const_nhds.div ((hr.mul hr1).const_mul 2) (by have := hρ'.1; positivity)
    have h4 : Tendsto (fun q ↦ N q * Real.log (peak (θ q) q.2)) l
        (𝓝 (-(v ^ 2 * (1 / (2 * (ρ * (1 - ρ))))) - 0 - 0)) := by
      refine (((hNu.mul h3).neg.sub h1).sub h2).congr' ?_
      filter_upwards [hθt.eventually (isOpen_Ioo.mem_nhds hρ'),
        hr.eventually (isOpen_Ioo.mem_nhds hρ')] with q hq1 hq2
      rw [log_peak hq1 hq2]
      ring
    have h5 := hb.mul ((Real.continuous_exp.tendsto _).comp (h4.const_mul c))
    have h6 : c * (-(v ^ 2 * (1 / (2 * (ρ * (1 - ρ))))) - 0 - 0) =
        -(c / (2 * (ρ * (1 - ρ)))) * v ^ 2 := by ring
    rw [h6] at h5
    refine h5.congr' ?_
    filter_upwards [hθt.eventually (isOpen_Ioo.mem_nhds hρ'),
      hr.eventually (isOpen_Ioo.mem_nhds hρ'), hpos] with q hq1 hq2 hq0
    have h0 : (0 : ℝ) < q.1 := by exact_mod_cast hq0
    have hin : 0 ≤ ⌊q.1 * q.2 + √q.1 * v⌋ ∧ ⌊q.1 * q.2 + √q.1 * v⌋ ≤ q.1 := by
      have e1 := (div_pos_iff_of_pos_right h0).1 hq1.1
      have e2 := (div_lt_one h0).1 hq1.2
      exact ⟨by exact_mod_cast e1.le, by exact_mod_cast e2.le⟩
    rw [peakTerm, ite_eq_left hin]
    have hp : 0 < peak (θ q) q.2 := by
      have := hq1.1; have := hq2.1
      have : 0 < 1 - θ q := sub_pos.2 hq1.2
      have : 0 < 1 - q.2 := sub_pos.2 hq2.2
      unfold peak; positivity
    change _ = bump (θ q) * peak (θ q) q.2 ^ (c * q.1)
    rw [Real.rpow_def_of_pos hp]
    simp only [Function.comp_apply, hN]
    congr 2
    ring

/-- The sums of peaks with weight `bump` converge uniformly on `[0, 1]`. -/
theorem tendstoUniformlyOn_peakSum {c : ℝ} (hc : 0 < c) :
    TendstoUniformlyOn (peakSum bump c) (peakLimit c) atTop (Icc 0 1) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_filter]
  intro ρ hρ
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  have hL : Tendsto (fun q : ℕ × ℝ ↦ peakLimit c q.2) (atTop ×ˢ 𝓝[Icc 0 1] ρ)
      (𝓝 (peakLimit c ρ)) :=
    ((continuous_peakLimit c).tendsto ρ).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hpos : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝[Icc 0 1] ρ, 0 < q.1 :=
    tendsto_fst.eventually (eventually_gt_atTop 0)
  have hmem : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝[Icc 0 1] ρ, q.2 ∈ Icc (0 : ℝ) 1 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have hK : Tendsto (fun q : ℕ × ℝ ↦ peakSum bump c q.1 q.2) (atTop ×ˢ 𝓝[Icc 0 1] ρ)
      (𝓝 (peakLimit c ρ)) := by
    have h1 := tendsto_integral_filter_of_dominated_convergence
      (F := fun (q : ℕ × ℝ) (v : ℝ) ↦ peakTerm bump c q.1 q.2 ⌊q.1 * q.2 + √q.1 * v⌋)
      (l := atTop ×ˢ 𝓝[Icc 0 1] ρ) (μ := volume) _
      (Eventually.of_forall fun q ↦ ((measurable_from_top (f := peakTerm bump c q.1 q.2)).comp
        ((Int.measurable_floor (R := ℝ)).comp (by fun_prop))).aestronglyMeasurable)
      (by
        filter_upwards [hpos, hmem] with q hq hq'
        exact ae_of_all _ fun v ↦ abs_peakTerm_le hc abs_bump_le hq hq' v)
      (integrable_dominating hc 1) (ae_of_all _ fun v ↦ tendsto_peakTerm hc hρ v)
    rw [integral_const_mul, integral_gaussian] at h1
    refine h1.congr' ?_
    exact Eventually.of_forall fun q ↦ (peakSum_eq_integral _ _ _ _).symm
  exact (hL.prodMk_nhds hK).mono_right (nhds_le_uniformity _)

end KrooLAlphaSpheres
