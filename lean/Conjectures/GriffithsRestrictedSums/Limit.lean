import Conjectures.GriffithsRestrictedSums.Binomial
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The limiting fraction of distinct sums

`G₀ a = ∫₀¹ exp (-a t) dt` is the limiting expectation of the reciprocal multiplicity at density
`a`. Averaging over the binomial profile gives `GG x`, an average over a normal variable.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology MeasureTheory ProbabilityTheory

/-! ### The function `G₀` -/

/-- The mean of `exp (-a t)` over the unit interval. -/
noncomputable def G₀ (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-(a * t))

/-- Tail of the exponential series. -/
noncomputable def tl (L : ℝ) (n : ℕ) : ℝ := Real.exp L - ∑ m ∈ range n, L ^ m / m.factorial

lemma hasSum_exp (L : ℝ) : HasSum (fun m : ℕ => L ^ m / m.factorial) (Real.exp L) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L

lemma tendsto_tl (L : ℝ) : Tendsto (tl L) atTop (𝓝 0) := by
  have := (hasSum_exp L).tendsto_sum_nat.const_sub (Real.exp L)
  rwa [sub_self] at this

lemma tl_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : tl a n ≤ tl b n := by
  have h := sum_le_hasSum (range n) (fun m _ => by
    exact sub_nonneg.2 (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab m) (by positivity)))
    ((hasSum_exp b).sub (hasSum_exp a))
  rw [sum_sub_distrib] at h
  unfold tl; linarith

lemma term_le_tl {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : a ^ n / n.factorial ≤ tl a n := by
  have h := sum_le_hasSum (range (n + 1)) (fun m _ => by positivity) (hasSum_exp a)
  rw [sum_range_succ] at h
  unfold tl; linarith

lemma exp_neg_sub_le {s L : ℝ} (hs : 0 ≤ s) (hL : s ≤ L) (n : ℕ) :
    |Real.exp (-s) - ∑ m ∈ range n, (-s) ^ m / m.factorial| ≤ tl L n := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum ((-s : ℝ) : ℂ) n
  have h1 : Complex.exp ((-s : ℝ) : ℂ) - ∑ m ∈ range n, ((-s : ℝ) : ℂ) ^ m / m.factorial =
      ((Real.exp (-s) - ∑ m ∈ range n, (-s) ^ m / m.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hs] at h
  exact h.trans (tl_mono hs hL n)

lemma G₀_series {a L : ℝ} (ha : 0 ≤ a) (hL : a ≤ L) (n : ℕ) :
    |G₀ a - ∑ r ∈ range n, (-1) ^ r * a ^ r / (r + 1).factorial| ≤ tl L n := by
  have h1 : ∑ r ∈ range n, (-1) ^ r * a ^ r / (r + 1).factorial =
      ∫ t in (0 : ℝ)..1, ∑ r ∈ range n, (-(a * t)) ^ r / r.factorial := by
    rw [intervalIntegral.integral_finsetSum fun r _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine sum_congr rfl fun r _ => ?_
    have : ∀ t : ℝ, (-(a * t)) ^ r / r.factorial = ((-1) ^ r * a ^ r / r.factorial) * t ^ r := by
      intro t; rw [neg_pow, mul_pow]; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    have : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    push_cast
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    field_simp
  rw [h1, G₀, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => Real.exp (-(a * t)) - ∑ r ∈ range n, (-(a * t)) ^ r / r.factorial)
    (C := tl L n) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact exp_neg_sub_le (mul_nonneg ha ht.1.le)
        ((mul_le_of_le_one_right ha ht.2).trans hL) n)
  simpa using h2

lemma G₀_nonneg (a : ℝ) : 0 ≤ G₀ a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le

lemma G₀_le_one {a : ℝ} (ha : 0 ≤ a) : G₀ a ≤ 1 := by
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => Real.exp (-(a * t))) (C := 1) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      have := mul_nonneg ha ht.1.le
      linarith)
  have h3 := (le_abs_self _).trans h2
  simpa [G₀] using h3

lemma abs_exp_neg_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (by linarith)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 := Real.add_one_le_exp (a - b)
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-a) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h5 := Real.exp_pos (-a)
  rw [h3]
  nlinarith

lemma G₀_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |G₀ a - G₀ b| ≤ |a - b| := by
  unfold G₀
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => Real.exp (-(a * t)) - Real.exp (-(b * t))) (C := |a - b|) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      refine (abs_exp_neg_sub (mul_nonneg ha ht.1.le) (mul_nonneg hb ht.1.le)).trans ?_
      rw [← sub_mul, abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2)
  simpa using h2

/-! ### Weak convergence of the binomial law -/

/-- The law of the normalized symmetric binomial variable. -/
noncomputable def bin (m : ℕ) : Measure ℝ :=
  ∑ u ∈ range (m + 1), ENNReal.ofReal (m.choose u / 2 ^ m) •
    Measure.dirac ((√m)⁻¹ * (2 * u - m))

lemma integral_bin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℕ) (f : ℝ → E) : ∫ z, f z ∂(bin m) =
      ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) • f ((√m)⁻¹ * (2 * u - m)) := by
  unfold bin
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun u _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]
  · intro u _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

instance (m : ℕ) : IsProbabilityMeasure (bin m) := by
  constructor
  unfold bin
  rw [Measure.finsetSum_apply _ _ _]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← sum_div, sum_choose_real,
    div_self (by positivity), ENNReal.ofReal_one]

/-- The symmetric law on two points. -/
noncomputable def rad : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac 1 +
  ENNReal.ofReal (1 / 2) • Measure.dirac (-1)

lemma integral_rad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) : ∫ z, f z ∂rad = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f (-1) := by
  unfold rad
  rw [integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]

instance : IsProbabilityMeasure rad := by
  constructor
  unfold rad
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma charFun_bin (m : ℕ) (t : ℝ) : charFun (bin m) t = charFun rad ((√m)⁻¹ * t) ^ m := by
  rw [charFun_apply_real, charFun_apply_real, integral_bin, integral_rad, ← smul_add, smul_pow,
    add_pow, smul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hu : u ≤ m := by simpa [Nat.lt_succ_iff] using hu
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  simp only [Complex.real_smul]
  push_cast [Nat.cast_sub hu]
  have : Complex.exp (t * ((√m : ℂ)⁻¹ * (2 * u - m)) * Complex.I) =
      Complex.exp (u * ((√m : ℂ)⁻¹ * t * 1 * Complex.I) +
        (m - u) * ((√m : ℂ)⁻¹ * t * -1 * Complex.I)) := by congr 1; ring
  rw [this, one_div, inv_pow]
  ring

lemma tendsto_bin (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m : ℕ => ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) *
      f ((√m)⁻¹ * (2 * u - m))) atTop (𝓝 (∫ z, f z ∂(gaussianReal 0 1))) := by
  let ν : ℕ → ProbabilityMeasure ℝ := fun m => ⟨bin m, inferInstance⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have h : Tendsto ν atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have h1 := tendsto_charFun_inv_sqrt_mul_pow (P := rad) (X := id) aemeasurable_id
      (by simp [integral_rad]) (by simp [integral_rad]; norm_num) t
    rw [Measure.map_id] at h1
    simp only [ν, ν₀, ProbabilityMeasure.coe_mk, charFun_bin, charFun_gaussianReal]
    convert h1 using 2
    simp [neg_div]
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f
  simpa only [ν, ν₀, ProbabilityMeasure.coe_mk, integral_bin, smul_eq_mul] using h2

/-! ### The profile -/

/-- The limiting profile. -/
noncomputable def Wz (z : ℝ) : ℝ := √(2 / Real.pi) * Real.exp (-(z ^ 2 / 2))

lemma Wz_pos (z : ℝ) : 0 < Wz z := by unfold Wz; positivity

/-- The limiting expected fraction of distinct sums. -/
noncomputable def GG (x : ℝ) : ℝ := ∫ z, G₀ (x * Wz z) ∂(gaussianReal 0 1)

/-- The average of `G₀` over the binomial profile. -/
noncomputable def Gm (m : ℕ) (x : ℝ) : ℝ :=
  ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) * G₀ (x * wm m u)

lemma sum_weights (m : ℕ) : ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) = 1 := by
  rw [← sum_div, sum_choose_real, div_self (by positivity)]

lemma G₀_comp_continuous {x : ℝ} (hx : 0 ≤ x) : Continuous fun z => G₀ (x * Wz z) := by
  have hW : Continuous Wz := by unfold Wz; fun_prop
  rw [continuous_iff_continuousAt]
  intro z
  have h1 : Tendsto (fun y => |x * Wz y - x * Wz z|) (𝓝 z) (𝓝 0) := by
    have : Continuous fun y => |x * Wz y - x * Wz z| := by fun_prop
    simpa using this.tendsto z
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h1)
  exact G₀_lip (mul_nonneg hx (Wz_pos y).le) (mul_nonneg hx (Wz_pos z).le)

lemma tendsto_Gm {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun m => Gm m x) atTop (𝓝 (GG x)) := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => G₀ (x * Wz z)) (G₀_comp_continuous hx) 1 fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (G₀_nonneg _)]
      exact G₀_le_one (mul_nonneg hx (Wz_pos z).le)
  have h1 : Tendsto (fun m : ℕ => ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) *
      G₀ (x * Wz ((√m)⁻¹ * (2 * u - m)))) atTop (𝓝 (GG x)) := tendsto_bin f
  suffices h : Tendsto (fun m : ℕ => Gm m x - ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) *
      G₀ (x * Wz ((√m)⁻¹ * (2 * u - m)))) atTop (𝓝 0) by
    have := h.add h1
    rw [zero_add] at this
    exact this.congr fun m => by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B, hB1, hB2⟩ : ∃ B : ℝ, 1 ≤ B ∧ 1 / B ^ 2 < ε / 2 := by
    refine ⟨2 / ε + 1, by have : 0 < 2 / ε := by positivity
                          linarith, ?_⟩
    have h3 : 0 < 2 / ε := by positivity
    rw [div_lt_iff₀ (by positivity)]
    have h4 : ε / 2 * (2 / ε) = 1 := by field_simp
    nlinarith
  have hε' : 0 < ε / (4 * (x + 1)) := by positivity
  filter_upwards [local_limit hB1 hε', eventually_ge_atTop 1] with m hm hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hs2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have hz : ∀ u : ℕ, Wz ((√m)⁻¹ * (2 * u - m)) =
      √(2 / Real.pi) * Real.exp (-((2 * u - m : ℝ) ^ 2 / (2 * m))) := by
    intro u
    unfold Wz
    congr 3
    rw [mul_pow, inv_pow, hs2]; field_simp
  rw [Real.dist_eq, sub_zero]
  unfold Gm
  rw [← sum_sub_distrib]
  have key : ∀ u ∈ range (m + 1), |(m.choose u : ℝ) / 2 ^ m * G₀ (x * wm m u) -
      (m.choose u : ℝ) / 2 ^ m * G₀ (x * Wz ((√m)⁻¹ * (2 * u - m)))| ≤
      (m.choose u : ℝ) / 2 ^ m * (ε / 4) +
      (m.choose u : ℝ) * (2 * u - m) ^ 2 * (1 / (2 ^ m * (B ^ 2 * m))) := by
    intro u _
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have w0 := mul_nonneg hx (wm_nonneg m u)
    have w1 := mul_nonneg hx (Wz_pos ((√m)⁻¹ * (2 * u - m))).le
    by_cases hu : (2 * u - m : ℝ) ^ 2 ≤ B ^ 2 * m
    · have h3 := G₀_lip w0 w1
      rw [← mul_sub, abs_mul, abs_of_nonneg hx, hz u] at h3
      have h4 : x * |wm m u - √(2 / Real.pi) * Real.exp (-((2 * u - m : ℝ) ^ 2 / (2 * m)))| ≤
          ε / 4 := by
        refine (mul_le_mul_of_nonneg_left (hm u hu) hx).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [← hz u] at h3 h4
      refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)) ?_
      positivity
    · push Not at hu
      have h3 : |G₀ (x * wm m u) - G₀ (x * Wz ((√m)⁻¹ * (2 * u - m)))| ≤ 1 := by
        have a1 := G₀_nonneg (x * wm m u)
        have a2 := G₀_le_one w0
        have a3 := G₀_nonneg (x * Wz ((√m)⁻¹ * (2 * u - m)))
        have a4 := G₀_le_one w1
        rw [abs_le]; constructor <;> linarith
      refine le_add_of_nonneg_of_le (by positivity) ?_
      calc _ ≤ (m.choose u : ℝ) / 2 ^ m * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (m.choose u : ℝ) * (B ^ 2 * m) * (1 / (2 ^ m * (B ^ 2 * m))) := by field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.le ?_) ?_ <;> positivity
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum key).trans_lt ?_)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_weights, second_moment]
  have : (m : ℝ) * 2 ^ m * (1 / (2 ^ m * (B ^ 2 * m))) = 1 / B ^ 2 := by field_simp
  rw [this]
  linarith

lemma Gm_lip (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Gm m x - Gm m y| ≤ |x - y| := by
  unfold Gm
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ u ∈ range (m + 1), ((m.choose u : ℝ) / 2 ^ m) * |x - y| := by
        refine sum_le_sum fun u _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (G₀_lip (mul_nonneg hx (wm_nonneg m u)) (mul_nonneg hy (wm_nonneg m u))).trans ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (wm_nonneg m u)]
        exact mul_le_of_le_one_right (abs_nonneg _) (wm_le_one m u)
    _ = _ := by rw [← sum_mul, sum_weights, one_mul]

end GriffithsRestrictedSums
