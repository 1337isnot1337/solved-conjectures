import Conjectures.GriffithsRestrictedSums.Mellin

/-!
# Positivity of the alternating sum at some density
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology MeasureTheory ProbabilityTheory
open Set (Ioi Ioc)

lemma GG_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |GG x - GG y| ≤ |x - y| :=
  le_of_tendsto ((tendsto_Gm hx).sub (tendsto_Gm hy)).abs
    (Eventually.of_forall fun m => Gm_lip m hx hy)

lemma G₀_antitone {a b : ℝ} (hab : a ≤ b) : G₀ b ≤ G₀ a := by
  unfold G₀
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab ht.1))

lemma GG_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : GG y ≤ GG x :=
  integral_mono (G₀_integrable (hx.trans hxy)) (G₀_integrable hx) fun z =>
    G₀_antitone (mul_le_mul_of_nonneg_right hxy (Wz_pos z).le)

lemma DD_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ DD x :=
  sub_nonneg.2 (GG_antitone hx (by linarith))

lemma GG_zero : GG 0 = 1 := by simp [GG, G₀]

lemma G₀_le_inv {a : ℝ} (ha : 0 < a) : G₀ a ≤ 1 / a := by
  have h : G₀ a = -Real.exp (-(a * 1)) / a - -Real.exp (-(a * 0)) / a := by
    unfold G₀
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Real.exp (-(a * t)) / a) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h : HasDerivAt (fun t => -Real.exp (-(a * t)) / a)
        (-(Real.exp (-(a * t)) * -(a * 1)) / a) t :=
      (((((hasDerivAt_id t).const_mul a).neg).exp).neg).div_const a
    exact h.congr_deriv (by field_simp)
  rw [h, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ ha.le
  have := Real.exp_pos (-(a * 1))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  linarith

lemma GG_tendsto_zero : Tendsto GG atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (l := (atTop : Filter ℝ)) (F := fun x z => G₀ (x * Wz z)) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (by filter_upwards [eventually_ge_atTop 0] with x hx
        exact (G₀_comp_continuous hx).aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop 0] with x hx
        refine ae_of_all _ fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (G₀_nonneg _)]
        exact G₀_le_one (mul_nonneg hx (Wz_pos z).le))
    (integrable_const _)
    (ae_of_all _ fun z => by
      have h1 : Tendsto (fun x : ℝ => 1 / (x * Wz z)) atTop (𝓝 0) :=
        (tendsto_id.atTop_mul_const (Wz_pos z)).const_div_atTop _
      refine squeeze_zero' (Eventually.of_forall fun _ => G₀_nonneg _) ?_ h1
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact G₀_le_inv (mul_pos hx (Wz_pos z)))
  rw [integral_zero] at h
  exact h

lemma hasSum_DD {x : ℝ} (hx : 0 < x) : HasSum (fun d : ℤ => DD (2 ^ d * x)) 1 := by
  have h1 : HasSum (fun n : ℕ => DD (2 ^ (n : ℤ) * x)) (GG x) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n => DD_nonneg (by positivity)]
    have e : ∀ n : ℕ, ∑ i ∈ range n, DD (2 ^ (i : ℤ) * x) = GG x - GG (2 ^ n * x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, DD, zpow_natCast, pow_succ]
        ring_nf
    simp only [e]
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * x) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hx
    simpa using (GG_tendsto_zero.comp h2).const_sub (GG x)
  have h2 : HasSum (fun n : ℕ => DD (2 ^ (-((n : ℤ) + 1)) * x)) (1 - GG x) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n => DD_nonneg (by positivity)]
    have e : ∀ n : ℕ, ∑ i ∈ range n, DD (2 ^ (-((i : ℤ) + 1)) * x) =
        GG ((1 / 2) ^ n * x) - GG x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e1 : (2 : ℝ) ^ (-((n : ℤ) + 1)) = (1 / 2) ^ (n + 1) := by
          rw [zpow_neg, one_div, inv_pow]; norm_cast
        rw [sum_range_succ, ih, DD, e1, show 2 * ((1 / 2 : ℝ) ^ (n + 1) * x) =
          (1 / 2) ^ n * x by rw [pow_succ]; ring]
        ring
    simp only [e]
    have h3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const x
    refine Tendsto.sub_const ?_ _
    have h4 : Tendsto (fun n : ℕ => GG ((1 / 2 : ℝ) ^ n * x)) atTop (𝓝 (GG 0)) := ?_
    · rwa [GG_zero] at h4
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
    refine (GG_lip (by positivity) le_rfl).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_nonneg (by positivity)]
  have := HasSum.of_nat_of_neg_add_one (f := fun d : ℤ => DD (2 ^ d * x)) h1 h2
  rwa [add_sub_cancel] at this

/-- The alternating dyadic sum. -/
noncomputable def FF (x : ℝ) : ℝ := ∑' d : ℤ, (-1) ^ d * DD (2 ^ d * x)

lemma abs_neg_one_zpow (d : ℤ) : |(-1 : ℝ) ^ d| = 1 := by simp [abs_zpow]

lemma summable_FF {x : ℝ} (hx : 0 < x) : Summable fun d : ℤ => (-1 : ℝ) ^ d * DD (2 ^ d * x) := by
  refine Summable.of_norm_bounded (hasSum_DD hx).summable fun d => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul,
    abs_of_nonneg (DD_nonneg (by positivity))]

lemma FF_two_mul (x : ℝ) : FF (2 * x) = -FF x := by
  unfold FF
  rw [← tsum_neg, ← (Equiv.addRight (1 : ℤ)).tsum_eq fun d : ℤ => -((-1 : ℝ) ^ d * DD (2 ^ d * x))]
  refine tsum_congr fun d => ?_
  rw [Equiv.coe_addRight, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one, zpow_one,
    mul_assoc ((2 : ℝ) ^ d)]
  ring

lemma iUnion_dyadic : ⋃ d : ℤ, Ioc ((2 : ℝ) ^ d) (2 ^ (d + 1)) = Set.Ioi 0 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioi]
  constructor
  · rintro ⟨d, h, _⟩; exact (zpow_pos (by norm_num) d).trans h
  · intro hx; exact exists_mem_Ioc_zpow hx (by norm_num)

lemma disjoint_dyadic : Pairwise (Function.onFun Disjoint fun d : ℤ =>
    Ioc ((2 : ℝ) ^ d) (2 ^ (d + 1))) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun x h1 h2 => hmn ?_
  have a1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.1.trans_le h2.2)
  have a2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h2.1.trans_le h1.2)
  omega

lemma DD_measurable_on (d : ℤ) : AEStronglyMeasurable (fun x => DD (2 ^ d * x))
    (volume.restrict (Ioc (1 : ℝ) 2)) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioc
  refine ContinuousAt.continuousWithinAt ?_
  have hx0 : 0 < x := by linarith [hx.1]
  have hc : ∀ c : ℝ, 0 < c → ContinuousAt (fun x => GG (c * x)) x := by
    intro c hc
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 : Tendsto (fun y => |c * y - c * x|) (𝓝 x) (𝓝 0) := by
      have : Continuous fun y => |c * y - c * x| := by fun_prop
      simpa using this.tendsto x
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [lt_mem_nhds hx0] with y hy
    exact GG_lip (by positivity) (by positivity)
  have := (hc (2 ^ d) (by positivity)).sub (hc (2 * 2 ^ d) (by positivity))
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [DD, Pi.sub_apply, mul_assoc]

lemma piece (d : ℤ) : ∫ z in Ioc ((2 : ℝ) ^ d) (2 ^ (d + 1)),
      (DD z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1) =
    ∫ x in Ioc (1 : ℝ) 2, (((-1) ^ d * DD (2 ^ d * x) : ℝ) : ℂ) *
      (x : ℂ) ^ ((freq : ℂ) * Complex.I - 1) := by
  have hc : (0 : ℝ) < 2 ^ d := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := 1) (b := 2)
    (fun z : ℝ => (DD z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1)) hc.ne'
  rw [mul_one, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), intervalIntegral.integral_of_le
    (by norm_num), intervalIntegral.integral_of_le (zpow_le_zpow_right₀ (by norm_num) (by omega)),
    eq_inv_smul_iff₀ hc.ne', ← integral_smul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx0 : 0 < x := by linarith [hx.1]
  have hc' : (((2 : ℝ) ^ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e : (((2 ^ d * x : ℝ)) : ℂ) ^ ((freq : ℂ) * Complex.I - 1) =
      (-1) ^ d / ((2 ^ d : ℝ) : ℂ) * (x : ℂ) ^ ((freq : ℂ) * Complex.I - 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hx0.le,
      Complex.cpow_sub _ _ hc', Complex.cpow_one, cpow_two_zpow]
  rw [e, Complex.real_smul, Complex.ofReal_mul]
  push_cast at hc' ⊢
  field_simp

/-- The alternating dyadic sum is positive at some density. -/
theorem exists_FF_pos : ∃ x > 0, 0 < FF x := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ x > 0, FF x = 0 := by
    intro x hx
    have h1 := hcon x hx
    have h2 := hcon (2 * x) (by positivity)
    rw [FF_two_mul] at h2
    linarith
  set f : ℝ → ℂ := fun z => (DD z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1)
  have hDm : AEStronglyMeasurable DD (volume.restrict (Ioi 0)) := by
    have h := DD_inv.aestronglyMeasurable.mul
      (measurable_id.aestronglyMeasurable (μ := volume.restrict (Ioi (0 : ℝ))))
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : z ≠ 0 := ne_of_gt hz
    simp only [Pi.mul_apply, id]
    field_simp
  have hf : IntegrableOn f (Ioi 0) := by
    refine DD_inv.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hDm).mul
      (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [norm_mul, norm_kernel hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (DD_nonneg (le_of_lt hz))]
  have h1 := hasSum_integral_iUnion (μ := volume) (f := f) (fun d : ℤ => measurableSet_Ioc)
    disjoint_dyadic (by rw [iUnion_dyadic]; exact hf)
  rw [iUnion_dyadic] at h1
  simp only [f, piece] at h1
  have h2 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc (1 : ℝ) 2))
    (F := fun (d : ℤ) (x : ℝ) => (((-1) ^ d * DD (2 ^ d * x) : ℝ) : ℂ) *
      (x : ℂ) ^ ((freq : ℂ) * Complex.I - 1)) (f := fun _ => 0)
    (fun d x => DD (2 ^ d * x))
    (fun d => (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((DD_measurable_on d).const_mul _)).mul
        (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable)
    (fun d => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hD := DD_nonneg (x := 2 ^ d * x) (by positivity)
      rw [norm_mul, norm_kernel hx0, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_neg_one_zpow, one_mul, abs_of_nonneg hD]
      exact mul_le_of_le_one_right hD (inv_le_one_of_one_le₀ hx.1.le))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (hasSum_DD (by linarith [hx.1])).summable)
    ((integrable_const (1 : ℝ)).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hasSum_DD (by linarith [hx.1])).tsum_eq.symm))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have h3 := (summable_FF hx0).hasSum
        change HasSum _ (FF x) at h3
        rw [h0 x hx0] at h3
        have h4 := (Complex.hasSum_ofReal.2 h3).mul_right
          ((x : ℂ) ^ ((freq : ℂ) * Complex.I - 1))
        rwa [Complex.ofReal_zero, zero_mul] at h4)
  rw [integral_zero] at h2
  exact mellin_DD (h1.unique h2)

end GriffithsRestrictedSums
