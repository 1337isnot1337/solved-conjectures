import Conjectures.NemethSeberryShuFourierSampling
import Conjectures.NemethSeberryShuCounting
import Conjectures.NemethSeberryShuLogSeparation
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Fourth-moment Fourier concentration for Németh–Seberry–Shu

Formalizes the fourth-moment Fourier construction from
`docs/nss/fourth-moment-refinement.md` and Section 1 of
`docs/nss/quadratic-refinement.md`, credited to Cinna Davis and GPT-6.2 Astra:

1. Under the independent Bernoulli product measure `bernoulliProduct q hq`,
   any bounded complex linear statistic `Y(ω) = ∑ i, (1_{ω i} - q i) * w i`
   with `‖w i‖ ≤ 1` has zero mean, second moment `E[‖Y‖^2] ≤ |α|`, and fourth
   moment `E[‖Y‖^4] ≤ 3 * |α|^2`.
2. Combining the Markov budget
   `E[‖Y_0‖^2/(8p) + ‖Y_1‖^2/(8p) + (∑_{l ∈ B} ‖Y_l‖^4)/(24p^3)] ≤ 3/8`
   with any failure event `bad` of probability strictly less than `5/8`
   selects a single realization `ω ∉ bad` satisfying `‖Y_0(ω)‖^2 ≤ 8p`,
   `‖Y_1(ω)‖^2 ≤ 8p`, and `∑_{l ∈ B} ‖Y_l(ω)‖^4 ≤ 24p^3`.
3. Repairing the support cardinality to `k` changes at most `√(8p)` entries and
   preserves the `O(p^3)` unnormalized bulk fourth-power bound via
   `(x + y)^4 ≤ 8 * (x^4 + y^4)`, yielding the `704 * p^3` bulk estimate for
   exact row sum `k`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NemethSeberryShu

noncomputable section

/-- Marginal `Bernoulli(q i)` measure on `Bool` used in the product sampling model. -/
def bernoulliProductMarginal {α : Type*} (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) (i : α) :
    Measure Bool :=
  bernoulliMeasure true false ⟨(q i : ℝ), ⟨by positivity, by exact_mod_cast hq i⟩⟩

instance bernoulliProductMarginal_prob {α : Type*}
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) (i : α) :
    IsProbabilityMeasure (bernoulliProductMarginal q hq i) := by
  unfold bernoulliProductMarginal
  infer_instance

/-- Product measure of independent biased coordinates `ω i ~ Bernoulli(q i)`. -/
def bernoulliProduct {α : Type*} [Fintype α] (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) :
    Measure (α → Bool) :=
  Measure.pi (bernoulliProductMarginal q hq)

instance bernoulliProduct_prob {α : Type*} [Fintype α]
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) :
    IsProbabilityMeasure (bernoulliProduct q hq) := by
  unfold bernoulliProduct
  infer_instance

/-- Support `Finset α` decoded from a Boolean configuration `ω : α → Bool`. -/
def supportOfBool {α : Type*} [Fintype α] (ω : α → Bool) : Finset α :=
  univ.filter fun i => ω i = true

/-- Centered complex summand `(1_{ω i} - q i) * w i` at coordinate `i`. -/
def centeredComplexTerm {α : Type*} (q : α → ℝ≥0) (w : α → ℂ) (i : α) (ω : α → Bool) : ℂ :=
  (((if ω i then (1 : ℝ) else 0) - (q i : ℝ) : ℝ) : ℂ) * w i

/-- Centered complex linear statistic `∑ i, (1_{ω i} - q i) * w i`. -/
def centeredComplexSum {α : Type*} [Fintype α] (q : α → ℝ≥0) (w : α → ℂ) (ω : α → Bool) : ℂ :=
  ∑ i, centeredComplexTerm q w i ω

theorem centeredComplexSum_eq_sub {α : Type*} [Fintype α]
    (q : α → ℝ≥0) (w : α → ℂ) (ω : α → Bool) :
    centeredComplexSum q w ω =
      (∑ i ∈ supportOfBool ω, w i) - ∑ i, ((q i : ℝ) : ℂ) * w i := by
  unfold centeredComplexSum centeredComplexTerm supportOfBool
  rw [sum_filter]
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  cases ω i <;> simp

theorem measurable_centeredComplexTerm {α : Type*}
    (q : α → ℝ≥0) (w : α → ℂ) (i : α) :
    Measurable (centeredComplexTerm q w i) := by
  let g (b : Bool) : ℂ := (((if b then (1 : ℝ) else 0) - (q i : ℝ) : ℝ) : ℂ) * w i
  exact (measurable_of_countable g).comp (measurable_pi_apply i)

theorem iIndepFun_centeredComplexTerm {α : Type*} [Fintype α]
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) (w : α → ℂ) :
    iIndepFun (centeredComplexTerm q w) (bernoulliProduct q hq) := by
  unfold bernoulliProduct
  have hbase : iIndepFun (fun i (ω : α → Bool) => id (ω i))
      (Measure.pi (bernoulliProductMarginal q hq)) :=
    iIndepFun_pi (μ := bernoulliProductMarginal q hq) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  let g (i : α) (b : Bool) : ℂ := (((if b then (1 : ℝ) else 0) - (q i : ℝ) : ℝ) : ℂ) * w i
  exact hbase.comp g (fun _ => measurable_of_countable _)

theorem norm_centeredComplexTerm_le {α : Type*}
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) {w : α → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1)
    (i : α) (ω : α → Bool) :
    ‖centeredComplexTerm q w i ω‖ ≤ 1 := by
  unfold centeredComplexTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hq0 : 0 ≤ (q i : ℝ) := by positivity
  have hq1 : (q i : ℝ) ≤ 1 := by exact_mod_cast hq i
  have habs : |(if ω i then (1 : ℝ) else 0) - (q i : ℝ)| ≤ 1 := by
    cases ω i
    · simp only [Bool.false_eq_true, ite_false, zero_sub, abs_neg, abs_of_nonneg hq0]
      exact hq1
    · simp only [ite_true]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  exact (mul_le_mul habs (hw i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem integral_centeredComplexTerm {α : Type*} [Fintype α]
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) (w : α → ℂ) (i : α) :
    (∫ ω, centeredComplexTerm q w i ω ∂bernoulliProduct q hq) = 0 := by
  unfold bernoulliProduct centeredComplexTerm
  let g (b : Bool) : ℂ := (((if b then (1 : ℝ) else 0) - (q i : ℝ) : ℝ) : ℂ) * w i
  change (∫ ω, g (ω i) ∂Measure.pi (bernoulliProductMarginal q hq)) = 0
  rw [integral_comp_eval (measurable_of_countable g).aestronglyMeasurable]
  rw [bernoulliProductMarginal, integral_bernoulliMeasure]
  simp [g, Complex.real_smul]
  ring

/-- Sharp elementary inequality `(x + y)^4 ≤ 8 * (x^4 + y^4)` used to control
bulk fourth powers after support edits. -/
theorem pow_four_add_le (x y : ℝ) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have hid : 8 * (x ^ 4 + y ^ 4) - (x + y) ^ 4 =
      (x - y) ^ 4 + 6 * (x ^ 2 - y ^ 2) ^ 2 := by ring
  have hnn : 0 ≤ (x - y) ^ 4 + 6 * (x ^ 2 - y ^ 2) ^ 2 := by positivity
  linarith

private theorem complex_norm_add_sq_le {z w : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z + w‖ ^ 2 ≤ 1 + ‖w‖ ^ 2 + 2 * (w.re * z.re) + 2 * (w.im * z.im) := by
  have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hw_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hzw_sq : ‖z + w‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (w.re * z.re) + 2 * (w.im * z.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_sq, hw_sq]
    simp only [Complex.add_re, Complex.add_im]
    ring
  have hz2_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  linarith

private theorem complex_norm_add_pow_four_le {z w : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z + w‖ ^ 4 ≤ 1 + ‖w‖ ^ 4 + 6 * ‖w‖ ^ 2 +
      4 * (w.re * (‖z‖ ^ 2 * z.re)) + 4 * (w.im * (‖z‖ ^ 2 * z.im)) +
      4 * ((‖w‖ ^ 2 * w.re) * z.re) + 4 * ((‖w‖ ^ 2 * w.im) * z.im) := by
  have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hw_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hzw_sq : ‖z + w‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z.re * w.re + z.im * w.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_sq, hw_sq]
    simp only [Complex.add_re, Complex.add_im]
    ring
  have hzw4 : ‖z + w‖ ^ 4 = (‖z + w‖ ^ 2) ^ 2 := by ring
  have hz2_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hz4_le : ‖z‖ ^ 4 ≤ 1 := by
    have : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  have hcs : (z.re * w.re + z.im * w.im) ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [hz_sq, hw_sq]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hprod : ‖z‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg ‖w‖) hz2_le
  rw [hzw4, hzw_sq]
  nlinarith

/-- Induction over finite index subsets giving the exact zero mean, linear
second-moment bound, and quadratic fourth-moment bound `3 * |s|^2 - 2 * |s|` for
independent unit-bounded centered complex variables on a finite probability space. -/
private theorem finset_moments_centered_indep {Ω α : Type*} [MeasurableSpace Ω]
    [Finite Ω] [MeasurableSingletonClass Ω] [DecidableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : α → Ω → ℂ} (hMeas : ∀ i, Measurable (Z i)) (hIndep : iIndepFun Z μ)
    (hZero : ∀ i, ∫ ω, Z i ω ∂μ = 0) (hBound : ∀ i ω, ‖Z i ω‖ ≤ 1)
    (s : Finset α) :
    (∫ ω, (∑ i ∈ s, Z i ω) ∂μ) = 0 ∧
    (∫ ω, ‖∑ i ∈ s, Z i ω‖ ^ 2 ∂μ) ≤ (s.card : ℝ) ∧
    (∫ ω, ‖∑ i ∈ s, Z i ω‖ ^ 4 ∂μ) ≤ 3 * (s.card : ℝ) ^ 2 - 2 * (s.card : ℝ) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    obtain ⟨ih0, ih2, ih4⟩ := ih
    let W (ω : Ω) : ℂ := ∑ i ∈ s, Z i ω
    have hW_meas : Measurable W := Finset.measurable_sum s fun i _ => hMeas i
    have hind : IndepFun W (Z a) μ := by
      convert hIndep.indepFun_finsetSum_of_notMem hMeas ha using 1
      ext ω
      simp [W]
    have hZa_zero : ∫ ω, Z a ω ∂μ = 0 := hZero a
    have hW_re : (∫ ω, (W ω).re ∂μ) = 0 := by
      have h := Complex.reCLM.integral_comp_comm (Integrable.of_finite (μ := μ) (f := W))
      change (∫ ω, Complex.reCLM (W ω) ∂μ) = 0
      rw [h, ih0]
      simp
    have hW_im : (∫ ω, (W ω).im ∂μ) = 0 := by
      have h := Complex.imCLM.integral_comp_comm (Integrable.of_finite (μ := μ) (f := W))
      change (∫ ω, Complex.imCLM (W ω) ∂μ) = 0
      rw [h, ih0]
      simp
    have hZ_re : (∫ ω, (Z a ω).re ∂μ) = 0 := by
      have h := Complex.reCLM.integral_comp_comm (Integrable.of_finite (μ := μ) (f := Z a))
      change (∫ ω, Complex.reCLM (Z a ω) ∂μ) = 0
      rw [h, hZa_zero]
      simp
    have hZ_im : (∫ ω, (Z a ω).im ∂μ) = 0 := by
      have h := Complex.imCLM.integral_comp_comm (Integrable.of_finite (μ := μ) (f := Z a))
      change (∫ ω, Complex.imCLM (Z a ω) ∂μ) = 0
      rw [h, hZa_zero]
      simp
    have cross_zero (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g)
        (hvanish : (∫ ω, f (W ω) ∂μ) = 0 ∨ (∫ ω, g (Z a ω) ∂μ) = 0) :
        (∫ ω, f (W ω) * g (Z a ω) ∂μ) = 0 := by
      rw [hind.integral_fun_comp_mul_comp hW_meas.aemeasurable (hMeas a).aemeasurable
        hf.aestronglyMeasurable hg.aestronglyMeasurable]
      rcases hvanish with h0 | h0 <;> simp [h0]
    have hsum_cons (ω : Ω) : (∑ i ∈ cons a s ha, Z i ω) = Z a ω + W ω :=
      Finset.sum_cons ha
    have hcard_cons : ((cons a s ha).card : ℝ) = (s.card : ℝ) + 1 := by
      rw [card_cons]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hsum_cons]
      rw [integral_add Integrable.of_finite Integrable.of_finite, hZa_zero, ih0, add_zero]
    · simp_rw [hsum_cons]
      let maj2 (ω : Ω) : ℝ :=
        (1 + ‖W ω‖ ^ 2) + 2 * ((W ω).re * (Z a ω).re) + 2 * ((W ω).im * (Z a ω).im)
      have hp2 : ∀ ω, ‖Z a ω + W ω‖ ^ 2 ≤ maj2 ω := fun ω => by
        dsimp only [maj2]
        exact complex_norm_add_sq_le (w := W ω) (hBound a ω)
      have hm2 : (∫ ω, ‖Z a ω + W ω‖ ^ 2 ∂μ) ≤ ∫ ω, maj2 ω ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hp2
      have hc1 : (∫ ω, (W ω).re * (Z a ω).re ∂μ) = 0 :=
        cross_zero Complex.re Complex.re Complex.continuous_re Complex.continuous_re
          (Or.inl hW_re)
      have hc2 : (∫ ω, (W ω).im * (Z a ω).im ∂μ) = 0 :=
        cross_zero Complex.im Complex.im Complex.continuous_im Complex.continuous_im
          (Or.inl hW_im)
      have heval2 : (∫ ω, maj2 ω ∂μ) = 1 + ∫ ω, ‖W ω‖ ^ 2 ∂μ := by
        dsimp only [maj2]
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, hc1, hc2]
        ring
      rw [hcard_cons]
      linarith [hm2.trans_eq heval2]
    · simp_rw [hsum_cons]
      let f_cub_re (z : ℂ) : ℝ := ‖z‖ ^ 2 * z.re
      let f_cub_im (z : ℂ) : ℝ := ‖z‖ ^ 2 * z.im
      have hcont_re : Continuous f_cub_re :=
        (continuous_norm.pow 2).mul Complex.continuous_re
      have hcont_im : Continuous f_cub_im :=
        (continuous_norm.pow 2).mul Complex.continuous_im
      let maj4 (ω : Ω) : ℝ :=
        (((1 + ‖W ω‖ ^ 4 + 6 * ‖W ω‖ ^ 2) +
          4 * ((W ω).re * f_cub_re (Z a ω))) +
          4 * ((W ω).im * f_cub_im (Z a ω))) +
          4 * (f_cub_re (W ω) * (Z a ω).re) +
          4 * (f_cub_im (W ω) * (Z a ω).im)
      have hp4 : ∀ ω, ‖Z a ω + W ω‖ ^ 4 ≤ maj4 ω := fun ω => by
        dsimp only [maj4, f_cub_re, f_cub_im]
        exact complex_norm_add_pow_four_le (w := W ω) (hBound a ω)
      have hm4 : (∫ ω, ‖Z a ω + W ω‖ ^ 4 ∂μ) ≤ ∫ ω, maj4 ω ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hp4
      have hc1 : (∫ ω, (W ω).re * f_cub_re (Z a ω) ∂μ) = 0 :=
        cross_zero Complex.re f_cub_re Complex.continuous_re hcont_re (Or.inl hW_re)
      have hc2 : (∫ ω, (W ω).im * f_cub_im (Z a ω) ∂μ) = 0 :=
        cross_zero Complex.im f_cub_im Complex.continuous_im hcont_im (Or.inl hW_im)
      have hc3 : (∫ ω, f_cub_re (W ω) * (Z a ω).re ∂μ) = 0 :=
        cross_zero f_cub_re Complex.re hcont_re Complex.continuous_re (Or.inr hZ_re)
      have hc4 : (∫ ω, f_cub_im (W ω) * (Z a ω).im ∂μ) = 0 :=
        cross_zero f_cub_im Complex.im hcont_im Complex.continuous_im (Or.inr hZ_im)
      have heval4 : (∫ ω, maj4 ω ∂μ) =
          1 + (∫ ω, ‖W ω‖ ^ 4 ∂μ) + 6 * (∫ ω, ‖W ω‖ ^ 2 ∂μ) := by
        dsimp only [maj4]
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, hc1, hc2, hc3, hc4]
        ring
      rw [hcard_cons]
      have hstep : 1 + (3 * (s.card : ℝ) ^ 2 - 2 * (s.card : ℝ)) + 6 * (s.card : ℝ) =
          3 * ((s.card : ℝ) + 1) ^ 2 - 2 * ((s.card : ℝ) + 1) := by ring
      linarith [hm4.trans_eq heval4]

/-- Second-moment bound `E[‖Y‖^2] ≤ |α|` for any unit-weighted centered Bernoulli sum. -/
theorem centeredComplexSum_second_moment_le {α : Type*} [Fintype α]
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) {w : α → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    (∫ ω, ‖centeredComplexSum q w ω‖ ^ 2 ∂bernoulliProduct q hq) ≤
      (Fintype.card α : ℝ) := by
  classical
  have h := (finset_moments_centered_indep
    (measurable_centeredComplexTerm q w)
    (iIndepFun_centeredComplexTerm q hq w)
    (integral_centeredComplexTerm q hq w)
    (norm_centeredComplexTerm_le q hq hw) univ).2.1
  simpa only [centeredComplexSum, card_univ] using h

/-- Fourth-moment bound `E[‖Y‖^4] ≤ 3 * |α|^2` for any unit-weighted centered Bernoulli sum. -/
theorem centeredComplexSum_fourth_moment_le {α : Type*} [Fintype α]
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) {w : α → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    (∫ ω, ‖centeredComplexSum q w ω‖ ^ 4 ∂bernoulliProduct q hq) ≤
      3 * (Fintype.card α : ℝ) ^ 2 := by
  classical
  have h := (finset_moments_centered_indep
    (measurable_centeredComplexTerm q w)
    (iIndepFun_centeredComplexTerm q hq w)
    (integral_centeredComplexTerm q hq w)
    (norm_centeredComplexTerm_le q hq hw) univ).2.2
  have hc : 0 ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have hm : (∫ ω, ‖centeredComplexSum q w ω‖ ^ 4 ∂bernoulliProduct q hq) ≤
      3 * (Fintype.card α : ℝ) ^ 2 - 2 * (Fintype.card α : ℝ) := by
    simpa only [centeredComplexSum, card_univ] using h
  linarith

/-- Centered Fourier coefficient `Y_l(ω) = ∑ i : ZMod p, (1_{ω i} - q i) * stdAddChar (l * i)`. -/
def centeredFourierSample {p : ℕ} [NeZero p] (q : ZMod p → ℝ≥0) (l : ZMod p)
    (ω : ZMod p → Bool) : ℂ :=
  centeredComplexSum q (fun i => ZMod.stdAddChar (l * i)) ω

theorem centeredFourierSample_eq_sub {p : ℕ} [NeZero p] (ρ a : ℝ)
    (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ ≤ 2 / 3) (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 12)
    (l : ZMod p) (ω : ZMod p → Bool) :
    let q : ZMod p → ℝ≥0 := fun i => (inclusionProbability ρ a i).toNNReal
    centeredFourierSample q l ω =
      supportFourier (supportOfBool ω) l - inclusionFourier ρ a l := by
  intro q
  rw [centeredFourierSample, centeredComplexSum_eq_sub]
  congr 1
  unfold inclusionFourier
  apply sum_congr rfl
  intro i _
  have hqi : (q i : ℝ) = inclusionProbability ρ a i :=
    Real.coe_toNNReal _ (by linarith [(inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).1])
  simp [hqi]

/-- Joint probabilistic selection: whenever a bad event `bad` has probability strictly
less than `5 / 8` under `bernoulliProduct q hq`, some configuration `ω ∉ bad`
simultaneously satisfies `‖Y_0(ω)‖^2 ≤ 8p`, `‖Y_1(ω)‖^2 ≤ 8p`, and
`∑_{l ∈ B} ‖Y_l(ω)‖^4 ≤ 24p^3`. -/
theorem select_fourth_moment_with_event {p : ℕ} [NeZero p]
    (q : ZMod p → ℝ≥0) (hq : ∀ i, q i ≤ 1) (B : Finset (ZMod p))
    (bad : Set (ZMod p → Bool))
    (hbad : (bernoulliProduct q hq).real bad < 5 / 8) :
    ∃ ω : ZMod p → Bool, ω ∉ bad ∧
      ‖centeredFourierSample q 0 ω‖ ^ 2 ≤ 8 * (p : ℝ) ∧
      ‖centeredFourierSample q 1 ω‖ ^ 2 ≤ 8 * (p : ℝ) ∧
      (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4) ≤ 24 * (p : ℝ) ^ 3 := by
  let μ := bernoulliProduct q hq
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  have hw (l i : ZMod p) : ‖ZMod.stdAddChar (l * i)‖ ≤ 1 := by
    simp [ZMod.stdAddChar_apply]
  have hm0 : (∫ ω, ‖centeredFourierSample q 0 ω‖ ^ 2 ∂μ) ≤ (p : ℝ) := by
    simpa only [centeredFourierSample, ZMod.card] using
      centeredComplexSum_second_moment_le q hq (hw 0)
  have hm1 : (∫ ω, ‖centeredFourierSample q 1 ω‖ ^ 2 ∂μ) ≤ (p : ℝ) := by
    simpa only [centeredFourierSample, ZMod.card] using
      centeredComplexSum_second_moment_le q hq (hw 1)
  have hml (l : ZMod p) : (∫ ω, ‖centeredFourierSample q l ω‖ ^ 4 ∂μ) ≤ 3 * (p : ℝ) ^ 2 := by
    simpa only [centeredFourierSample, ZMod.card] using
      centeredComplexSum_fourth_moment_le q hq (hw l)
  have hmB : (∫ ω, (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4) ∂μ) ≤ 3 * (p : ℝ) ^ 3 := by
    rw [integral_finsetSum B (fun _ _ => Integrable.of_finite)]
    have hsum : (∑ l ∈ B, ∫ ω, ‖centeredFourierSample q l ω‖ ^ 4 ∂μ) ≤
        ∑ _l ∈ B, 3 * (p : ℝ) ^ 2 := sum_le_sum fun l _ => hml l
    have hcard : (B.card : ℝ) ≤ (p : ℝ) := by
      have : B.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ B
      simpa only [ZMod.card] using (Nat.cast_le.mpr this)
    calc
      (∑ l ∈ B, ∫ ω, ‖centeredFourierSample q l ω‖ ^ 4 ∂μ)
        ≤ (B.card : ℝ) * (3 * (p : ℝ) ^ 2) := by simpa [nsmul_eq_mul] using hsum
      _ ≤ (p : ℝ) * (3 * (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * (p : ℝ) ^ 3 := by ring
  let indBad (ω : ZMod p → Bool) : ℝ := bad.indicator (fun _ => (1 : ℝ)) ω
  let score (ω : ZMod p → Bool) : ℝ :=
    ((8 * (p : ℝ))⁻¹ * ‖centeredFourierSample q 0 ω‖ ^ 2 +
      (8 * (p : ℝ))⁻¹ * ‖centeredFourierSample q 1 ω‖ ^ 2 +
      (24 * (p : ℝ) ^ 3)⁻¹ * (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4)) + indBad ω
  have hind_int : (∫ ω, indBad ω ∂μ) = μ.real bad := by
    dsimp [indBad]
    exact integral_indicator_one MeasurableSet.of_discrete
  have hscore_lt : (∫ ω, score ω ∂μ) < 1 := by
    dsimp only [score]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const_mul, hind_int]
    have h0' : (8 * (p : ℝ))⁻¹ * (∫ ω, ‖centeredFourierSample q 0 ω‖ ^ 2 ∂μ) ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hm0 (show 0 ≤ (8 * (p : ℝ))⁻¹ by positivity)
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      calc
        (8 * (p : ℝ))⁻¹ * (∫ ω, ‖centeredFourierSample q 0 ω‖ ^ 2 ∂μ)
          ≤ (8 * (p : ℝ))⁻¹ * (p : ℝ) := this
        _ = 1 / 8 := by field_simp
    have h1' : (8 * (p : ℝ))⁻¹ * (∫ ω, ‖centeredFourierSample q 1 ω‖ ^ 2 ∂μ) ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ (8 * (p : ℝ))⁻¹ by positivity)
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      calc
        (8 * (p : ℝ))⁻¹ * (∫ ω, ‖centeredFourierSample q 1 ω‖ ^ 2 ∂μ)
          ≤ (8 * (p : ℝ))⁻¹ * (p : ℝ) := this
        _ = 1 / 8 := by field_simp
    have hB' : (24 * (p : ℝ) ^ 3)⁻¹ *
        (∫ ω, (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4) ∂μ) ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hmB (show 0 ≤ (24 * (p : ℝ) ^ 3)⁻¹ by positivity)
      have hp3 : (p : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hp_pos.ne'
      calc
        (24 * (p : ℝ) ^ 3)⁻¹ * (∫ ω, (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4) ∂μ)
          ≤ (24 * (p : ℝ) ^ 3)⁻¹ * (3 * (p : ℝ) ^ 3) := this
        _ = 1 / 8 := by field_simp; norm_num
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω, score ω < 1 := by
    by_contra! hall
    have hge : (1 : ℝ) ≤ ∫ ω, score ω ∂μ := by
      have hconst : (∫ _ω : ZMod p → Bool, (1 : ℝ) ∂μ) = 1 := by
        rw [integral_const, probReal_univ, one_smul]
      rw [← hconst]
      exact integral_mono Integrable.of_finite Integrable.of_finite hall
    linarith
  have ht0_nn : 0 ≤ (8 * (p : ℝ))⁻¹ * ‖centeredFourierSample q 0 ω‖ ^ 2 := by positivity
  have ht1_nn : 0 ≤ (8 * (p : ℝ))⁻¹ * ‖centeredFourierSample q 1 ω‖ ^ 2 := by positivity
  have htB_nn : 0 ≤ (24 * (p : ℝ) ^ 3)⁻¹ * (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have hind_nn : 0 ≤ indBad ω := by
    dsimp [indBad]
    by_cases hm : ω ∈ bad <;> simp [hm]
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hind_one : indBad ω = 1 := by simp [indBad, hmem]
    dsimp [score] at hω
    linarith
  · have hlt : (8 * (p : ℝ))⁻¹ * ‖centeredFourierSample q 0 ω‖ ^ 2 ≤ 1 := by
      dsimp [score] at hω
      linarith
    have hm := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 8 * (p : ℝ) by positivity)
    have h8p : 8 * (p : ℝ) ≠ 0 := by positivity
    rwa [← mul_assoc, mul_inv_cancel₀ h8p, one_mul, mul_one] at hm
  · have hlt : (8 * (p : ℝ))⁻¹ * ‖centeredFourierSample q 1 ω‖ ^ 2 ≤ 1 := by
      dsimp [score] at hω
      linarith
    have hm := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 8 * (p : ℝ) by positivity)
    have h8p : 8 * (p : ℝ) ≠ 0 := by positivity
    rwa [← mul_assoc, mul_inv_cancel₀ h8p, one_mul, mul_one] at hm
  · have hlt : (24 * (p : ℝ) ^ 3)⁻¹ * (∑ l ∈ B, ‖centeredFourierSample q l ω‖ ^ 4) ≤ 1 := by
      dsimp [score] at hω
      linarith
    have hm := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 24 * (p : ℝ) ^ 3 by positivity)
    have h24 : 24 * (p : ℝ) ^ 3 ≠ 0 := by positivity
    rwa [← mul_assoc, mul_inv_cancel₀ h24, one_mul, mul_one] at hm

/-- Non-peak, non-zero frequencies `ZMod p \ {0, 1, -1}`. -/
def nonPeakBulkFrequencies (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  ((univ.erase (0 : ZMod p)).erase 1).erase (-1)

private theorem card_error_real_eq (x y : ℕ) :
    (((x - y) + (y - x) : ℕ) : ℝ) = |(x : ℝ) - y| := by
  rcases le_total x y with h | h
  · have hr : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.2 hr)]
    ring
  · have hr : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 hr)]

/-- Exact-row-sum fourth-moment Fourier profile existence (`docs/nss/fourth-moment-refinement.md`):
for every prime `p ≥ 5`, dense row sum `k`, and `a ∈ [1/24, 1/12]`, there exists
`S ⊆ ZMod p` of exact cardinality `k` whose first Fourier mode is within `2√(8p)`
of `p * a` and whose bulk fourth-power sum is at most `704 * p^3`. -/
theorem fourth_moment_exact_row_sampling {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (k : ℕ) (hk : k ≤ p) {a : ℝ}
    (hρ₀ : 1 / 3 ≤ (k : ℝ) / p) (hρ₁ : (k : ℝ) / p ≤ 2 / 3)
    (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 12) :
    ∃ S : Finset (ZMod p), S.card = k ∧
      ‖supportFourier S 1 - (a : ℂ) * (p : ℂ)‖ ≤ 2 * Real.sqrt (8 * (p : ℝ)) ∧
      (∑ l ∈ nonPeakBulkFrequencies p, ‖supportFourier S l‖ ^ 4) ≤ 704 * (p : ℝ) ^ 3 := by
  let ρ : ℝ := (k : ℝ) / p
  let q : ZMod p → ℝ≥0 := fun i => (inclusionProbability ρ a i).toNNReal
  have hq1 (i : ZMod p) : q i ≤ 1 := by
    apply NNReal.coe_le_coe.1
    rw [Real.coe_toNNReal _ (by linarith [(inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).1]),
      NNReal.coe_one]
    exact (inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).2.trans (by norm_num)
  have hempty : (bernoulliProduct q hq1).real (∅ : Set (ZMod p → Bool)) < 5 / 8 := by
    simp only [measureReal_empty]
    norm_num
  obtain ⟨ω, _, hY0, hY1, hYB⟩ :=
    select_fourth_moment_with_event q hq1 (nonPeakBulkFrequencies p) ∅ hempty
  let U := supportOfBool ω
  let E : ℝ := Real.sqrt (8 * (p : ℝ))
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hE_sq : E ^ 2 = 8 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hY_eq (l : ZMod p) : centeredFourierSample q l ω =
      supportFourier U l - inclusionFourier ρ a l :=
    centeredFourierSample_eq_sub ρ a hρ₀ hρ₁ ha₀ ha₁ l ω
  have h1_ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  have hn1_ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr h1_ne0
  have hn1_ne1 : (-1 : ZMod p) ≠ 1 := by
    rw [ne_eq, ZMod.neg_one_eq_one_iff]
    omega
  have hinc0 : inclusionFourier ρ a (0 : ZMod p) = (k : ℂ) := by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    unfold inclusionFourier
    rw [inclusionProbability_fourier]
    simp [ρ, Complex.ofReal_div, hp0, h1_ne0, hn1_ne0]
  have hinc1 : inclusionFourier ρ a (1 : ZMod p) = (a : ℂ) * (p : ℂ) := by
    unfold inclusionFourier
    rw [inclusionProbability_fourier]
    have hsum : (1 : ZMod p) + 1 ≠ 0 := fun h =>
      hn1_ne1 (eq_neg_of_add_eq_zero_left h).symm
    simp [h1_ne0, hsum]
  have hinc_bulk {l : ZMod p} (hl : l ∈ nonPeakBulkFrequencies p) :
      inclusionFourier ρ a l = 0 := by
    have hl1 : l ≠ -1 := (mem_erase.mp hl).1
    have hl2 : l ≠ 1 := (mem_erase.mp (mem_erase.mp hl).2).1
    have hl0 : l ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hl).2).2).1
    have hadd : l + 1 ≠ 0 := fun h => hl1 (eq_neg_of_add_eq_zero_left h)
    have hsub : l - 1 ≠ 0 := sub_ne_zero.mpr hl2
    unfold inclusionFourier
    rw [inclusionProbability_fourier]
    simp [hl0, hadd, hsub]
  have hU0_norm : ‖(U.card : ℂ) - (k : ℂ)‖ ≤ E := by
    have hsup0 : supportFourier U 0 = (U.card : ℂ) := by
      simp [supportFourier, AddChar.map_zero_eq_one]
    rw [hY_eq 0, hsup0, hinc0, ← hE_sq] at hY0
    exact le_of_sq_le_sq hY0 (by positivity)
  have hsize : (((U.card - k) + (k - U.card) : ℕ) : ℝ) ≤ E := by
    rw [card_error_real_eq]
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hU0_norm
  have hU1_norm : ‖supportFourier U 1 - (a : ℂ) * (p : ℂ)‖ ≤ E := by
    rw [hY_eq 1, hinc1, ← hE_sq] at hY1
    exact le_of_sq_le_sq hY1 (by positivity)
  have hkp : k ≤ Fintype.card (ZMod p) := by simpa [ZMod.card] using hk
  obtain ⟨S, hScard, hSdiff⟩ := repair_support U hkp
  have hmode (l i : ZMod p) : ‖ZMod.stdAddChar (l * i)‖ ≤ 1 := by
    simp [ZMod.stdAddChar_apply]
  have hstep (l : ZMod p) : ‖supportFourier S l - supportFourier U l‖ ≤ E :=
    (hSdiff (fun i => ZMod.stdAddChar (l * i)) (hmode l)).trans hsize
  refine ⟨S, hScard, ?_, ?_⟩
  · have htri : supportFourier S 1 - (a : ℂ) * (p : ℂ) =
        (supportFourier S 1 - supportFourier U 1) +
          (supportFourier U 1 - (a : ℂ) * (p : ℂ)) := by abel
    rw [htri, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hstep 1) hU1_norm)
  · have hterm (l : ZMod p) (hl : l ∈ nonPeakBulkFrequencies p) :
        ‖supportFourier S l‖ ^ 4 ≤
          8 * (E ^ 4 + ‖centeredFourierSample q l ω‖ ^ 4) := by
      have hU_eq : supportFourier U l = centeredFourierSample q l ω := by
        rw [hY_eq l, hinc_bulk hl, sub_zero]
      have htri : ‖supportFourier S l‖ ≤ E + ‖centeredFourierSample q l ω‖ := by
        have hid : supportFourier S l =
            (supportFourier S l - supportFourier U l) + supportFourier U l := by abel
        have hn := norm_add_le (supportFourier S l - supportFourier U l) (supportFourier U l)
        have hs := hstep l
        rw [← hid] at hn
        rw [hU_eq] at hn hs
        linarith
      have hp4 : ‖supportFourier S l‖ ^ 4 ≤ (E + ‖centeredFourierSample q l ω‖) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 4
      exact hp4.trans (pow_four_add_le _ _)
    have hsum1 : (∑ l ∈ nonPeakBulkFrequencies p, ‖supportFourier S l‖ ^ 4) ≤
        ∑ l ∈ nonPeakBulkFrequencies p, 8 * (E ^ 4 + ‖centeredFourierSample q l ω‖ ^ 4) :=
      sum_le_sum hterm
    have hE4 : E ^ 4 = 64 * (p : ℝ) ^ 2 := by
      calc
        E ^ 4 = (E ^ 2) ^ 2 := by ring
        _ = (8 * (p : ℝ)) ^ 2 := by rw [hE_sq]
        _ = 64 * (p : ℝ) ^ 2 := by ring
    have hcardB : ((nonPeakBulkFrequencies p).card : ℝ) ≤ (p : ℝ) := by
      have : (nonPeakBulkFrequencies p).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      simpa only [ZMod.card] using (Nat.cast_le.mpr this)
    have hrew : (∑ l ∈ nonPeakBulkFrequencies p,
        8 * (E ^ 4 + ‖centeredFourierSample q l ω‖ ^ 4)) =
        8 * ((nonPeakBulkFrequencies p).card : ℝ) * E ^ 4 +
          8 * (∑ l ∈ nonPeakBulkFrequencies p, ‖centeredFourierSample q l ω‖ ^ 4) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    rw [hrew, hE4] at hsum1
    have hcard_prod : 8 * ((nonPeakBulkFrequencies p).card : ℝ) * (64 * (p : ℝ) ^ 2) ≤
        512 * (p : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right hcardB (show 0 ≤ 512 * (p : ℝ) ^ 2 by positivity)
      linarith
    linarith

end

end NemethSeberryShu
