import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integral bound for the exponential moment in Erdős 609

The variables after taking inverse square roots are independent uniforms on
`(0, 1 / w i]`. Splitting by the minimum gives the integral in `moment_integral_le`.
The final theorem `uniform_moment_le` uses Lebesgue measure on the box multiplied
by the product of the densities. See coefficient.md for the graph application.
-/

open MeasureTheory Real Finset
open scoped Interval

namespace Erdos609Moment

noncomputable section

/-- A polynomial bound on the range of exponents in a nonminimum coordinate. -/
lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    exp x ≤ 1 + x + (3 / 5) * x ^ 2 := by
  have h := Real.exp_bound' hx (by linarith) (n := 5) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at h
  have h₃ := mul_le_mul_of_nonneg_right hx' (sq_nonneg x)
  have h₄ := mul_le_mul_of_nonneg_right hx' (pow_nonneg hx 3)
  have h₅ := mul_le_mul_of_nonneg_right hx' (pow_nonneg hx 4)
  linarith [sq_nonneg x]

private def upper (t u : ℝ) := 1 + (t / u) ^ 2 / 2 + 3 * (t / u) ^ 4 / 20

private def primitive (t u : ℝ) := u - (t ^ 2 / 2) / u - (t ^ 4 / 20) / u ^ 3

private lemma upper_deriv {t u : ℝ} (hu : 0 < u) :
    HasDerivAt (primitive t) (upper t u) u := by
  have hd := hasDerivAt_id' u
  have h₁ := (hasDerivAt_const u (t ^ 2 / 2)).div hd hu.ne'
  have h₂ := (hasDerivAt_const u (t ^ 4 / 20)).div (hd.pow 3) (pow_ne_zero 3 hu.ne')
  convert (hd.sub h₁).sub h₂ using 1
  · rfl
  unfold upper
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Contribution from one coordinate once the minimum is fixed at t. -/
def factor (w t : ℝ) : ℝ :=
  w * ∫ u in Set.Ioc t (1 / w), exp ((t / u) ^ 2 / 2)

lemma factor_nonneg {w : ℝ} (hw : 0 < w) (t : ℝ) : 0 ≤ factor w t :=
  mul_nonneg hw.le (integral_nonneg fun _ => (exp_pos _).le)

/-- Integrating the polynomial bound gives a linear majorant in the minimum. -/
lemma factor_le {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (h : t ≤ 1 / w) :
    factor w t ≤ 1 - 9 / 20 * w * t := by
  have hu : ∀ u ∈ Set.Icc t (1 / w), u ≠ 0 :=
    fun _ hu => (ht.trans_le hu.1).ne'
  have hf : IntervalIntegrable (fun u => exp ((t / u) ^ 2 / 2)) volume t (1 / w) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h
    fun_prop (disch := exact hu)
  have hg : IntervalIntegrable (upper t) volume t (1 / w) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h
    unfold upper
    fun_prop (disch := exact hu)
  have hb := intervalIntegral.integral_mono_on h hf hg (by
    intro u hu'
    have up := ht.trans_le hu'.1
    have z : 0 ≤ t / u := by positivity
    have z' : t / u ≤ 1 := (div_le_one up).mpr hu'.1
    have hz := exp_small (x := (t / u) ^ 2 / 2) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left z' z])
    unfold upper
    linarith)
  have hd : ∀ u ∈ Set.uIcc t (1 / w), HasDerivAt (primitive t) (upper t u) u := by
    rw [Set.uIcc_of_le h]
    exact fun _ h' => upper_deriv (ht.trans_le h'.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg] at hb
  have h₁ : primitive t t = 9 / 20 * t := by unfold primitive; field_simp; ring
  have h₂ : primitive t (1 / w) ≤ 1 / w := by
    unfold primitive
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  unfold factor
  rw [← intervalIntegral.integral_of_le h]
  rw [h₁] at hb
  calc
    _ ≤ w * (1 / w - 9 / 20 * t) := mul_le_mul_of_nonneg_left
      (hb.trans (sub_le_sub h₂ le_rfl)) hw.le
    _ = _ := by field_simp

lemma measurable_factor (w : ℝ) : Measurable (factor w) := by
  let f := fun p : ℝ × ℝ => (Set.Ioc p.1 (1 / w)).indicator
    (fun u => exp ((p.1/u) ^ 2 / 2)) p.2
  have hf : Measurable f := by
    simp only [f, Set.indicator, Set.mem_Ioc]
    exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) (by fun_prop) measurable_const
  have hm := (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  simp only [f, integral_indicator measurableSet_Ioc] at hm
  exact measurable_const.mul hm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contribution at a fixed minimum t, before multiplying by exp(1 / 2). -/
def density (w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * ∏ j ∈ univ.erase i, factor (w j) t

private def envelope (w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * ∏ j ∈ univ.erase i, (1 - 9 / 20 * w j * t)

private lemma density_bounds {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {t : ℝ} (ht : 0 < t) (h : ∀ i, t ≤ 1 / w i) :
    0 ≤ density w t ∧ density w t ≤ envelope w t := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hw i).le
      (prod_nonneg fun j _ => factor_nonneg (hw j) t)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun j _ => factor_nonneg (hw j) t)
        (fun j _ => factor_le (hw j) ht (h j))) (hw i).le

-- Differentiating the product keeps each possible minimum index exactly once.
private lemma envelope_deriv (w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun x => ∏ i, (1 - 9 / 20 * w i * x)) (-(9 / 20) * envelope w t) t := by
  have d : ∀ i ∈ (univ : Finset ι),
      HasDerivAt (fun x => 1 - 9 / 20 * w i * x) (-(9 / 20 * w i)) t := by
    intro i _
    simpa using (((hasDerivAt_id' t).const_mul (9 / 20 * w i)).const_sub (1 : ℝ))
  convert HasDerivAt.fun_finsetProd d using 1
  unfold envelope
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_eq_mul]
  ring

/-- The moment integral obtained by splitting the box by its minimum.
The upper endpoint h can be any common lower bound on the support lengths. -/
theorem moment_integral_le {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {h : ℝ} (h0 : 0 ≤ h) (hh : ∀ i, h ≤ 1 / w i) :
    IntervalIntegrable (density w) volume 0 h ∧
    exp (1 / 2) * (∫ t in (0 : ℝ)..h, density w t) ≤ 11 / 3 := by
  have he : Continuous (envelope w) := by unfold envelope; fun_prop
  have hi := he.intervalIntegrable 0 h (μ := volume)
  have hm : Measurable (density w) := by
    unfold density
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Finset.measurable_prod _ fun j _ => measurable_factor (w j))
  have hd : IntervalIntegrable (density w) volume 0 h := by
    apply hi.mono_fun' hm.aestronglyMeasurable
    rw [Set.uIoc_of_le h0]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨hpos, hle⟩ := density_bounds hw ht.1 (fun i => ht.2.trans (hh i))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using hle
  refine ⟨hd, ?_⟩
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo h0 hd hi
    (fun t ht => (density_bounds hw ht.1 (fun i => ht.2.le.trans (hh i))).2)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => envelope_deriv w t) (hi.const_mul (-(9 / 20)))
  rw [intervalIntegral.integral_const_mul] at hft
  simp only [mul_zero, sub_zero, prod_const_one] at hft
  have hp : 0 ≤ ∏ i, (1 - 9 / 20 * w i * h) := by
    apply prod_nonneg
    intro i _
    have hwi := (le_div_iff₀ (hw i)).mp (hh i)
    linarith
  have bound : (∫ t in (0 : ℝ)..h, density w t) ≤ 20 / 9 := by linarith
  have half : exp (1 / 2) ≤ 33 / 20 := by
    linarith [exp_small (x := 1 / 2) (by norm_num) le_rfl]
  calc
    _ ≤ exp (1 / 2) * (20 / 9) := mul_le_mul_of_nonneg_left bound (exp_pos _).le
    _ ≤ 11 / 3 := by linarith

/-! Pass from a product of uniform distributions to the scalar integral.
Counting a tie in more than one slice is harmless for this upper bound. -/

variable {n : ℕ}

private def kernel (w t u : ℝ) : ℝ :=
  (Set.Icc t (1 / w)).indicator (fun v => w * exp ((t / v) ^ 2 / 2)) u

private lemma kernel_integrable (w : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (kernel w t) := by
  have hu : ∀ u ∈ Set.Icc t (1 / w), u ≠ 0 := fun _ h => (ht.trans_le h.1).ne'
  unfold kernel
  apply (integrable_indicator_iff measurableSet_Icc).2
  apply ContinuousOn.integrableOn_Icc
  fun_prop (disch := exact hu)

-- Closing one endpoint lets us include ties without changing the integral.
private lemma kernel_integral (w t : ℝ) : (∫ u, kernel w t u) = factor w t := by
  unfold kernel factor
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, integral_const_mul]

private lemma kernel_nonneg {w : ℝ} (hw : 0 < w) (t u : ℝ) : 0 ≤ kernel w t u :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg hw.le (exp_pos _).le) _

private lemma kernel_measurable (w : ℝ) : Measurable (fun x : ℝ × ℝ => kernel w x.1 x.2) := by
  simp only [kernel, Set.indicator, Set.mem_Icc]
  exact Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)) (by fun_prop) measurable_const

private def slice (w : Fin (n + 1) → ℝ) (h : ℝ) (i : Fin (n + 1))
    (z : ℝ × (Fin n → ℝ)) : ℝ :=
  if z.1 ∈ Set.Ioc 0 h then
    w i * ∏ j, kernel (w (i.succAbove j)) z.1 (z.2 j)
  else 0

private lemma slice_nonneg {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (h : ℝ) (i : Fin (n + 1)) (z : ℝ × (Fin n → ℝ)) : 0 ≤ slice w h i z := by
  unfold slice
  split
  · exact mul_nonneg (hw i).le (prod_nonneg fun j _ => kernel_nonneg (hw _) _ _)
  · exact le_rfl

private def term (w : ι → ℝ) (i : ι) (t : ℝ) := w i * ∏ j ∈ univ.erase i, factor (w j) t

private lemma term_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) (t : ℝ) :
    0 ≤ term w i t :=
  mul_nonneg (hw i).le (prod_nonneg fun j _ => factor_nonneg (hw j) t)

private lemma term_int {w : ι → ℝ} (hw : ∀ i, 0 < w i) {h : ℝ}
    (hd : IntervalIntegrable (density w) volume 0 h) (i : ι) :
    IntegrableOn (term w i) (Set.Ioc 0 h) := by
  have hm : Measurable (term w i) := measurable_const.mul
    (Finset.measurable_prod _ fun j _ => measurable_factor (w j))
  apply hd.1.integrable.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg hw i t)]
  exact single_le_sum (f := fun j => term w j t) (fun j _ => term_nonneg hw j t) (mem_univ i)

-- With the minimum coordinate fixed, Fubini separates all remaining coordinates.
private lemma slice_inner (w : Fin (n + 1) → ℝ) (h : ℝ) (i : Fin (n + 1)) (t : ℝ) :
    (∫ y, slice w h i (t, y)) = (Set.Ioc 0 h).indicator (term w i) t := by
  by_cases ht : t ∈ Set.Ioc 0 h
  · simp only [slice, ite_eq_left ht, Set.indicator_of_mem ht, term]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
      (fun j : Fin n => kernel (w (i.succAbove j)) t)]
    simp only [kernel_integral]
    rw [Fin.univ_succAbove n i, erase_cons, prod_map, Fin.coe_succAboveEmb]
  · simp [slice, ht]

private lemma slice_int {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {h : ℝ}
    (hd : IntervalIntegrable (density w) volume 0 h) (i : Fin (n + 1)) :
    Integrable (slice w h i) (volume.prod volume) := by
  have hm : Measurable (slice w h i) := by
    unfold slice
    apply Measurable.ite (measurable_fst measurableSet_Ioc) _ measurable_const
    apply measurable_const.mul
    apply Finset.measurable_prod
    intro j _
    exact (kernel_measurable _).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Set.Ioc 0 h
    · simp only [slice, ite_eq_left ht]
      exact (Integrable.fintype_prod (μ := fun _ : Fin n => volume)
        (f := fun j => kernel (w (i.succAbove j)) t)
        (fun _ => kernel_integrable _ ht.1)).const_mul (w i)
    · simp [slice, ht]
  · simp only [Real.norm_eq_abs, abs_of_nonneg (slice_nonneg hw h i _), slice_inner]
    exact (integrable_indicator_iff measurableSet_Ioc).2 (term_int hw hd i)

private def part (w : Fin (n + 1) → ℝ) (h : ℝ) (i : Fin (n + 1)) :=
  slice w h i ∘ MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i

private lemma part_integral {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {h : ℝ}
    (hd : IntervalIntegrable (density w) volume 0 h) (i : Fin (n + 1)) :
    (∫ x, part w h i x) = ∫ t in Set.Ioc 0 h, term w i t := by
  unfold part Function.comp
  rw [(volume_preserving_piFinSuccAbove (fun _ => ℝ) i).integral_comp']
  refine (integral_prod _ (slice_int hw hd i)).trans ?_
  simp only [slice_inner]
  exact integral_indicator measurableSet_Ioc

/-- Box with side lengths 1 / w i. Excluding zero avoids division by zero. -/
def box (w : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.univ.pi (fun i => Set.Ioc 0 (1 / w i))

/-- Sum of the inverse squares divided by their maximum on the positive box. -/
def ratio (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, (univ.inf' univ_nonempty x / x j) ^ 2

private lemma box_measurable (w : Fin (n + 1) → ℝ) : MeasurableSet (box w) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma ratio_measurable : Measurable (ratio (n := n)) := by
  have hm : Continuous (fun x : Fin (n + 1) → ℝ => univ.inf' univ_nonempty x) :=
    Continuous.finset_inf'_apply (f := fun (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) => x j) univ_nonempty
      (fun i _ => continuous_apply i)
  exact Finset.measurable_sum _ fun i _ => (hm.measurable.div (measurable_pi_apply i)).pow_const _

-- Choose one minimiser. Its term alone gives the required value on the box.
private lemma bound_on_box {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    {h : ℝ} (hmax : ∃ j, h = 1 / w j) {x : Fin (n + 1) → ℝ} (hx : x ∈ box w) :
    (∏ i, w i) * exp (ratio x / 2) ≤
      exp (1 / 2) * ∑ i, part w h i x := by
  have hx' : ∀ j, 0 < x j ∧ x j ≤ 1 / w j := fun j => hx j (Set.mem_univ j)
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty x
  have hmin (j) : x i ≤ x j := hi ▸ inf'_le x (mem_univ j)
  have ht : x i ∈ Set.Ioc 0 h := by
    obtain ⟨j, rfl⟩ := hmax
    exact ⟨(hx' i).1, (hmin j).trans (hx' j).2⟩
  have eq : part w h i x =
      w i * ∏ j : Fin n, (w (i.succAbove j) * exp ((x i / x (i.succAbove j)) ^ 2 / 2)) := by
    change slice w h i (x i, fun j => x (i.succAbove j)) = _
    simp only [slice, ite_eq_left ht]
    congr 1
    apply prod_congr rfl
    intro j _
    exact Set.indicator_of_mem (show x (i.succAbove j) ∈ Set.Icc (x i) (1 / w (i.succAbove j))
      from ⟨hmin _, (hx' _).2⟩) _
  calc
    _ = exp (1 / 2) * part w h i x := by
      rw [eq, ratio, hi, Fin.sum_univ_succAbove _ i, div_self (hx' i).1.ne',
        one_pow, add_div, exp_add, Finset.sum_div, Real.exp_sum, Fin.prod_univ_succAbove w i,
        prod_mul_distrib]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => part w h j x)
      (fun j _ => slice_nonneg hw h j _) (mem_univ i)) (exp_pos _).le

/-- For independent T i uniform on (0, 1 / w i], the exponential moment of
sum (min T / T i) ^ 2 at 1 / 2 is at most 11 / 3. The product is the box density. -/
theorem uniform_moment_le {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) :
    IntegrableOn (fun x => exp (ratio x / 2)) (box w) ∧
    (∏ i, w i) * (∫ x in box w, exp (ratio x / 2)) ≤ 11 / 3 := by
  let h := univ.inf' univ_nonempty (fun i => 1 / w i)
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun i => 1 / w i)
  have h0 : 0 ≤ h := by
    change 0 ≤ univ.inf' univ_nonempty (fun i => 1 / w i)
    rw [hj]
    exact one_div_nonneg.mpr (hw j).le
  have hh (i) : h ≤ 1 / w i := inf'_le (fun i => 1 / w i) (mem_univ i)
  obtain ⟨hd, bound⟩ := moment_integral_le hw h0 hh
  have hs (i) : Integrable (part w h i) :=
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) i).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 (slice_int hw hd i)
  let g := fun x => exp (1 / 2) * ∑ i, part w h i x
  have hg : Integrable g :=
    (integrable_finsetSum _ (fun i _ => hs i)).const_mul _
  let f := (box w).indicator (fun x => (∏ i, w i) * exp (ratio x / 2))
  have hp := prod_pos (s := univ) (fun i _ => hw i)
  have hf (x) : 0 ≤ f x := Set.indicator_nonneg
    (fun _ _ => mul_nonneg hp.le (exp_pos _).le) x
  have hfg : f ≤ g := by
    intro x
    by_cases hx : x ∈ box w
    · rw [show f x = _ from Set.indicator_of_mem hx _]
      exact bound_on_box hw ⟨j, hj⟩ hx
    · rw [show f x = 0 from Set.indicator_of_notMem hx _]
      exact mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => slice_nonneg hw h i _)
  have hm : Measurable f :=
    (measurable_const.mul (ratio_measurable.div_const _).exp).indicator (box_measurable w)
  have hfi : Integrable f := hg.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
      exact hfg x)
  constructor
  · have hfi' := (integrable_indicator_iff (box_measurable w)).mp hfi
    unfold IntegrableOn
    simpa only [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] using
      hfi'.integrable.const_mul (∏ i, w i)⁻¹
  · have hcomp := integral_mono hfi hg hfg
    unfold f g at hcomp
    rw [integral_indicator (box_measurable w), integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => hs i)] at hcomp
    refine hcomp.trans ?_
    simp_rw [part_integral hw hd]
    rw [← integral_finsetSum _ (fun i _ => (term_int hw hd i).integrable)]
    rw [intervalIntegral.integral_of_le h0] at bound
    exact bound

end

end Erdos609Moment

#print axioms Erdos609Moment.moment_integral_le
#print axioms Erdos609Moment.uniform_moment_le
