import Definitions.Def_Prove2MeRiveroOscillation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic


/-!
# The sample space of marks

A sample is a sequence of pairs `(w, k)`: a waiting time `w` and the label `k` of the jump which
ends it. The waiting times are exponential of rate one, the labels have the law `labelLaw`, and all
coordinates are independent. Label `0` is the jump `-drop` and label `k ≥ 1` is the jump
`level k = 2 ^ (k ^ 2)`.

The main tool is `measurePreserving_splice`: the first `j` pairs of one sample followed by a second
independent sample is again a sample.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- Sequences of pairs (waiting time, label of the jump). -/
abbrev Sample : Type := ℕ → ℝ × ℕ

/-- `ex x` is `exp x` as an extended nonnegative real. -/
def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_ne_top (x : ℝ) : ex x ≠ ⊤ := ENNReal.ofReal_ne_top

lemma ex_pos (x : ℝ) : 0 < ex x := ENNReal.ofReal_pos.2 (Real.exp_pos _)

lemma ex_ne_zero (x : ℝ) : ex x ≠ 0 := (ex_pos x).ne'

lemma ex_le {x y : ℝ} : ex x ≤ ex y ↔ x ≤ y := by
  rw [ex, ex, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]

lemma ex_lt {x y : ℝ} : ex x < ex y ↔ x < y := by
  rw [← not_le, ex_le, not_le]

lemma ex_mul_ex_neg (x : ℝ) : ex x * ex (-x) = 1 := by rw [← ex_add]; simp

lemma ex_rpow (x z : ℝ) : ex x ^ z = ex (z * x) := by
  rw [ex, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]; rfl

lemma ex_inv (x : ℝ) : (ex x)⁻¹ = ex (-x) := by
  rw [ex, ex, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

@[fun_prop] lemma continuous_ex : Continuous ex :=
  ENNReal.continuous_ofReal.comp Real.continuous_exp

@[fun_prop] lemma measurable_ex : Measurable ex := continuous_ex.measurable

/-- `e^(y) < e^s v` in the form used for the shifted tail. -/
lemma ex_lt_ex_mul {y s : ℝ} {v : ℝ≥0∞} : ex y < ex s * v ↔ ex (y - s) < v := by
  have h : ex y = ex s * ex (y - s) := by rw [← ex_add]; congr 1; ring
  rw [h, ENNReal.mul_lt_mul_iff_right (ex_ne_zero s) (ex_ne_top s)]

/-! ### The law of the labels -/

/-- The size of the negative jump. It is irrational, so the jumps do not lie in a lattice. -/
def drop : ℝ := 32 * √2

/-- The levels `2 ^ (k ^ 2)`. -/
def level (k : ℕ) : ℝ := 2 ^ (k ^ 2)

/-- The jump with label `k`. -/
def jump : ℕ → ℝ
  | 0 => -drop
  | k + 1 => level (k + 1)

lemma drop_ge : 40 ≤ drop := by
  have : (5 / 4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold drop; linarith

lemma level_pos (k : ℕ) : 0 < level k := by unfold level; positivity

lemma jump_of_pos {k : ℕ} (hk : 1 ≤ k) : jump k = level k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

lemma level_mono {k l : ℕ} (h : k ≤ l) : level k ≤ level l :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left h 2)

/-- The real weight `2^(-20) e^(-level k / 2) / level k` of the label `k ≥ 1`. -/
def wt (k : ℕ) : ℝ := (1 / 2) ^ 20 * (level k)⁻¹ * Real.exp (-(level k / 2))

lemma wt_pos (k : ℕ) : 0 < wt k := by have := level_pos k; unfold wt; positivity

/-- The weight of the label `k ≥ 1`. -/
def big (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (wt k)

lemma big_pos (k : ℕ) : 0 < big k := ENNReal.ofReal_pos.2 (wt_pos k)

lemma big_ne_top (k : ℕ) : big k ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The probabilities of the labels. -/
def prob : ℕ → ℝ≥0∞
  | 0 => 1 - ∑' k, big (k + 1)
  | k + 1 => big (k + 1)

lemma prob_of_pos {k : ℕ} (hk : 1 ≤ k) : prob k = big k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

lemma level_inv_le (k : ℕ) : (level (k + 1))⁻¹ ≤ (1 / 2) ^ (k + 1) := by
  rw [level, ← inv_pow, ← one_div]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

lemma tsum_half : ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ (k + 1)) = 1 := by
  have h := (hasSum_geometric_two' 1)
  have h2 : HasSum (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1)) 1 := by
    convert h using 2 with k
    rw [pow_succ, one_div_pow]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h2.summable, h2.tsum_eq,
    ENNReal.ofReal_one]

/-- `2^(-20)` as an extended nonnegative real. -/
def small : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ 20)

lemma tsum_small_level_inv :
    ∑' k, ENNReal.ofReal ((1 / 2) ^ 20 * (level (k + 1))⁻¹) ≤ small := by
  calc _ ≤ ∑' k : ℕ, small * ENNReal.ofReal ((1 / 2) ^ (k + 1)) := by
        refine ENNReal.tsum_le_tsum fun k ↦ ?_
        rw [small, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (level_inv_le k) (by positivity))
    _ = small := by rw [ENNReal.tsum_mul_left, tsum_half, mul_one]

lemma tsum_big_le : ∑' k, big (k + 1) ≤ small := by
  refine le_trans (ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_) tsum_small_level_inv
  have := level_pos (k + 1)
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))

lemma small_le_one : small ≤ 1 := by
  rw [small, ENNReal.ofReal_le_one]; norm_num

lemma tsum_prob : ∑' k, prob k = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact tsub_add_cancel_of_le (tsum_big_le.trans small_le_one)

lemma prob_zero_le : prob 0 ≤ 1 := tsub_le_self

/-- The law of a label. -/
def labelLaw : Measure ℕ := Measure.count.withDensity prob

lemma lintegral_labelLaw (f : ℕ → ℝ≥0∞) : ∫⁻ k, f k ∂labelLaw = ∑' k, prob k * f k := by
  rw [labelLaw, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count]
  rfl

instance : IsProbabilityMeasure labelLaw := by
  constructor
  have := lintegral_labelLaw 1
  simpa [tsum_prob] using this

lemma labelLaw_singleton (k : ℕ) : labelLaw {k} = prob k := by
  rw [← lintegral_indicator_one (measurableSet_singleton k), lintegral_labelLaw,
    tsum_eq_single k (fun l hl ↦ by simp [hl])]
  simp

/-! ### Exponential moments of a jump -/

/-- `∫ exp (z J)` over the labels in `s`. -/
def mom (z : ℝ) (s : Set ℕ) : ℝ≥0∞ :=
  ∫⁻ k, s.indicator (fun k ↦ ex (z * jump k)) k ∂labelLaw

lemma mom_eq (z : ℝ) (s : Set ℕ) :
    mom z s = prob 0 * s.indicator (fun k ↦ ex (z * jump k)) 0 +
      ∑' k, big (k + 1) * s.indicator (fun k ↦ ex (z * jump k)) (k + 1) := by
  rw [mom, lintegral_labelLaw, tsum_eq_zero_add' ENNReal.summable]; rfl

lemma ex_drop_le {z : ℝ} (hz : 1 / 2 ≤ z) : ex (z * jump 0) ≤ small := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : z * jump 0 ≤ -((20 : ℕ) : ℝ) := by
    have := drop_ge
    simp only [jump]; push_cast; nlinarith
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [Real.exp_neg, ← Real.exp_one_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

lemma big_mul_ex (k : ℕ) (z : ℝ) :
    big k * ex (z * level k) =
      ENNReal.ofReal ((1 / 2) ^ 20 * (level k)⁻¹) * ex ((z - 1 / 2) * level k) := by
  have := level_pos k
  rw [big, wt, ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [show ENNReal.ofReal (Real.exp (-(level k / 2))) = ex (-(level k / 2)) from rfl, ← ex_add]
  congr 1; ring

/-- The moment of order `1/2` of the exponential of a jump. -/
lemma mom_half : mom (1 / 2) univ ≤ 2 * small := by
  rw [mom_eq, two_mul]
  refine add_le_add ?_ ?_
  · rw [indicator_univ]
    exact (mul_le_mul' prob_zero_le (ex_drop_le le_rfl)).trans (one_mul _).le
  · refine le_trans (ENNReal.tsum_le_tsum fun k ↦ ?_) tsum_small_level_inv
    rw [indicator_univ, jump_of_pos (by omega), big_mul_ex]
    simp

/-- The exponent used below the level `n`. -/
def expo (n : ℕ) : ℝ := 1 / 2 + (level (n - 1))⁻¹

/-- The moment of order `expo n`, over the labels below `n`. -/
lemma mom_expo {n : ℕ} : mom (expo n) (Iio n) ≤ 4 * small := by
  have h0 := level_pos (n - 1)
  rw [mom_eq, show (4 : ℝ≥0∞) * small = small + small * 3 by ring]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' prob_zero_le ((indicator_le_self (Iio n) (fun k ↦ ex (expo n * jump k))
      0).trans (ex_drop_le ?_))).trans (one_mul _).le
    unfold expo; linarith [inv_pos.2 h0]
  · calc _ ≤ ∑' k, ENNReal.ofReal ((1 / 2) ^ 20 * (level (k + 1))⁻¹) * 3 := by
          refine ENNReal.tsum_le_tsum fun k ↦ ?_
          by_cases hk : k + 1 ∈ Iio n
          · rw [indicator_of_mem hk, jump_of_pos (by omega), big_mul_ex]
            refine mul_le_mul' le_rfl ?_
            have h1 : (expo n - 1 / 2) * level (k + 1) ≤ 1 := by
              have := level_mono (show k + 1 ≤ n - 1 by simp at hk; omega)
              rw [expo, add_sub_cancel_left, inv_mul_le_iff₀ h0]; linarith
            calc ex _ ≤ ex 1 := ex_le.2 h1
              _ ≤ ENNReal.ofReal 3 :=
                ENNReal.ofReal_le_ofReal (Real.exp_one_lt_d9.le.trans (by norm_num))
              _ = 3 := by norm_num
          · rw [indicator_of_notMem hk]; simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_mul' tsum_small_level_inv le_rfl

/-! ### The product measure -/

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- The law of one pair (waiting time, label). -/
def markLaw : Measure (ℝ × ℕ) := (expMeasure 1).prod labelLaw

instance : IsProbabilityMeasure markLaw := by unfold markLaw; infer_instance

/-- The law of the sequence of pairs. -/
def law : Measure Sample := Measure.infinitePi fun _ ↦ markLaw

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The first `j` pairs of `ω` followed by `ω'`. -/
def splice (j : ℕ) (ω ω' : Sample) : Sample := fun i ↦ if i < j then ω i else ω' (i - j)

lemma splice_lt {j i : ℕ} (h : i < j) (ω ω' : Sample) : splice j ω ω' i = ω i := by
  simp [splice, h]

@[simp] lemma splice_add (j i : ℕ) (ω ω' : Sample) : splice j ω ω' (j + i) = ω' i := by
  simp [splice]

@[simp] lemma splice_self (j : ℕ) (ω ω' : Sample) : splice j ω ω' j = ω' 0 :=
  splice_add j 0 ω ω'

lemma measurable_splice (j : ℕ) : Measurable fun p : Sample × Sample ↦ splice j p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i < j
  · simp only [splice, h, ite_true]; fun_prop
  · simp only [splice, h, ite_false]; fun_prop

theorem measurePreserving_splice (j : ℕ) :
    MeasurePreserving (fun p : Sample × Sample ↦ splice j p.1 p.2) (law.prod law) law := by
  refine ⟨measurable_splice j, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply (measurable_splice j) (.pi s.countable_toSet fun i _ ↦ ht i)]
  set s1 := s.filter (· < j)
  set s2 := (s.filter fun i ↦ ¬ i < j).image (· - j)
  have he : (fun p : Sample × Sample ↦ splice j p.1 p.2) ⁻¹' (s : Set ℕ).pi t =
      ((s1 : Set ℕ).pi t) ×ˢ ((s2 : Set ℕ).pi fun i ↦ t (i + j)) := by
    ext ⟨ω, ω'⟩
    simp only [mem_preimage, Set.mem_pi, SetLike.mem_coe, mem_prod, s1, s2, Finset.mem_filter,
      Finset.mem_image, splice]
    constructor
    · refine fun h ↦ ⟨fun i hi ↦ by simpa [hi.2] using h i hi.1, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      have := h i hi.1
      rw [if_neg hi.2] at this
      rwa [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · rintro ⟨h1, h2⟩ i hi
      split_ifs with h
      · exact h1 i ⟨hi, h⟩
      · have := h2 _ ⟨i, ⟨hi, h⟩, rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.1 h)] at this
  rw [he, Measure.prod_prod, law, Measure.infinitePi_pi _ (fun i _ ↦ ht i),
    Measure.infinitePi_pi _ (fun i _ ↦ ht _),
    ← Finset.prod_filter_mul_prod_filter_not s (· < j)]
  congr 1
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hi).2)]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb
    simp only at hab
    omega

/-- Integrate over the first `j` pairs and over the rest separately. -/
theorem lintegral_splice (j : ℕ) {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law = ∫⁻ ω, ∫⁻ ω', f (splice j ω ω') ∂law ∂law := by
  rw [← (measurePreserving_splice j).lintegral_comp hf]
  exact lintegral_prod _ (hf.comp (measurable_splice j)).aemeasurable

/-- The law of the first pair. -/
theorem lintegral_first {f : ℝ → ℕ → ℝ≥0∞} (hf : Measurable fun p : ℝ × ℕ ↦ f p.1 p.2) :
    ∫⁻ ω, f (ω 0).1 (ω 0).2 ∂law = ∫⁻ k, ∫⁻ w, f w k ∂expMeasure 1 ∂labelLaw := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ markLaw) 0).lintegral_comp hf
  refine h.trans ?_
  rw [markLaw, lintegral_prod_symm _ hf.aemeasurable]

lemma lintegral_label (f : ℕ → ℝ≥0∞) : ∫⁻ ω, f (ω 0).2 ∂law = ∫⁻ k, f k ∂labelLaw := by
  rw [lintegral_first (f := fun _ k ↦ f k) ((measurable_of_countable f).comp measurable_snd)]
  simp

lemma lintegral_wait {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0).1 ∂law = ∫⁻ w, f w ∂expMeasure 1 := by
  rw [lintegral_first (f := fun w _ ↦ f w) (hf.comp measurable_fst)]
  simp

/-! ### The skeleton walk -/

/-- The sum of the first `j` jumps. -/
def walk (j : ℕ) (ω : Sample) : ℝ := ∑ i ∈ Finset.range j, jump (ω i).2

/-- The time of the `j`-th jump. -/
def time (j : ℕ) (ω : Sample) : ℝ := ∑ i ∈ Finset.range j, (ω i).1

@[simp] lemma walk_zero (ω : Sample) : walk 0 ω = 0 := by simp [walk]

@[simp] lemma time_zero (ω : Sample) : time 0 ω = 0 := by simp [time]

lemma walk_succ (j : ℕ) (ω : Sample) : walk (j + 1) ω = walk j ω + jump (ω j).2 :=
  Finset.sum_range_succ _ _

lemma time_succ (j : ℕ) (ω : Sample) : time (j + 1) ω = time j ω + (ω j).1 :=
  Finset.sum_range_succ _ _

lemma walk_splice_le {i j : ℕ} (h : i ≤ j) (ω ω' : Sample) :
    walk i (splice j ω ω') = walk i ω :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [splice_lt ((Finset.mem_range.1 hk).trans_le h)]

lemma time_splice_le {i j : ℕ} (h : i ≤ j) (ω ω' : Sample) :
    time i (splice j ω ω') = time i ω :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [splice_lt ((Finset.mem_range.1 hk).trans_le h)]

lemma walk_splice_add (j i : ℕ) (ω ω' : Sample) :
    walk (j + i) (splice j ω ω') = walk j ω + walk i ω' := by
  rw [walk, Finset.sum_range_add, ← walk, walk_splice_le le_rfl]
  simp [walk]

lemma time_splice_add (j i : ℕ) (ω ω' : Sample) :
    time (j + i) (splice j ω ω') = time j ω + time i ω' := by
  rw [time, Finset.sum_range_add, ← time, time_splice_le le_rfl]
  simp [time]

@[fun_prop] lemma measurable_jump : Measurable jump := measurable_of_countable _

@[fun_prop] lemma measurable_walk (j : ℕ) : Measurable (walk j) :=
  Finset.measurable_sum _ fun i _ ↦
    measurable_jump.comp (measurable_snd.comp (measurable_pi_apply i))

@[fun_prop] lemma measurable_time (j : ℕ) : Measurable (time j) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)

/-! ### Products over the first pairs -/

/-- A product of functions of the first `j` pairs times a function of the next waiting time. -/
theorem lintegral_prod_first {f : ℝ → ℕ → ℝ≥0∞} (hf : Measurable fun p : ℝ × ℕ ↦ f p.1 p.2)
    (j : ℕ) :
    ∫⁻ ω, ∏ i ∈ Finset.range j, f (ω i).1 (ω i).2 ∂law =
      (∫⁻ k, ∫⁻ w, f w k ∂expMeasure 1 ∂labelLaw) ^ j := by
  have hm : ∀ i, Measurable fun ω : Sample ↦ f (ω i).1 (ω i).2 := fun i ↦
    hf.comp (measurable_pi_apply i)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [lintegral_splice j (Finset.measurable_fun_prod _ fun i _ ↦ hm i), pow_succ, ← ih,
      ← lintegral_first hf, ← lintegral_mul_const _ (Finset.measurable_fun_prod _ fun i _ ↦ hm i)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_const_mul _ (hm 0)]
    refine lintegral_congr fun ω' ↦ ?_
    rw [Finset.prod_range_succ, splice_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [splice_lt (Finset.mem_range.1 hi)]

end

end RiveroTailOscillation


/-!
# Exponential moments of the skeleton

The variables `ctrl i ω = e^(S_i) (1 + w_i)` dominate the terms of both functionals of the path.
`early s` is their sum over the indices up to and including that of the first label outside `s`. Its
moments of order `z ∈ (0, 1]` are bounded by a geometric series.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

lemma lintegral_exp_mean : ∫⁻ w, ENNReal.ofReal w ∂expMeasure 1 = 1 := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := by unfold exponentialPDF; fun_prop
  have hG := Real.Gamma_eq_integral (s := 2) (by norm_num)
  have hI := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  rw [show Real.Gamma 2 = 1 by simp] at hG
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hm ENNReal.measurable_ofReal,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
  have h1 : ∫⁻ w in Ioi (0 : ℝ), (exponentialPDF 1 * fun w ↦ ENNReal.ofReal w) w = 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    conv_rhs => rw [hG]
    rw [ofReal_integral_eq_lintegral_ofReal hI]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw' : (0 : ℝ) ≤ w := le_of_lt hw
      rw [Pi.mul_apply, exponentialPDF_of_nonneg hw', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      norm_num
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with w hw
      have hw' : (0 : ℝ) ≤ w := le_of_lt hw
      simp only [Pi.zero_apply]; positivity
  have h2 : ∫⁻ w in (Ioi (0 : ℝ))ᶜ, (exponentialPDF 1 * fun w ↦ ENNReal.ofReal w) w = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0), lintegral_zero]
    intro w hw
    simp only [mem_compl_iff, mem_Ioi, not_lt] at hw
    simp [ENNReal.ofReal_of_nonpos hw]
  rw [h1, h2, add_zero]

lemma lintegral_one_add_wait : ∫⁻ ω, (1 + ENNReal.ofReal (ω 0).1) ∂law = 2 := by
  rw [lintegral_wait (f := fun w ↦ 1 + ENNReal.ofReal w) (by fun_prop),
    lintegral_add_left measurable_const, lintegral_exp_mean]
  simp; norm_num

/-- The common bound for the `i`-th terms of the two functionals. -/
def ctrl (i : ℕ) (ω : Sample) : ℝ≥0∞ := ex (walk i ω) * (1 + ENNReal.ofReal (ω i).1)

/-- The indicator that the first `i` labels lie in `s`. -/
def before (s : Set ℕ) (i : ℕ) (ω : Sample) : ℝ≥0∞ :=
  ∏ l ∈ Finset.range i, s.indicator 1 (ω l).2

/-- The sum of the control terms up to and including the first label outside `s`. -/
def early (s : Set ℕ) (ω : Sample) : ℝ≥0∞ := ∑' i, before s i ω * ctrl i ω

@[fun_prop] lemma measurable_ctrl (i : ℕ) : Measurable (ctrl i) := by unfold ctrl; fun_prop

@[fun_prop] lemma measurable_before (s : Set ℕ) (i : ℕ) : Measurable (before s i) :=
  Finset.measurable_fun_prod _ fun l _ ↦
    (measurable_of_countable (s.indicator 1)).comp (measurable_snd.comp (measurable_pi_apply l))

@[fun_prop] lemma measurable_early (s : Set ℕ) : Measurable (early s) :=
  Measurable.tsum fun i ↦ (measurable_before s i).mul (measurable_ctrl i)

lemma before_eq_one {s : Set ℕ} {i : ℕ} {ω : Sample} (h : ∀ l < i, (ω l).2 ∈ s) :
    before s i ω = 1 :=
  Finset.prod_eq_one fun l hl ↦ by simp [h l (Finset.mem_range.1 hl)]

lemma before_eq_zero {s : Set ℕ} {i : ℕ} {ω : Sample} (h : ¬ ∀ l < i, (ω l).2 ∈ s) :
    before s i ω = 0 := by
  push Not at h
  obtain ⟨l, hl, hs⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_range.2 hl) (by simp [hs])

lemma before_le_one (s : Set ℕ) (i : ℕ) (ω : Sample) : before s i ω ≤ 1 := by
  by_cases h : ∀ l < i, (ω l).2 ∈ s
  · rw [before_eq_one h]
  · rw [before_eq_zero h]; exact zero_le_one

lemma before_univ (i : ℕ) (ω : Sample) : before univ i ω = 1 :=
  before_eq_one fun _ _ ↦ mem_univ _

lemma before_splice (s : Set ℕ) {i j : ℕ} (h : i ≤ j) (ω ω' : Sample) :
    before s i (splice j ω ω') = before s i ω :=
  Finset.prod_congr rfl fun l hl ↦ by rw [splice_lt ((Finset.mem_range.1 hl).trans_le h)]

lemma ex_walk (z : ℝ) (i : ℕ) (ω : Sample) :
    ex (z * walk i ω) = ∏ l ∈ Finset.range i, ex (z * jump (ω l).2) := by
  induction i with
  | zero => simp
  | succ i ih => rw [walk_succ, mul_add, ex_add, ih, Finset.prod_range_succ]

/-- The moment of the `i`-th position of the walk on the event that the first `i` labels lie in
`s`. -/
lemma lintegral_before_walk (z : ℝ) (s : Set ℕ) (i : ℕ) :
    ∫⁻ ω, before s i ω * ex (z * walk i ω) ∂law = mom z s ^ i := by
  have h := lintegral_prod_first (f := fun _ k ↦ s.indicator (fun k ↦ ex (z * jump k)) k)
    ((measurable_of_countable (s.indicator fun k ↦ ex (z * jump k))).comp measurable_snd) i
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [mom, ← h]
  refine lintegral_congr fun ω ↦ ?_
  rw [before, ex_walk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  by_cases hl : (ω l).2 ∈ s <;> simp [hl]

lemma lintegral_walk (z : ℝ) (i : ℕ) : ∫⁻ ω, ex (z * walk i ω) ∂law = mom z univ ^ i := by
  rw [← lintegral_before_walk]; simp [before_univ]

lemma tsum_rpow_le (a : ℕ → ℝ≥0∞) {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) :
    (∑' i, a i) ^ z ≤ ∑' i, a i ^ z := by
  have hf : ∀ s : Finset ℕ, (∑ i ∈ s, a i) ^ z ≤ ∑' i, a i ^ z := fun s ↦ by
    refine le_trans ?_ (ENNReal.sum_le_tsum s)
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (by gcongr)
  exact le_of_tendsto' ((ENNReal.continuous_rpow_const (y := z)).tendsto _ |>.comp
    ENNReal.summable.hasSum) hf

/-- The moment bound (3) of the written proof, in a form which also covers the early part. -/
theorem lintegral_early_rpow {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (s : Set ℕ) :
    ∫⁻ ω, early s ω ^ z ∂law ≤ 2 * (1 - mom z s)⁻¹ := by
  calc ∫⁻ ω, early s ω ^ z ∂law
      ≤ ∫⁻ ω, ∑' i, (before s i ω * ctrl i ω) ^ z ∂law :=
        lintegral_mono fun ω ↦ tsum_rpow_le _ h0 h1
    _ = ∑' i, ∫⁻ ω, (before s i ω * ctrl i ω) ^ z ∂law :=
        lintegral_tsum fun i ↦ by fun_prop
    _ ≤ ∑' i, 2 * mom z s ^ i := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        calc ∫⁻ ω, (before s i ω * ctrl i ω) ^ z ∂law
            ≤ ∫⁻ ω, before s i ω * ex (z * walk i ω) * (1 + ENNReal.ofReal (ω i).1) ∂law := by
              refine lintegral_mono fun ω ↦ ?_
              rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ctrl, ENNReal.mul_rpow_of_nonneg _ _ h0.le,
                ex_rpow, ← mul_assoc]
              refine mul_le_mul' (mul_le_mul' ?_ le_rfl) ?_
              · by_cases h : ∀ l < i, (ω l).2 ∈ s
                · simp [before_eq_one h]
                · simp [before_eq_zero h, h0]
              · exact (ENNReal.rpow_le_rpow_of_exponent_le le_self_add h1).trans
                  (ENNReal.rpow_one _).le
          _ = 2 * mom z s ^ i := by
              rw [lintegral_splice i (by fun_prop), ← lintegral_before_walk,
                ← lintegral_one_add_wait, mul_comm, ← lintegral_mul_const _ (by fun_prop)]
              refine lintegral_congr fun ω ↦ ?_
              rw [← lintegral_const_mul _ (by fun_prop)]
              simp only [splice_self, before_splice s le_rfl, walk_splice_le le_rfl]
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

lemma small_le : 4 * small ≤ 2⁻¹ := by
  rw [small, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma inv_one_sub_le {m : ℝ≥0∞} (h : m ≤ 2⁻¹) : (1 - m)⁻¹ ≤ 2 := by
  rw [ENNReal.inv_le_iff_inv_le]
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by simp) h) ?_
  exact (by gcongr : 2⁻¹ + m ≤ 2⁻¹ + 2⁻¹).trans ENNReal.inv_two_add_inv_two.le

lemma lintegral_early_univ : ∫⁻ ω, early univ ω ^ (1 / 2 : ℝ) ∂law ≤ 4 := by
  refine (lintegral_early_rpow (by norm_num) (by norm_num) _).trans ?_
  have := inv_one_sub_le ((mom_half.trans (mul_le_mul' (by norm_num) le_rfl)).trans small_le)
  calc _ ≤ (2 : ℝ≥0∞) * 2 := by gcongr
    _ = 4 := by norm_num

lemma level_ge_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ level k := by
  have := level_mono hk; simpa [level] using this

lemma expo_mem {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ expo n ∧ expo n ≤ 1 := by
  have h2 := level_ge_two (show 1 ≤ n - 1 by omega)
  have h3 : (level (n - 1))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
  have h4 : 0 < (level (n - 1))⁻¹ := inv_pos.2 (level_pos _)
  unfold expo
  constructor <;> norm_num at * <;> linarith

lemma lintegral_early_expo {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ ω, early (Iio n) ω ^ expo n ∂law ≤ 4 := by
  refine (lintegral_early_rpow (by linarith [(expo_mem hn).1]) (expo_mem hn).2 _).trans ?_
  have := inv_one_sub_le (mom_expo (n := n) |>.trans small_le)
  calc _ ≤ (2 : ℝ≥0∞) * 2 := by gcongr
    _ = 4 := by norm_num

/-- The walk tends to `-∞`: `∑ e^(S_i / 2)` has finite expectation. -/
theorem ae_tendsto_walk : ∀ᵐ ω ∂law, Tendsto (fun j ↦ walk j ω) atTop atBot := by
  have h : ∫⁻ ω, ∑' i, ex (1 / 2 * walk i ω) ∂law ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ by fun_prop]
    simp_rw [lintegral_walk]
    rw [ENNReal.tsum_geometric]
    refine ne_top_of_le_ne_top (by simp)
      (inv_one_sub_le ((mom_half.trans (mul_le_mul' (by norm_num) le_rfl)).trans small_le))
  filter_upwards [ae_lt_top (Measurable.tsum fun i ↦ by fun_prop) h] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  refine tendsto_atBot.2 fun c ↦ ?_
  filter_upwards [ht.eventually_lt_const (ex_pos (1 / 2 * c))] with i hi
  have := ex_lt.1 hi
  linarith

end

end RiveroTailOscillation


/-!
# The tail at the levels `2 ^ (n ^ 2) + t`

For a functional `V` of the skeleton which satisfies `IsPathFunctional`, the tail
`P(V > exp (level n + t))`, divided by the probability `big n` of the label `n`, converges to
`profile V t = ∑ⱼ P(e^(S_j) V' > e^t)`, with `V'` independent of `S_j`, as soon as the laws in
the series have no atom at `e^t`. This is formula (5) of the written proof.

The proof splits the sample at the first label `≥ n`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- The properties of the exponential of the supremum and of the exponential functional which are
used in the limit theorem. -/
structure IsPathFunctional (V : Sample → ℝ≥0∞) : Prop where
  measurable : Measurable V
  le_early : ∀ ω, V ω ≤ early univ ω
  lower : ∀ j ω ω', ex (walk j ω) * V ω' ≤ V (splice j ω ω')
  upper : ∀ j ω ω', V (splice j ω ω') ≤ ∑ i ∈ Finset.range j, ctrl i ω + ex (walk j ω) * V ω'

/-- The tail `P(V > e^u)`. -/
def tail (V : Sample → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ := law {ω | ex u < V ω}

/-- The limit profile (4). -/
def profile (V : Sample → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∑' j, ∫⁻ ω, tail V (t - walk j ω) ∂law

variable {V : Sample → ℝ≥0∞}

lemma tail_antitone (V : Sample → ℝ≥0∞) : Antitone (tail V) := fun _ _ h ↦
  measure_mono fun _ hω ↦ (ex_le.2 h).trans_lt hω

@[fun_prop] lemma measurable_tail (V : Sample → ℝ≥0∞) : Measurable (tail V) :=
  (tail_antitone V).measurable

lemma markov_rpow {W : Sample → ℝ≥0∞} (hW : Measurable W) {z : ℝ} (hz : 0 < z) {y : ℝ≥0∞}
    (hy : y ≠ 0) (hy' : y ≠ ⊤) : law {ω | y < W ω} ≤ (y ^ z)⁻¹ * ∫⁻ ω, W ω ^ z ∂law := by
  have h := meas_ge_le_lintegral_div (μ := law) (hW.pow_const z).aemeasurable
    (ε := y ^ z) (by simp [hy, hy']) (by simp [hy, hy'])
  rw [ENNReal.div_eq_inv_mul] at h
  refine le_trans (measure_mono fun ω hω ↦ ?_) h
  exact ENNReal.rpow_le_rpow (le_of_lt hω) hz.le

lemma IsPathFunctional.tail_le (hV : IsPathFunctional V) (u : ℝ) :
    tail V u ≤ 4 * ex (-(u / 2)) := by
  refine (markov_rpow hV.measurable (z := 1 / 2) (by norm_num) (ex_ne_zero u)
    (ex_ne_top u)).trans ?_
  rw [ex_rpow, ex_inv, mul_comm]
  refine mul_le_mul' ((lintegral_mono fun ω ↦ ?_).trans lintegral_early_univ)
    (ex_le.2 (by linarith))
  exact ENNReal.rpow_le_rpow (hV.le_early ω) (by norm_num)

lemma IsPathFunctional.tail_shift_le (hV : IsPathFunctional V) (t s : ℝ) :
    tail V (t - s) ≤ 4 * ex (-(t / 2)) * ex (1 / 2 * s) := by
  refine (hV.tail_le _).trans (le_of_eq ?_)
  rw [mul_assoc, ← ex_add]; congr 2; ring

lemma mom_le : mom (1 / 2) univ ≤ 2⁻¹ :=
  (mom_half.trans (mul_le_mul' (by norm_num) le_rfl)).trans small_le

lemma lintegral_tail_shift_le (hV : IsPathFunctional V) (t : ℝ) (j : ℕ) :
    ∫⁻ ω, tail V (t - walk j ω) ∂law ≤ 4 * ex (-(t / 2)) * mom (1 / 2) univ ^ j := by
  rw [← lintegral_walk, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_mono fun ω ↦ hV.tail_shift_le _ _

lemma tsum_bound_ne_top (t : ℝ) : ∑' j, 4 * ex (-(t / 2)) * mom (1 / 2) univ ^ j ≠ ⊤ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ex_ne_top _))
    (ne_top_of_le_ne_top (by simp) (inv_one_sub_le mom_le))

lemma IsPathFunctional.profile_ne_top (hV : IsPathFunctional V) (t : ℝ) : profile V t ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_bound_ne_top t)
    (ENNReal.tsum_le_tsum fun j ↦ lintegral_tail_shift_le hV t j)

/-- The tail is continuous at points which are not atoms. -/
lemma tendsto_tail (hV : IsPathFunctional V) {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x))
    (hx : law {ω | V ω = ex x} = 0) : Tendsto (fun m ↦ tail V (u m)) atTop (𝓝 (tail V x)) := by
  have hm := hV.measurable
  have hc : Tendsto (fun m ↦ ex (u m)) atTop (𝓝 (ex x)) := (continuous_ex.tendsto x).comp hu
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
    (measurableSet_lt measurable_const hm) (fun m ↦ measurableSet_lt measurable_const hm) ?_
  have hne : ∀ᵐ ω ∂law, V ω ≠ ex x := by rw [ae_iff]; simpa using hx
  filter_upwards [hne] with ω hω
  rcases lt_or_gt_of_ne hω with h | h
  · filter_upwards [hc.eventually_const_lt h] with m hm
    exact iff_of_false hm.le.not_gt h.le.not_gt
  · filter_upwards [hc.eventually_lt_const h] with m hm
    exact iff_of_true hm h

/-- The profile is continuous at points where the laws of its series have no atoms. -/
lemma tendsto_profile (hV : IsPathFunctional V) {t : ℝ}
    (ht : ∀ j, ∀ᵐ ω ∂law, law {ω' | V ω' = ex (t - walk j ω)} = 0) :
    Tendsto (fun m : ℕ ↦ profile V (t - 1 / ((m : ℝ) + 1))) atTop (𝓝 (profile V t)) := by
  have hu : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbd : ∀ (m : ℕ) (s : ℝ), tail V (t - 1 / ((m : ℝ) + 1) - s) ≤ tail V (t - 1 - s) := by
    intro m s
    refine tail_antitone V ?_
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  unfold profile
  simp_rw [← lintegral_count]
  refine tendsto_lintegral_of_dominated_convergence
    (fun j ↦ ∫⁻ ω, tail V (t - 1 - walk j ω) ∂law) (fun _ ↦ measurable_of_countable _)
    (fun m ↦ ae_of_all _ fun j ↦ lintegral_mono fun ω ↦ hbd m _) ?_ (ae_of_all _ fun j ↦ ?_)
  · rw [lintegral_count]; exact hV.profile_ne_top (t - 1)
  · refine tendsto_lintegral_of_dominated_convergence
      (fun ω ↦ tail V (t - 1 - walk j ω)) (fun _ ↦ by fun_prop)
      (fun m ↦ ae_of_all _ fun ω ↦ hbd m _) ?_ ?_
    · exact ne_top_of_le_ne_top (hV.profile_ne_top (t - 1))
        (ENNReal.le_tsum (f := fun j ↦ ∫⁻ ω, tail V (t - 1 - walk j ω) ∂law) j)
    · filter_upwards [ht j] with ω hω
      refine tendsto_tail hV ?_ hω
      simpa using (hu.const_sub t).sub_const (walk j ω)

/-! ### Splitting at the first label at least `n` -/

/-- The first label `≥ n` has index `j`. -/
def firstAt (n j : ℕ) : Set Sample := {ω | (∀ i < j, (ω i).2 ∈ Iio n) ∧ (ω j).2 ∈ Ici n}

lemma firstAt_indicator (n j : ℕ) (ω : Sample) :
    (firstAt n j).indicator 1 ω = before (Iio n) j ω * (Ici n).indicator 1 (ω j).2 := by
  by_cases h : ∀ i < j, (ω i).2 ∈ Iio n
  · by_cases h2 : (ω j).2 ∈ Ici n
    · rw [indicator_of_mem (show ω ∈ firstAt n j from ⟨h, h2⟩), before_eq_one h,
        indicator_of_mem h2]
      simp
    · rw [indicator_of_notMem (fun h' ↦ h2 h'.2), indicator_of_notMem h2, mul_zero]
  · rw [indicator_of_notMem (fun h' ↦ h h'.1), before_eq_zero h, zero_mul]

lemma measurableSet_firstAt (n j : ℕ) : MeasurableSet (firstAt n j) := by
  have h : ∀ (i : ℕ) (s : Set ℕ), MeasurableSet {ω : Sample | (ω i).2 ∈ s} := fun i s ↦
    (measurable_snd.comp (measurable_pi_apply i)) (.of_discrete (s := s))
  have he : firstAt n j = (⋂ i ∈ Finset.range j, {ω : Sample | (ω i).2 ∈ Iio n}) ∩
      {ω | (ω j).2 ∈ Ici n} := by
    ext ω; simp [firstAt]
  rw [he]
  exact (Finset.measurableSet_biInter _ fun i _ ↦ h i _).inter (h j _)

lemma pairwise_disjoint_firstAt (n : ℕ) : Pairwise fun i j ↦ Disjoint (firstAt n i) (firstAt n j) := by
  have key : ∀ i j, i < j → Disjoint (firstAt n i) (firstAt n j) := fun i j hij ↦
    Set.disjoint_left.2 fun ω h1 h2 ↦ by
      have := h1.2; have := h2.1 i hij; simp at *; omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma firstAt_splice {n j : ℕ} {ω ω' : Sample} :
    splice (j + 1) ω ω' ∈ firstAt n j ↔ ω ∈ firstAt n j := by
  simp only [firstAt, mem_ofPred_eq, splice_lt (Nat.lt_succ_self j)]
  refine and_congr_left fun _ ↦ forall₂_congr fun i hi ↦ ?_
  rw [splice_lt (hi.trans (Nat.lt_succ_self j))]

/-- Almost surely some label is at least `n`. -/
lemma ae_exists_firstAt {n : ℕ} (hn : 1 ≤ n) : ∀ᵐ ω ∂law, ∃ j, ω ∈ firstAt n j := by
  have hlt : labelLaw (Iio n) < 1 := by
    have h1 : labelLaw (Iio n) + labelLaw {n} ≤ 1 := by
      rw [← measure_union (by simp) (measurableSet_singleton n)]; exact prob_le_one
    rw [labelLaw_singleton, prob_of_pos hn] at h1
    exact (ENNReal.lt_add_right (measure_ne_top _ _) (big_pos n).ne').trans_le h1
  have hle : ∀ j, law {ω | ¬ ∃ j, ω ∈ firstAt n j} ≤ labelLaw (Iio n) ^ j := fun j ↦ by
    have hm := lintegral_before_walk 0 (Iio n) j
    simp only [zero_mul, ex_zero, mul_one, mom] at hm
    rw [show (fun _ : ℕ ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      lintegral_indicator_one (measurableSet_Iio (a := n))] at hm
    rw [← hm]
    refine meas_le_lintegral₀ (by fun_prop) fun ω hω ↦ (before_eq_one ?_).ge
    intro l _
    simp only [mem_ofPred_eq, not_exists] at hω
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      by_contra h
      exact hω l ⟨fun i hi ↦ ih i hi (by omega), by simpa using h⟩
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
    zero_le

/-- The contribution of the first label `≥ n` at the index `j`, with a fresh functional after it. -/
def late (V : Sample → ℝ≥0∞) (n j : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (firstAt n j).indicator 1 ω * tail V (y - walk (j + 1) ω) ∂law

lemma lintegral_firstAt_splice {n j : ℕ} {A : Set Sample} (hA : MeasurableSet A) :
    law (firstAt n j ∩ A) =
      ∫⁻ ω, (firstAt n j).indicator 1 ω * law {ω' | splice (j + 1) ω ω' ∈ A} ∂law := by
  have hf := measurableSet_firstAt n j
  rw [← lintegral_indicator_one (hf.inter hA),
    lintegral_splice (j + 1) (measurable_one.indicator (hf.inter hA))]
  refine lintegral_congr fun ω ↦ ?_
  have hs : Measurable (splice (j + 1) ω) := (measurable_splice (j + 1)).comp measurable_prodMk_left
  rw [show {ω' | splice (j + 1) ω ω' ∈ A} = splice (j + 1) ω ⁻¹' A from rfl,
    ← lintegral_indicator_one (hs hA), ← lintegral_const_mul _ (measurable_one.indicator (hs hA))]
  refine lintegral_congr fun ω' ↦ ?_
  by_cases h1 : ω ∈ firstAt n j
  · by_cases h2 : ω' ∈ splice (j + 1) ω ⁻¹' A
    · have h3 : splice (j + 1) ω ω' ∈ firstAt n j ∩ A := ⟨firstAt_splice.2 h1, h2⟩
      rw [indicator_of_mem h3, indicator_of_mem h1, indicator_of_mem h2]
      simp
    · rw [indicator_of_notMem (fun h ↦ h2 h.2), indicator_of_notMem h2, mul_zero]
  · rw [indicator_of_notMem (fun h ↦ h1 (firstAt_splice.1 h.1)), indicator_of_notMem h1, zero_mul]

lemma tsum_late_le (hV : IsPathFunctional V) (n : ℕ) (y : ℝ) :
    ∑' j, late V n j y ≤ tail V y := by
  have hA : MeasurableSet {ω | ex y < V ω} := measurableSet_lt measurable_const hV.measurable
  calc _ ≤ ∑' j, law (firstAt n j ∩ {ω | ex y < V ω}) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        rw [lintegral_firstAt_splice hA]
        refine lintegral_mono fun ω ↦ mul_le_mul' le_rfl (measure_mono fun ω' hω' ↦ ?_)
        exact (ex_lt_ex_mul.2 hω').trans_le (hV.lower _ _ _)
    _ = law (⋃ j, firstAt n j ∩ {ω | ex y < V ω}) := by
        refine (measure_iUnion (fun i j hij ↦ ?_)
          fun j ↦ (measurableSet_firstAt n j).inter hA).symm
        exact (pairwise_disjoint_firstAt n hij).mono inter_subset_left inter_subset_left
    _ ≤ _ := measure_mono (iUnion_subset fun j ↦ inter_subset_right)

lemma sum_ctrl_le_early {n j : ℕ} {ω ω' : Sample} (h : ω ∈ firstAt n j) :
    ∑ i ∈ Finset.range (j + 1), ctrl i ω ≤ early (Iio n) (splice (j + 1) ω ω') := by
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (ENNReal.sum_le_tsum (Finset.range (j + 1)))
  have hi' : i < j + 1 := Finset.mem_range.1 hi
  rw [before_splice _ hi'.le, before_eq_one (fun l hl ↦ h.1 l (by omega)), one_mul, ctrl, ctrl,
    walk_splice_le hi'.le, splice_lt hi']

lemma tail_le_add_tsum_late (hV : IsPathFunctional V) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) {η : ℝ}
    (hη : 0 < η) :
    tail V y ≤ law {ω | ENNReal.ofReal (1 - Real.exp (-η)) * ex y < early (Iio n) ω} +
      ∑' j, late V n j (y - η) := by
  set E := {ω | ENNReal.ofReal (1 - Real.exp (-η)) * ex y < early (Iio n) ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_early _)
  have hB : MeasurableSet {ω | ex y < V ω} := measurableSet_lt measurable_const hV.measurable
  have hA := hB.diff hE
  have hsplit : ex y = ENNReal.ofReal (1 - Real.exp (-η)) * ex y + ex (y - η) := by
    rw [show y - η = -η + y by ring, ex_add, ← add_mul, ex, ex,
      ← ENNReal.ofReal_add (by simp [hη.le]) (Real.exp_pos _).le]
    simp
  calc tail V y ≤ law (E ∪ ⋃ j, firstAt n j ∩ ({ω | ex y < V ω} \ E)) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_exists_firstAt hn] with ω ⟨j, hj⟩ hω
        by_cases h : ω ∈ E
        · exact Or.inl h
        · exact Or.inr (mem_iUnion.2 ⟨j, hj, hω, h⟩)
    _ ≤ law E + ∑' j, law (firstAt n j ∩ ({ω | ex y < V ω} \ E)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ _ := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun j ↦ ?_)
        rw [lintegral_firstAt_splice hA]
        refine lintegral_mono fun ω ↦ ?_
        by_cases h : ω ∈ firstAt n j
        · refine mul_le_mul' le_rfl (measure_mono fun ω' hω' ↦ ?_)
          rw [mem_ofPred_eq, ← ex_lt_ex_mul]
          by_contra hc
          have h1 : early (Iio n) (splice (j + 1) ω ω') ≤ _ := not_lt.1 hω'.2
          have h2 := (hV.upper (j + 1) ω ω').trans
            (add_le_add ((sum_ctrl_le_early h).trans h1) (not_lt.1 hc))
          rw [← hsplit] at h2
          exact absurd hω'.1 h2.not_gt
        · rw [indicator_of_notMem h, zero_mul, zero_mul]

/-- The sum over the label which exceeds the cutoff. -/
lemma late_eq (V : Sample → ℝ≥0∞) (n j : ℕ) (y : ℝ) :
    late V n j y = ∫⁻ ω, before (Iio n) j ω *
      ∑' k, prob k * ((Ici n).indicator 1 k * tail V (y - walk j ω - jump k)) ∂law := by
  have hm : Measurable fun ω ↦ (firstAt n j).indicator 1 ω * tail V (y - walk (j + 1) ω) :=
    (measurable_one.indicator (measurableSet_firstAt n j)).mul (by fun_prop)
  rw [late, lintegral_splice j hm]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_labelLaw, ← lintegral_label, ← lintegral_const_mul]
  · refine lintegral_congr fun ω' ↦ ?_
    rw [firstAt_indicator, before_splice _ le_rfl, splice_self, walk_succ, walk_splice_le le_rfl,
      splice_self, mul_assoc, sub_sub]
  · exact (measurable_of_countable (fun k ↦ (Ici n).indicator 1 k *
      tail V (y - walk j ω - jump k))).comp (measurable_snd.comp (measurable_pi_apply 0))

/-- The relative weight of the labels above `n`. -/
def rest (n : ℕ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (level n * (level (i + (n + 1)))⁻¹)

lemma rest_le (n : ℕ) : rest n ≤ ENNReal.ofReal ((1 / 2) ^ n) := by
  calc rest n ≤ ∑' i : ℕ, ENNReal.ofReal ((1 / 2) ^ n) * ENNReal.ofReal ((1 / 2) ^ (i + 1)) := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← pow_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : level (i + (n + 1)) = level n * 2 ^ (2 * n * (i + 1) + (i + 1) ^ 2) := by
          rw [level, level, ← pow_add]; congr 1; ring
        have h0 := (level_pos n).ne'
        rw [h1, mul_inv, mul_inv_cancel_left₀ h0, ← inv_pow, ← one_div]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_half, mul_one]

lemma big_mul_shift (n k : ℕ) (t : ℝ) :
    big k * ex (-((level n + t - level k) / 2)) =
      big n * (ex (-(t / 2)) * ENNReal.ofReal (level n * (level k)⁻¹)) := by
  have h0 := level_pos n
  have h1 := level_pos k
  rw [big, big, ex, ex, ← ENNReal.ofReal_mul (wt_pos k).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (wt_pos n).le]
  congr 1
  rw [wt, wt,
    show -((level n + t - level k) / 2) = level k / 2 + (-(level n / 2) + -(t / 2)) by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg (level k / 2)]
  have := (Real.exp_pos (level k / 2)).ne'
  field_simp

lemma sum_labels_le (hV : IsPathFunctional V) {n : ℕ} (hn : 1 ≤ n) (t s : ℝ) :
    ∑' k, prob k * ((Ici n).indicator 1 k * tail V (level n + t - s - jump k)) ≤
      big n * (tail V (t - s) + 4 * ex (-(t / 2)) * ex (1 / 2 * s) * rest n) := by
  rw [← Summable.sum_add_tsum_nat_add' (k := n + 1) ENNReal.summable, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · rw [prob_of_pos hn, indicator_of_mem (by simp), jump_of_pos hn, Pi.one_apply, one_mul]
      refine mul_le_mul' le_rfl (le_of_eq ?_)
      congr 1; ring
    · intro k hk
      rw [indicator_of_notMem (by simpa using hk)]; simp
  · rw [rest, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    set k := i + (n + 1)
    rw [prob_of_pos (by omega), jump_of_pos (by omega)]
    calc _ ≤ big k * (1 * (4 * ex (-((level n + t - level k) / 2)) * ex (1 / 2 * s))) := by
          refine mul_le_mul' le_rfl (mul_le_mul' (indicator_le_self _ _ _) ?_)
          refine le_trans (le_of_eq ?_) (hV.tail_shift_le (level n + t - level k) s)
          congr 1; ring
      _ = 4 * ex (1 / 2 * s) * (big k * ex (-((level n + t - level k) / 2))) := by ring
      _ = _ := by rw [big_mul_shift]; ring

lemma le_sum_labels {n : ℕ} (hn : 1 ≤ n) (t s : ℝ) :
    big n * tail V (t - s) ≤
      ∑' k, prob k * ((Ici n).indicator 1 k * tail V (level n + t - s - jump k)) := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  rw [prob_of_pos hn, indicator_of_mem (by simp), jump_of_pos hn, Pi.one_apply, one_mul]
  congr 2; ring

lemma tsum_late_upper (hV : IsPathFunctional V) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∑' j, late V n j (level n + t) ≤
      big n * (profile V t + 8 * ex (-(t / 2)) * rest n) := by
  calc _ ≤ ∑' j, big n * (∫⁻ ω, tail V (t - walk j ω) ∂law +
        4 * ex (-(t / 2)) * rest n * mom (1 / 2) univ ^ j) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        rw [late_eq, ← lintegral_walk, ← lintegral_const_mul _ (by fun_prop),
          ← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun ω ↦ ?_
        refine (mul_le_mul' (before_le_one _ _ _) (sum_labels_le hV hn _ _)).trans (le_of_eq ?_)
        ring
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
        calc _ ≤ 4 * ex (-(t / 2)) * rest n * 2 := mul_le_mul' le_rfl (inv_one_sub_le mom_le)
          _ = _ := by ring

/-- The profile restricted to paths with labels below `n`. -/
def cutProfile (V : Sample → ℝ≥0∞) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' j, ∫⁻ ω, before (Iio n) j ω * tail V (t - walk j ω) ∂law

lemma tsum_late_lower {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    big n * cutProfile V n t ≤ ∑' j, late V n j (level n + t) := by
  rw [cutProfile, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  rw [late_eq, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun ω ↦ ?_
  calc _ = before (Iio n) j ω * (big n * tail V (t - walk j ω)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (le_sum_labels hn _ _)

lemma tendsto_cutProfile (V : Sample → ℝ≥0∞) (t : ℝ) :
    Tendsto (fun n ↦ cutProfile V n t) atTop (𝓝 (profile V t)) := by
  have hmono : ∀ j ω, Monotone fun n ↦ before (Iio n) j ω := fun j ω n n' h ↦
    Finset.prod_le_prod (fun l _ ↦ zero_le) fun l _ ↦
      indicator_le_indicator_of_subset (Iio_subset_Iio h) (fun _ ↦ zero_le) _
  unfold cutProfile profile
  simp_rw [← lintegral_count]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (ae_of_all _ fun j n n' h ↦ lintegral_mono fun ω ↦ mul_le_mul' (hmono j ω h) le_rfl)
    (ae_of_all _ fun j ↦ ?_)
  refine lintegral_tendsto_of_tendsto_of_monotone (fun _ ↦ by fun_prop)
    (ae_of_all _ fun ω n n' h ↦ mul_le_mul' (hmono j ω h) le_rfl) (ae_of_all _ fun ω ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (∑ i ∈ Finset.range j, (ω i).2)] with n hn
  rw [before_eq_one, one_mul]
  exact fun l hl ↦ (Finset.single_le_sum (f := fun i ↦ (ω i).2) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.2 hl)).trans_lt hn

/-! ### The early part is negligible -/

lemma pow_aux (n : ℕ) : (n + 1) ^ 2 + (n + 1) ≤ 2 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    rw [h]; nlinarith

lemma level_mul_exp_le {n : ℕ} (hn : 1 ≤ n) :
    level n * Real.exp (-(level n * (level (n - 1))⁻¹)) ≤ Real.exp (-n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : level (n + 1) * (level (n + 1 - 1))⁻¹ = 2 ^ (2 * n + 1) := by
    rw [Nat.add_sub_cancel, level, level, show (n + 1) ^ 2 = 2 * n + 1 + n ^ 2 by ring, pow_add,
      mul_inv_cancel_right₀ (by positivity)]
  have h2 : level (n + 1) ≤ Real.exp (((n + 1) ^ 2 : ℕ)) := by
    rw [level, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have h3 : (((n + 1) ^ 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * n + 1) := by
    exact_mod_cast pow_aux n
  rw [h1]
  calc _ ≤ Real.exp (((n + 1) ^ 2 : ℕ)) * Real.exp (-2 ^ (2 * n + 1)) := by gcongr
    _ = Real.exp ((((n + 1) ^ 2 : ℕ) : ℝ) + -2 ^ (2 * n + 1)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The early part exceeds a fixed multiple of `e^(level n + t)` with probability `o (big n)`. -/
lemma early_negligible {n : ℕ} (hn : 2 ≤ n) (t : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    law {ω | ENNReal.ofReal δ * ex (level n + t) < early (Iio n) ω} ≤
      big n * (ENNReal.ofReal (4 * 2 ^ 20 * δ⁻¹ * Real.exp |t|) * ex (-n)) := by
  obtain ⟨hz1, hz2⟩ := expo_mem hn
  set z := expo n
  have hz0 : 0 < z := by linarith
  have hb := level_pos n
  have hδ : δ = Real.exp (Real.log δ) := (Real.exp_log h0).symm
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos h0.le h1
  have hy : ENNReal.ofReal δ * ex (level n + t) = ex (Real.log δ + (level n + t)) := by
    rw [ex_add (Real.log δ), show ex (Real.log δ) = ENNReal.ofReal δ by rw [ex, ← hδ]]
  rw [hy]
  refine (markov_rpow (measurable_early _) hz0 (ex_ne_zero _) (ex_ne_top _)).trans ?_
  refine (mul_le_mul' le_rfl (lintegral_early_expo hn)).trans ?_
  rw [ex_rpow, ex_inv, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, big, ex, ex,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (wt_pos n).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hzl : z * level n = level n / 2 + level n * (level (n - 1))⁻¹ := by
    simp only [z, expo]; ring
  have e1 : Real.exp (-(z * (Real.log δ + (level n + t)))) ≤
      δ⁻¹ * Real.exp |t| * (Real.exp (-(level n / 2)) *
        Real.exp (-(level n * (level (n - 1))⁻¹))) := by
    rw [← Real.exp_add, show δ⁻¹ = Real.exp (-Real.log δ) by rw [Real.exp_neg, ← hδ],
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h2 : -(z * t) ≤ |t| := by
      have := neg_abs_le t; have := abs_nonneg t; nlinarith
    have h3 : -(z * Real.log δ) ≤ -Real.log δ := by nlinarith
    nlinarith
  have e2 : Real.exp (-(level n * (level (n - 1))⁻¹)) ≤ (level n)⁻¹ * Real.exp (-n) := by
    rw [le_inv_mul_iff₀ hb]; exact level_mul_exp_le (by omega)
  calc _ ≤ δ⁻¹ * Real.exp |t| * (Real.exp (-(level n / 2)) *
        ((level n)⁻¹ * Real.exp (-n))) * 4 := by
        refine mul_le_mul_of_nonneg_right (e1.trans ?_) (by norm_num)
        gcongr
    _ = _ := by rw [wt]; ring

/-- Formula (5) of the written proof. -/
theorem tendsto_tail_div (hV : IsPathFunctional V) {t : ℝ}
    (ht : ∀ j, ∀ᵐ ω ∂law, law {ω' | V ω' = ex (t - walk j ω)} = 0) :
    Tendsto (fun n ↦ tail V (level n + t) / big n) atTop (𝓝 (profile V t)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [(tendsto_cutProfile V t).eventually_const_lt hc, eventually_ge_atTop 1]
      with n h1 hn
    refine h1.trans_le ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (big_pos n).ne') (Or.inl (big_ne_top n)), mul_comm]
    exact (tsum_late_lower hn t).trans (tsum_late_le hV n _)
  · obtain ⟨m, hm⟩ := ((tendsto_profile hV ht).eventually_lt_const hc).exists
    set η : ℝ := 1 / ((m : ℝ) + 1)
    have hη : 0 < η := by positivity
    set δ : ℝ := 1 - Real.exp (-η)
    have hδ0 : 0 < δ := by
      have : Real.exp (-η) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      simp only [δ]; linarith
    have hδ1 : δ ≤ 1 := by simp only [δ]; linarith [Real.exp_pos (-η)]
    set C1 := ENNReal.ofReal (4 * 2 ^ 20 * δ⁻¹ * Real.exp |t|)
    set C2 := 8 * ex (-((t - η) / 2))
    have hC2 : C2 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ex_ne_top _)
    have l1 : Tendsto (fun n : ℕ ↦ ex (-n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ Real.exp (-n)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp this
      rw [ENNReal.ofReal_zero] at h
      exact h
    have l2 : Tendsto rest atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp this
      rw [ENNReal.ofReal_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) rest_le
    have hlim : Tendsto (fun n : ℕ ↦ C1 * ex (-n) + (profile V (t - η) + C2 * rest n)) atTop
        (𝓝 (profile V (t - η))) := by
      have h1 := ENNReal.Tendsto.const_mul (a := C1) l1 (Or.inr ENNReal.ofReal_ne_top)
      have h2 := ENNReal.Tendsto.const_mul (a := C2) l2 (Or.inr hC2)
      simpa using h1.add (tendsto_const_nhds.add h2)
    filter_upwards [hlim.eventually_lt_const hm, eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    refine ENNReal.div_le_of_le_mul' ?_
    rw [mul_add]
    have hn1 : 1 ≤ n := le_trans one_le_two hn
    refine (tail_le_add_tsum_late hV hn1 _ hη).trans (add_le_add ?_ ?_)
    · exact early_negligible hn t hδ0 hδ1
    · rw [add_sub_assoc]; exact tsum_late_upper hV hn1 _

end

end RiveroTailOscillation


/-!
# The two functionals of the skeleton

`supV` is the exponential of the supremum of the walk and `intV` is the exponential functional
`∑ e^(S_j) w_j`. Both satisfy the hypotheses of `tendsto_tail_div` at `t = -1` and `t = 1`, and the
two profiles are compared there.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- The exponential of the supremum of the walk. -/
def supV (ω : Sample) : ℝ≥0∞ := ⨆ j, ex (walk j ω)

/-- The exponential functional. -/
def intV (ω : Sample) : ℝ≥0∞ := ∑' j, ex (walk j ω) * ENNReal.ofReal (ω j).1

lemma early_univ (ω : Sample) : early univ ω = ∑' i, ctrl i ω := by
  simp [early, before_univ]

lemma ctrl_splice {i j : ℕ} (h : i < j) (ω ω' : Sample) : ctrl i (splice j ω ω') = ctrl i ω := by
  rw [ctrl, ctrl, walk_splice_le h.le, splice_lt h]

lemma ex_walk_le_ctrl (i : ℕ) (ω : Sample) : ex (walk i ω) ≤ ctrl i ω :=
  le_mul_of_one_le_right zero_le le_self_add

lemma isPathFunctional_supV : IsPathFunctional supV where
  measurable := Measurable.iSup fun j ↦ by fun_prop
  le_early ω := by
    rw [early_univ]
    exact iSup_le fun j ↦ (ex_walk_le_ctrl j ω).trans
      (ENNReal.le_tsum (f := fun i ↦ ctrl i ω) j)
  lower j ω ω' := by
    rw [supV, ENNReal.mul_iSup]
    refine iSup_le fun i ↦ ?_
    rw [← ex_add, ← walk_splice_add]
    exact le_iSup (fun i ↦ ex (walk i (splice j ω ω'))) (j + i)
  upper j ω ω' := by
    refine iSup_le fun i ↦ ?_
    rcases lt_or_ge i j with h | h
    · rw [walk_splice_le h.le]
      exact ((ex_walk_le_ctrl i ω).trans (Finset.single_le_sum (f := fun i ↦ ctrl i ω)
        (fun _ _ ↦ zero_le) (Finset.mem_range.2 h))).trans le_self_add
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [walk_splice_add, ex_add]
      exact (mul_le_mul' le_rfl (le_iSup (fun i ↦ ex (walk i ω')) k)).trans le_add_self

lemma intV_splice (j : ℕ) (ω ω' : Sample) : intV (splice j ω ω') =
    ∑ i ∈ Finset.range j, ex (walk i ω) * ENNReal.ofReal (ω i).1 + ex (walk j ω) * intV ω' := by
  rw [intV, ← Summable.sum_add_tsum_nat_add' (k := j) ENNReal.summable]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [walk_splice_le hi'.le, splice_lt hi']
  · rw [intV, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [add_comm i j, walk_splice_add, splice_add, ex_add, mul_assoc]

lemma isPathFunctional_intV : IsPathFunctional intV where
  measurable := Measurable.tsum fun j ↦ by fun_prop
  le_early ω := by
    rw [early_univ]
    exact ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl le_add_self
  lower j ω ω' := by rw [intV_splice]; exact le_add_self
  upper j ω ω' := by
    rw [intV_splice]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl le_add_self) le_rfl

/-! ### No atoms -/

lemma expMeasure_nonpos : expMeasure 1 (Iic 0) = 0 := by
  have h := ofReal_cdf (expMeasure 1) 0
  rw [cdf_expMeasure_eq one_pos] at h
  simpa using h.symm

lemma expMeasure_Ioi {x : ℝ} (hx : 0 ≤ x) : expMeasure 1 (Ioi x) = ex (-x) := by
  have h := ofReal_cdf (expMeasure 1) x
  rw [cdf_expMeasure_eq one_pos, if_pos hx, one_mul] at h
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by simp [hx]), sub_sub_cancel]; rfl

instance : NullSingletonClass (expMeasure 1) := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [hd]; infer_instance

/-- The exponential functional has no atom at a positive finite point. -/
lemma intV_no_atom (y : ℝ) : law {ω | intV ω = ex y} = 0 := by
  have hm := isPathFunctional_intV.measurable
  have hA : MeasurableSet {ω | intV ω = ex y} := hm (measurableSet_singleton _)
  have key : ∀ c : ℝ≥0∞, expMeasure 1 {w | ENNReal.ofReal w + c = ex y} = 0 := fun c ↦ by
    refine measure_mono_null (t := Iic 0 ∪ {(ex y - c).toReal}) (fun w hw ↦ ?_)
      (measure_union_null expMeasure_nonpos (measure_singleton _))
    rcases le_or_gt w 0 with h | h
    · exact Or.inl h
    · right
      have hc : c ≠ ⊤ := ne_top_of_le_ne_top (ex_ne_top y) (le_add_self.trans (le_of_eq hw))
      rw [mem_singleton_iff, ← show ENNReal.ofReal w + c = ex y from hw,
        ENNReal.add_sub_cancel_right hc, ENNReal.toReal_ofReal h.le]
  rw [← lintegral_indicator_one hA, lintegral_splice 1 (measurable_one.indicator hA),
    lintegral_lintegral_swap
      (f := fun ω ω' ↦ {ω | intV ω = ex y}.indicator 1 (splice 1 ω ω'))
      ((measurable_one.indicator hA).comp (measurable_splice 1)).aemeasurable]
  refine (lintegral_congr fun ω' ↦ ?_).trans lintegral_zero
  have he : ∀ ω, {ω | intV ω = ex y}.indicator (1 : Sample → ℝ≥0∞) (splice 1 ω ω') =
      {p : ℝ × ℕ | ENNReal.ofReal p.1 + ex (jump p.2) * intV ω' = ex y}.indicator 1
        ((ω 0).1, (ω 0).2) := fun ω ↦ by
    have : intV (splice 1 ω ω') = ENNReal.ofReal (ω 0).1 + ex (jump (ω 0).2) * intV ω' := by
      rw [intV_splice]; simp [walk]
    simp only [indicator, mem_ofPred_eq, this, Pi.one_apply]
  have hs : MeasurableSet {p : ℝ × ℕ | ENNReal.ofReal p.1 + ex (jump p.2) * intV ω' = ex y} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  simp_rw [he]
  rw [lintegral_first (f := fun w k ↦ {p : ℝ × ℕ | ENNReal.ofReal p.1 + ex (jump p.2) * intV ω' =
    ex y}.indicator 1 (w, k)) (measurable_one.indicator hs)]
  refine (lintegral_congr fun k ↦ ?_).trans lintegral_zero
  have hk : MeasurableSet {w | ENNReal.ofReal w + ex (jump k) * intV ω' = ex y} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (lintegral_indicator_one hk).trans (key _)

/-- Every position of the walk is an even integer minus a multiple of `drop`. -/
lemma walk_form (j : ℕ) (ω : Sample) : ∃ a c : ℕ, walk j ω = 2 * a - c * drop := by
  induction j with
  | zero => exact ⟨0, 0, by simp⟩
  | succ j ih =>
    obtain ⟨a, c, h⟩ := ih
    rw [walk_succ, h]
    cases hk : (ω j).2 with
    | zero => exact ⟨a, c + 1, by simp only [jump]; push_cast; ring⟩
    | succ k =>
      refine ⟨a + 2 ^ (k ^ 2 + 2 * k), c, ?_⟩
      simp only [jump, level]
      push_cast
      rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring, pow_succ]; ring

/-- No sum of positions of the walk is an odd integer. -/
lemma walk_add_ne {t : ℤ} (ht : Odd t) (i j : ℕ) (ω ω' : Sample) : walk i ω' ≠ t - walk j ω := by
  intro h
  obtain ⟨a, c, h1⟩ := walk_form i ω'
  obtain ⟨a', c', h2⟩ := walk_form j ω
  obtain ⟨m, rfl⟩ := ht
  rw [h1, h2, drop] at h
  have h3 : ((32 * (c + c') : ℕ) : ℝ) * √2 = ((2 * (a + a') - (2 * m + 1) : ℤ) : ℝ) := by
    push_cast at h ⊢; linarith
  rcases Nat.eq_zero_or_pos (32 * (c + c')) with h0 | h0
  · rw [h0] at h3
    simp only [Nat.cast_zero, zero_mul] at h3
    have := (Int.cast_eq_zero (α := ℝ)).1 h3.symm
    omega
  · exact (irrational_sqrt_two.natCast_mul h0.ne').ne_int _ h3

/-- The supremum has no atoms at the relevant points: it is attained. -/
lemma supV_no_atom {t : ℤ} (ht : Odd t) (j : ℕ) (ω : Sample) :
    law {ω' | supV ω' = ex (t - walk j ω)} = 0 := by
  refine measure_mono_null (fun ω' hω' ↦ ?_) (ae_iff.1 ae_tendsto_walk)
  intro hlim
  set u := t - walk j ω
  have hle : ∀ i, ex (walk i ω') ≤ ex u := fun i ↦
    (le_iSup (fun i ↦ ex (walk i ω')) i).trans (le_of_eq hω')
  have hlt : ∀ i, ex (walk i ω') < ex u := fun i ↦
    lt_of_le_of_ne (hle i) fun h ↦ walk_add_ne ht i j ω ω'
      (le_antisymm (ex_le.1 h.le) (ex_le.1 h.ge))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_atBot (u - 1))
  set c := (Finset.range N).sup (fun i ↦ ex (walk i ω')) ⊔ ex (u - 1)
  have hc : c < ex u := by
    refine max_lt ((Finset.sup_lt_iff (ex_pos u)).2 fun i _ ↦ hlt i) (ex_lt.2 (by linarith))
  have : supV ω' ≤ c := iSup_le fun i ↦ by
    rcases lt_or_ge i N with h | h
    · exact (Finset.le_sup (f := fun i ↦ ex (walk i ω')) (Finset.mem_range.2 h)).trans le_sup_left
    · exact (ex_le.2 (hN i h)).trans le_sup_right
  exact absurd hω' (this.trans_lt hc).ne

/-! ### Limits at the two offsets -/

lemma tendsto_supV {t : ℤ} (ht : Odd t) :
    Tendsto (fun n ↦ tail supV (level n + t) / big n) atTop (𝓝 (profile supV t)) :=
  tendsto_tail_div isPathFunctional_supV fun j ↦ ae_of_all _ (supV_no_atom ht j)

lemma tendsto_intV (t : ℝ) :
    Tendsto (fun n ↦ tail intV (level n + t) / big n) atTop (𝓝 (profile intV t)) :=
  tendsto_tail_div isPathFunctional_intV fun _ ↦ ae_of_all _ fun _ ↦ intV_no_atom _

/-! ### Numerical comparison -/

lemma tail_le_profile (V : Sample → ℝ≥0∞) (t : ℝ) : tail V t ≤ profile V t := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  simp

lemma profile_le {V : Sample → ℝ≥0∞} (hV : IsPathFunctional V) (t : ℝ) :
    profile V t ≤ tail V t + 8 * ex (-(t / 2)) * mom (1 / 2) univ := by
  rw [profile, tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add (by simp) ?_
  calc _ ≤ ∑' j, 4 * ex (-(t / 2)) * mom (1 / 2) univ * mom (1 / 2) univ ^ j := by
        refine ENNReal.tsum_le_tsum fun j ↦ (lintegral_tail_shift_le hV t (j + 1)).trans ?_
        rw [pow_succ]; exact le_of_eq (by ring)
    _ ≤ 4 * ex (-(t / 2)) * mom (1 / 2) univ * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        exact mul_le_mul' le_rfl (inv_one_sub_le mom_le)
    _ = _ := by ring

lemma one_le_profile_supV : 1 ≤ profile supV (-1) := by
  refine le_trans (le_of_eq ?_) (tail_le_profile _ _)
  have : {ω | ex (-1) < supV ω} = univ := eq_univ_of_forall fun ω ↦ by
    refine lt_of_lt_of_le (ex_lt.2 (by norm_num : (-1 : ℝ) < 0)) ?_
    have h : ex (walk 0 ω) ≤ supV ω := le_iSup (fun i ↦ ex (walk i ω)) 0
    simpa using h
  rw [tail, this, measure_univ]

lemma profile_intV_le : profile intV (-1) ≤ 9 := by
  refine (profile_le isPathFunctional_intV _).trans ?_
  have h1 : ex (-(-1 / 2)) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp (-(-1 / 2)) * Real.exp (-(-1 / 2)) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have := Real.exp_pos (-(-1 / 2))
    nlinarith
  calc _ ≤ (1 : ℝ≥0∞) + 8 * 2 * 2⁻¹ :=
        add_le_add prob_le_one (mul_le_mul' (mul_le_mul' le_rfl h1) mom_le)
    _ = 9 := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp)]; norm_num

lemma tail_supV_one : tail supV 1 ≤ 2 * mom (1 / 2) univ := by
  have hsub : {ω | ex 1 < supV ω} ⊆ ⋃ i : ℕ, {ω | 1 ≤ ex (1 / 2 * walk (i + 1) ω)} := by
    intro ω hω
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 (show ex 1 < ⨆ i, ex (walk i ω) from hω)
    have hi := ex_lt.1 hi
    cases i with
    | zero => simp at hi; linarith
    | succ i =>
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [mem_ofPred_eq, ← ex_zero, ex_le]; linarith
  calc _ ≤ ∑' i : ℕ, law {ω | 1 ≤ ex (1 / 2 * walk (i + 1) ω)} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i, mom (1 / 2) univ * mom (1 / 2) univ ^ i := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        rw [← pow_succ', ← lintegral_walk]
        exact meas_le_lintegral₀ (by fun_prop) fun _ h ↦ h
    _ ≤ mom (1 / 2) univ * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        exact mul_le_mul' le_rfl (inv_one_sub_le mom_le)
    _ = _ := mul_comm _ _

lemma profile_supV_le : profile supV 1 ≤ 20 * small := by
  refine (profile_le isPathFunctional_supV _).trans ?_
  have h1 : ex (-(1 / 2)) ≤ 1 := by rw [← ex_zero, ex_le]; norm_num
  calc _ ≤ 2 * mom (1 / 2) univ + 8 * 1 * mom (1 / 2) univ := by
        gcongr
        exact tail_supV_one
    _ = 10 * mom (1 / 2) univ := by ring
    _ ≤ 10 * (2 * small) := mul_le_mul' le_rfl mom_half
    _ = _ := by ring

lemma le_profile_intV : ENNReal.ofReal (1 / 27) ≤ profile intV 1 := by
  refine le_trans ?_ (tail_le_profile _ _)
  have hm : MeasurableSet (Ioi (Real.exp 1)) := measurableSet_Ioi
  have h1 : law {ω | Real.exp 1 < (ω 0).1} = ex (-Real.exp 1) := by
    rw [← expMeasure_Ioi (Real.exp_pos 1).le, ← lintegral_indicator_one hm,
      ← lintegral_wait (measurable_one.indicator hm)]
    exact (lintegral_indicator_one (measurableSet_lt measurable_const (by fun_prop))).symm
  calc _ ≤ ex (-Real.exp 1) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := Real.exp_one_lt_d9
        have h3 : Real.exp (-3) ≤ Real.exp (-Real.exp 1) := Real.exp_le_exp.2 (by linarith)
        refine le_trans ?_ h3
        rw [Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.exp_one_pow, one_div]
        refine inv_anti₀ (by positivity) ?_
        calc _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 3
          _ = _ := by norm_num
    _ = _ := h1.symm
    _ ≤ _ := measure_mono fun ω hω ↦ by
        have h2 : ex (walk 0 ω) * ENNReal.ofReal (ω 0).1 ≤ intV ω :=
          ENNReal.le_tsum (f := fun j ↦ ex (walk j ω) * ENNReal.ofReal (ω j).1) 0
        rw [walk_zero, ex_zero, one_mul] at h2
        refine lt_of_lt_of_le ?_ h2
        exact (ENNReal.ofReal_lt_ofReal_iff ((Real.exp_pos 1).trans hω)).2 hω

/-- Every level is exceeded by the first jump with positive probability. -/
lemma tail_supV_pos (x : ℝ) : 0 < tail supV x := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have hk1 : x < level (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (k + 1) ≤ level (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h3 : ((k + 1 : ℕ) : ℝ) < 2 ^ (k + 1) := by exact_mod_cast h1
    push_cast at h3; linarith
  have h1 : law {ω | (ω 0).2 = k + 1} = big (k + 1) := by
    have h := lintegral_label (({k + 1} : Set ℕ).indicator 1)
    rw [lintegral_indicator_one (measurableSet_singleton _), labelLaw_singleton] at h
    rw [← prob_of_pos (by omega), ← h, ← lintegral_indicator_one]
    · rfl
    · exact (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton (k + 1))
  refine (big_pos (k + 1)).trans_le (h1.symm.le.trans (measure_mono fun ω hω ↦ ?_))
  refine lt_of_lt_of_le ?_ (le_iSup (fun i ↦ ex (walk i ω)) 1)
  have : walk 1 ω = level (k + 1) := by
    simp only [mem_ofPred_eq] at hω
    simp [walk, hω, jump]
  rw [this, ex_lt]; exact hk1

end

end RiveroTailOscillation


/-!
# The compound Poisson process

`proc t ω` is the position of the walk after the jumps up to time `t`. We prove joint
measurability, the path properties, and independence and stationarity of the increments. The last
two follow from the construction: given that exactly `n` jumps occur up to time `s`, the remaining
waiting time of the next jump is again exponential (`lintegral_fresh`), so the part of the sample
after time `s` is a new sample (`fiber`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- A real Lévy process with time in `ℝ`, started at zero. This is the definition of the mission
`rivero-tail-equivalence`: joint measurability, almost surely `X 0 = 0` and right-continuous paths
with left limits on `[0, ∞)`, and the product formula which expresses that `X (s + t) - X s` is
independent of the values at finitely many times up to `s` and has the law of `X t`. -/
def levy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  Measurable (fun p : ℝ × Ω => X p.1 p.2) ∧
  (∀ᵐ ω ∂μ, X 0 ω = 0 ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun u => X u ω) (𝓝[>] t) (𝓝 (X t ω))) ∧
    (∀ t : ℝ, 0 < t → ∃ y, Tendsto (fun u => X u ω) (𝓝[<] t) (𝓝 y))) ∧
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
    ∀ (k : ℕ) (u : Fin k → ℝ), (∀ i, u i ∈ Set.Icc 0 s) →
    ∀ (A : Set (Fin k → ℝ)) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      μ {ω | (fun i => X (u i) ω) ∈ A ∧ X (s+t) ω - X s ω ∈ B} =
        μ {ω | (fun i => X (u i) ω) ∈ A} * μ {ω | X t ω ∈ B}

/-- The number of jumps up to time `t`. -/
def count (t : ℝ) (ω : Sample) : ℕ := sInf {n | t < time (n + 1) ω}

/-- The compound Poisson process. -/
def proc (t : ℝ) (ω : Sample) : ℝ := walk (count t ω) ω

/-! ### Measurability -/

lemma measurable_count : Measurable fun p : ℝ × Sample ↦ count p.1 p.2 := by
  have hm : ∀ n, MeasurableSet {p : ℝ × Sample | p.1 < time (n + 1) p.2} := fun n ↦
    measurableSet_lt (by fun_prop) (by fun_prop)
  refine measurable_to_countable' fun n ↦ ?_
  have he : (fun p : ℝ × Sample ↦ count p.1 p.2) ⁻¹' {n} =
      ({p | p.1 < time (n + 1) p.2} ∩ ⋂ m ∈ Finset.range n, {p | p.1 < time (m + 1) p.2}ᶜ) ∪
        (if n = 0 then ⋂ m, {p | p.1 < time (m + 1) p.2}ᶜ else ∅) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff, Finset.mem_range]
    constructor
    · intro h
      by_cases hne : {n | p.1 < time (n + 1) p.2}.Nonempty
      · left
        rw [count] at h
        exact ⟨h ▸ Nat.sInf_mem hne, fun m hm ↦ Nat.notMem_of_lt_sInf (h ▸ hm)⟩
      · right
        rw [not_nonempty_iff_eq_empty] at hne
        have h0 : n = 0 := by rw [← h, count, hne, Nat.sInf_empty]
        rw [if_pos h0]
        simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
        exact fun m hm ↦ (hne ▸ hm : m ∈ (∅ : Set ℕ))
    · rintro (⟨h1, h2⟩ | h)
      · exact le_antisymm (Nat.sInf_le h1)
          (le_csInf ⟨n, h1⟩ fun m hm ↦ not_lt.1 fun hlt ↦ h2 m hlt hm)
      · split_ifs at h with h0
        · simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq] at h
          rw [h0, count, show {n | p.1 < time (n + 1) p.2} = ∅ from
            eq_empty_of_forall_notMem h, Nat.sInf_empty]
        · exact h.elim
  rw [he]
  refine ((hm n).inter (Finset.measurableSet_biInter _ fun m _ ↦ (hm m).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun m ↦ (hm m).compl
  · exact MeasurableSet.empty

lemma measurable_proc : Measurable fun p : ℝ × Sample ↦ proc p.1 p.2 := by
  have h : Measurable fun q : ℕ × Sample ↦ walk q.1 q.2 :=
    measurable_from_prod_countable_right fun n ↦ measurable_walk n
  exact h.comp (measurable_count.prodMk measurable_snd)

@[fun_prop] lemma measurable_proc_right (t : ℝ) : Measurable (proc t) :=
  measurable_proc.comp measurable_prodMk_left

@[fun_prop] lemma measurable_count_right (t : ℝ) : Measurable (count t) :=
  measurable_count.comp measurable_prodMk_left

/-! ### Regular samples -/

/-- The waiting times are positive and their sums diverge. -/
structure Good (ω : Sample) : Prop where
  pos : ∀ i, 0 < (ω i).1
  lim : Tendsto (fun n ↦ time n ω) atTop atTop

lemma lintegral_exp_neg : ∫⁻ w, ex (-w) ∂expMeasure 1 = 2⁻¹ := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : ∀ r, Measurable (exponentialPDF r) := fun r ↦ by unfold exponentialPDF; fun_prop
  have h2 : ∀ w, exponentialPDF 2 w = 2 * (exponentialPDF 1 w * ex (-w)) := fun w ↦ by
    rcases le_or_gt 0 w with h | h
    · rw [exponentialPDF_of_nonneg h, exponentialPDF_of_nonneg h, ex,
        ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), one_mul, one_mul, ← Real.exp_add]
      congr 3; ring
    · simp [exponentialPDF_of_neg h]
  have h1 := lintegral_exponentialPDF_eq_one (r := 2) two_pos
  simp_rw [h2] at h1
  have hp : Measurable fun w ↦ exponentialPDF 1 w * ex (-w) := (hm 1).mul (by fun_prop)
  rw [lintegral_const_mul _ hp] at h1
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ (hm 1) (by fun_prop)]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)

lemma ae_good : ∀ᵐ ω ∂law, Good ω := by
  have h1 : ∀ i, ∀ᵐ ω ∂law, 0 < (ω i).1 := fun i ↦ by
    have h0 : ∀ᵐ q ∂markLaw, 0 < q.1 := by
      have : ∀ᵐ w ∂expMeasure 1, 0 < w := by
        rw [ae_iff]; simpa [Iic] using expMeasure_nonpos
      exact Measure.quasiMeasurePreserving_fst.ae this
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ markLaw) i).quasiMeasurePreserving.ae h0
  have h2 : ∫⁻ ω, ∑' i, ex (-time i ω) ∂law ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ by fun_prop]
    have : ∀ i, ∫⁻ ω, ex (-time i ω) ∂law = 2⁻¹ ^ i := fun i ↦ by
      have h := lintegral_prod_first (f := fun w _ ↦ ex (-w)) (by fun_prop) i
      rw [lintegral_exp_neg] at h
      simp only [lintegral_const, measure_univ, mul_one] at h
      rw [← h]
      refine lintegral_congr fun ω ↦ ?_
      clear h
      induction i with
      | zero => simp
      | succ i ih => rw [time_succ, neg_add, ex_add, ih, Finset.prod_range_succ]
    simp_rw [this]
    rw [ENNReal.tsum_geometric]; simp
  filter_upwards [ae_all_iff.2 h1, ae_lt_top (Measurable.tsum fun i ↦ by fun_prop) h2]
    with ω hω hs
  refine ⟨hω, tendsto_atTop.2 fun c ↦ ?_⟩
  filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne).eventually_lt_const
    (ex_pos (-c))] with i hi
  have := ex_lt.1 hi
  linarith

variable {ω ω' : Sample}

lemma Good.strictMono (h : Good ω) : StrictMono fun n ↦ time n ω :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [time_succ]; linarith [h.pos n]

lemma Good.count_eq (h : Good ω) {n : ℕ} {t : ℝ} (h1 : time n ω ≤ t) (h2 : t < time (n + 1) ω) :
    count t ω = n := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨n, h2⟩ fun m hm ↦ ?_)
  have hm' : time n ω < time (m + 1) ω := h1.trans_lt hm
  have := h.strictMono.lt_iff_lt.1 hm'
  omega

lemma Good.exists_lt (h : Good ω) (t : ℝ) : {n | t < time (n + 1) ω}.Nonempty := by
  obtain ⟨n, hn⟩ := (h.lim.eventually_gt_atTop t).exists
  exact ⟨n, hn.trans (h.strictMono (Nat.lt_succ_self n))⟩

lemma Good.count_mem (h : Good ω) {t : ℝ} (ht : 0 ≤ t) :
    time (count t ω) ω ≤ t ∧ t < time (count t ω + 1) ω := by
  refine ⟨?_, Nat.sInf_mem (h.exists_lt t)⟩
  rcases Nat.eq_zero_or_pos (count t ω) with h0 | h0
  · rw [h0, time_zero]; exact ht
  · have := Nat.notMem_of_lt_sInf (show count t ω - 1 < count t ω by omega)
    simp only [mem_ofPred_eq, not_lt] at this
    rwa [Nat.sub_add_cancel h0] at this

lemma Good.count_eq_iff (h : Good ω) {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    count t ω = n ↔ time n ω ≤ t ∧ t < time (n + 1) ω :=
  ⟨fun hc ↦ hc ▸ h.count_mem ht, fun hc ↦ h.count_eq hc.1 hc.2⟩

lemma Good.proc_eq (h : Good ω) {n : ℕ} {t : ℝ} (h1 : time n ω ≤ t) (h2 : t < time (n + 1) ω) :
    proc t ω = walk n ω := by rw [proc, h.count_eq h1 h2]

lemma Good.splice (h : Good ω) (h' : Good ω') (n : ℕ) : Good (splice n ω ω') := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold RiveroTailOscillation.splice
    split_ifs
    · exact h.pos i
    · exact h'.pos _
  · rw [← tendsto_add_atTop_iff_nat n]
    simp_rw [add_comm _ n, time_splice_add]
    exact tendsto_atTop_add_const_left _ _ h'.lim

/-! ### Paths -/

lemma Good.proc_zero (h : Good ω) : proc 0 ω = 0 := by
  rw [h.proc_eq (n := 0) (by simp) (by rw [time_succ]; simpa using h.pos 0), walk_zero]

lemma Good.tendsto_right (h : Good ω) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun u ↦ proc u ω) (𝓝[>] t) (𝓝 (proc t ω)) := by
  obtain ⟨h1, h2⟩ := h.count_mem ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h2] with u hu
  rw [h.proc_eq h1 h2, h.proc_eq (h1.trans hu.1.le) hu.2]

lemma Good.tendsto_left (h : Good ω) {t : ℝ} (ht : 0 < t) :
    ∃ y, Tendsto (fun u ↦ proc u ω) (𝓝[<] t) (𝓝 y) := by
  have hne : ∃ n, t ≤ time (n + 1) ω := (h.exists_lt t).imp fun n hn ↦ le_of_lt hn
  classical
  have h2 := Nat.find_spec hne
  set n := Nat.find hne with hn
  have h1 : time n ω < t := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, time_zero]; exact ht
    · have := Nat.find_min hne (show n - 1 < n by omega)
      rwa [Nat.sub_add_cancel h0, not_le] at this
  refine ⟨walk n ω, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT h1] with u hu
  rw [h.proc_eq hu.1.le (hu.2.trans_le h2)]

/-- The process tends to `-∞` when the walk does. -/
lemma Good.tendsto_proc (h : Good ω) (hw : Tendsto (fun j ↦ walk j ω) atTop atBot) :
    Tendsto (fun t ↦ proc t ω) atTop atBot := by
  refine hw.comp (tendsto_atTop.2 fun n ↦ ?_)
  filter_upwards [eventually_ge_atTop (time n ω), eventually_ge_atTop 0] with t h1 h0
  have := h1.trans_lt (h.count_mem h0).2
  have := h.strictMono.lt_iff_lt.1 this
  omega

/-- Exceeding the level `x` in terms of the skeleton. -/
lemma Good.exists_lt_proc_iff (h : Good ω) (x : ℝ) :
    (∃ t : ℝ, 0 < t ∧ x < proc t ω) ↔ ex x < supV ω := by
  rw [supV, lt_iSup_iff]
  constructor
  · rintro ⟨t, _, h1⟩
    exact ⟨count t ω, ex_lt.2 h1⟩
  · rintro ⟨n, hn⟩
    have h1 : time n ω < time (n + 1) ω := h.strictMono (Nat.lt_succ_self n)
    have h0 : 0 ≤ time n ω := by
      have := h.strictMono.monotone (Nat.zero_le n); simpa using this
    refine ⟨(time n ω + time (n + 1) ω) / 2, by linarith, ?_⟩
    rw [h.proc_eq (n := n) (by linarith) (by linarith)]
    exact ex_lt.1 hn

/-- The exponential functional in terms of the skeleton. -/
lemma Good.lintegral_proc (h : Good ω) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (proc t ω)) = intV ω := by
  have hU : Ici (0 : ℝ) = ⋃ n, Ico (time n ω) (time (n + 1) ω) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Ico]
    constructor
    · exact fun ht ↦ ⟨_, h.count_mem ht⟩
    · rintro ⟨n, h1, _⟩
      have := h.strictMono.monotone (Nat.zero_le n)
      simp only [time_zero] at this
      exact this.trans h1
  have hd : Pairwise (Function.onFun Disjoint fun n ↦ Ico (time n ω) (time (n + 1) ω)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t h1 h2 ↦ hij ?_
    rw [← h.count_eq h1.1 h1.2, ← h.count_eq h2.1 h2.2]
  rw [setLIntegral_congr Ioi_ae_eq_Ici, hU, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hd, intV]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ ex (walk n ω))
    fun t ht ↦ by simp only [h.proc_eq ht.1 ht.2, ex]]
  rw [setLIntegral_const, Real.volume_Ico, time_succ, add_sub_cancel_left]

/-! ### The part of the path before time `s` -/

/-- The position at time `u` computed from the first `n` pairs. -/
def frozen (n : ℕ) (u : ℝ) (ω : Sample) : ℝ :=
  ∑ i ∈ Finset.range n, if time (i + 1) ω ≤ u then jump (ω i).2 else 0

lemma frozen_splice (n : ℕ) (u : ℝ) (ω ω' : Sample) :
    frozen n u (splice n ω ω') = frozen n u ω :=
  Finset.sum_congr rfl fun i hi ↦ by
    have hi' := Finset.mem_range.1 hi
    rw [time_splice_le (Nat.succ_le_of_lt hi'), splice_lt hi']

lemma measurable_frozen (n : ℕ) (u : ℝ) : Measurable (frozen n u) := by
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_le (by fun_prop) measurable_const)
    (measurable_jump.comp (measurable_snd.comp (measurable_pi_apply i))) measurable_const

lemma Good.proc_eq_frozen (h : Good ω) {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (h2 : u < time (n + 1) ω) :
    proc u ω = frozen n u ω := by
  obtain ⟨h3, h4⟩ := h.count_mem hu
  set m := count u ω with hm
  have hmn : m ≤ n := by have := h.strictMono.lt_iff_lt.1 (h3.trans_lt h2); omega
  rw [h.proc_eq h3 h4, frozen, ← Finset.sum_filter, walk]
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_range, Finset.mem_filter]
  constructor
  · exact fun hi ↦ ⟨hi.trans_le hmn, (h.strictMono.monotone (Nat.succ_le_of_lt hi)).trans h3⟩
  · rintro ⟨_, hi⟩
    have := h.strictMono.lt_iff_lt.1 (hi.trans_lt h4)
    omega

/-! ### The part of the path after time `s` -/

/-- Reduce the first waiting time by `r`. -/
def reduce (r : ℝ) (ω : Sample) : Sample := fun i ↦ if i = 0 then ((ω 0).1 - r, (ω 0).2) else ω i

lemma measurable_reduce (r : ℝ) : Measurable (reduce r) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i = 0
  · simp only [reduce, h, ite_true]; fun_prop
  · simp only [reduce, h, ite_false]; fun_prop

lemma walk_reduce (r : ℝ) (j : ℕ) (ω : Sample) : walk j (reduce r ω) = walk j ω :=
  Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : i = 0
    · subst h; simp [reduce]
    · simp [reduce, h]

lemma time_reduce (r : ℝ) (j : ℕ) (ω : Sample) :
    time (j + 1) (reduce r ω) = time (j + 1) ω - r := by
  rw [time, Finset.sum_range_succ', time, Finset.sum_range_succ']
  simp [reduce, add_sub_assoc]

lemma Good.reduce (h : Good ω) {r : ℝ} (hr : r < (ω 0).1) : Good (reduce r ω) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi; simpa [RiveroTailOscillation.reduce] using hr
    · simpa [RiveroTailOscillation.reduce, hi] using h.pos i
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [time_reduce, sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ ((tendsto_add_atTop_iff_nat 1).2 h.lim)

/-- The exponential law has no memory. -/
lemma lintegral_exp_shift {f : ℝ → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ w, (Ioi r).indicator 1 w * f (w - r) ∂expMeasure 1 =
      ex (-r) * ∫⁻ w, f w ∂expMeasure 1 := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := by unfold exponentialPDF; fun_prop
  have hp : Measurable fun w ↦ (Ioi r).indicator 1 w * f (w - r) :=
    (measurable_one.indicator measurableSet_Ioi).mul (by fun_prop)
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hm hp,
    lintegral_withDensity_eq_lintegral_mul _ hm hf, ← lintegral_const_mul _ (hm.mul hf),
    ← lintegral_add_right_eq_self _ r]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ w : ℝ, w ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with w hw
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rcases lt_or_gt_of_ne hw with h | h
  · rw [exponentialPDF_of_neg h, indicator_of_notMem (by simp [h.le])]; simp
  · rw [exponentialPDF_of_nonneg h.le, exponentialPDF_of_nonneg (by linarith),
      indicator_of_mem (by simpa using h), Pi.one_apply, ex]
    simp only [one_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring

/-- Given that the first waiting time exceeds `r`, the reduced sample is a new sample. -/
lemma lintegral_fresh {G : Sample → ℝ≥0∞} (hG : Measurable G) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, (Ioi r).indicator 1 (ω 0).1 * G (reduce r ω) ∂law = ex (-r) * ∫⁻ ω, G ω ∂law := by
  set H : ℝ → ℕ → ℝ≥0∞ := fun w k ↦ ∫⁻ ω', G (splice 1 (fun _ ↦ (w, k)) ω') ∂law with hH
  have hHm : Measurable fun p : ℝ × ℕ ↦ H p.1 p.2 := by
    have h1 : Measurable fun q : (ℝ × ℕ) × Sample ↦ ((fun _ ↦ q.1, q.2) : Sample × Sample) :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_fst).prodMk measurable_snd
    exact (hG.comp ((measurable_splice 1).comp h1)).lintegral_prod_right'
  have hsp : ∀ (ω ω' : Sample), splice 1 ω ω' = splice 1 (fun _ ↦ ((ω 0).1, (ω 0).2)) ω' := by
    intro ω ω'
    funext i
    by_cases h : i < 1
    · obtain rfl : i = 0 := by omega
      simp [splice]
    · simp [splice, h]
  have hred : ∀ (ω ω' : Sample), reduce r (splice 1 ω ω') =
      splice 1 (fun _ ↦ ((ω 0).1 - r, (ω 0).2)) ω' := by
    intro ω ω'
    funext i
    by_cases h : i = 0
    · subst h; simp [splice, reduce]
    · simp [splice, reduce, h]
  have hind : Measurable fun ω : Sample ↦ (Ioi r).indicator (1 : ℝ → ℝ≥0∞) (ω 0).1 :=
    (measurable_one.indicator measurableSet_Ioi).comp (by fun_prop)
  have e1 : ∫⁻ ω, G ω ∂law = ∫⁻ k, ∫⁻ w, H w k ∂expMeasure 1 ∂labelLaw := by
    rw [lintegral_splice 1 hG, ← lintegral_first hHm]
    exact lintegral_congr fun ω ↦ lintegral_congr fun ω' ↦ by rw [hsp]
  have e2 : ∫⁻ ω, (Ioi r).indicator 1 (ω 0).1 * G (reduce r ω) ∂law =
      ∫⁻ k, ∫⁻ w, (Ioi r).indicator 1 w * H (w - r) k ∂expMeasure 1 ∂labelLaw := by
    have hp : Measurable fun ω ↦ (Ioi r).indicator 1 (ω 0).1 * G (reduce r ω) :=
      hind.mul (hG.comp (measurable_reduce r))
    rw [lintegral_splice 1 hp,
      ← lintegral_first (f := fun w k ↦ (Ioi r).indicator 1 w * H (w - r) k)]
    · refine lintegral_congr fun ω ↦ ?_
      rw [hH, ← lintegral_const_mul]
      · refine lintegral_congr fun ω' ↦ ?_
        rw [hred, splice_lt one_pos]
      · exact hG.comp ((measurable_splice 1).comp measurable_prodMk_left)
    · exact ((measurable_one.indicator measurableSet_Ioi).comp measurable_fst).mul
        (hHm.comp (by fun_prop : Measurable fun p : ℝ × ℕ ↦ (p.1 - r, p.2)))
  rw [e1, e2, ← lintegral_const_mul]
  · refine lintegral_congr fun k ↦ ?_
    exact lintegral_exp_shift (hHm.comp measurable_prodMk_right) hr
  · exact measurable_of_countable _

/-- On the event that `n` jumps occur up to time `s`, the increment after `s` is the position of
the process built from the reduced second sample. -/
lemma increment_splice (h : Good ω) (h' : Good ω') {n : ℕ} {s t : ℝ} (ht : 0 ≤ t)
    (h1 : time n ω ≤ s) (h2 : s - time n ω < (ω' 0).1) :
    proc (s + t) (splice n ω ω') - proc s (splice n ω ω') =
      proc t (reduce (s - time n ω) ω') := by
  have hg := h.splice h' n
  have hr := h'.reduce h2
  set r := s - time n ω with hrdef
  have hr0 : 0 ≤ r := sub_nonneg.2 h1
  obtain ⟨h3, h4⟩ := hr.count_mem ht
  set m := count t (reduce r ω') with hm
  have hs : proc s (splice n ω ω') = walk n ω := by
    rw [hg.proc_eq (n := n), walk_splice_le le_rfl]
    · rwa [time_splice_le le_rfl]
    · rw [time_splice_add, time_succ, time_zero]; linarith
  have hst : proc (s + t) (splice n ω ω') = walk (n + m) (splice n ω ω') := by
    refine hg.proc_eq ?_ ?_
    · rw [time_splice_add]
      cases hc : m with
      | zero => rw [time_zero]; linarith
      | succ m' => rw [hc, time_reduce] at h3; linarith
    · rw [add_assoc, time_splice_add]
      rw [time_reduce] at h4; linarith
  rw [hs, hst, walk_splice_add, hr.proc_eq h3 h4, walk_reduce]; ring

/-- The Markov property on the event that exactly `n` jumps occur up to time `s`. -/
lemma fiber {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {k : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 s) {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) (n : ℕ) :
    ∃ c : ℝ≥0∞, ∀ B : Set ℝ, MeasurableSet B →
      law {ω | count s ω = n ∧ (fun i ↦ proc (u i) ω) ∈ A ∧ proc (s + t) ω - proc s ω ∈ B} =
        c * law {ω | proc t ω ∈ B} := by
  set D : Set Sample := {ω | time n ω ≤ s ∧ (fun i ↦ frozen n (u i) ω) ∈ A} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_le (measurable_time n) measurable_const).inter
      ((measurable_pi_iff.mpr fun i ↦ measurable_frozen n (u i)) hA)
  refine ⟨∫⁻ ω, D.indicator 1 ω * ex (-(s - time n ω)) ∂law, fun B hB ↦ ?_⟩
  have hEm : MeasurableSet {ω | count s ω = n ∧ (fun i ↦ proc (u i) ω) ∈ A ∧
      proc (s + t) ω - proc s ω ∈ B} :=
    (measurable_count_right s (measurableSet_singleton n)).inter
      (((measurable_pi_iff.mpr fun i ↦ measurable_proc_right (u i)) hA).inter
        (((measurable_proc_right (s + t)).sub (measurable_proc_right s)) hB))
  have hBm : MeasurableSet {ω | proc t ω ∈ B} := measurable_proc_right t hB
  have hp : Measurable fun ω ↦ D.indicator 1 ω * ex (-(s - time n ω)) :=
    (measurable_one.indicator hDm).mul (by fun_prop)
  rw [← lintegral_indicator_one hEm, lintegral_splice n (measurable_one.indicator hEm),
    ← lintegral_mul_const _ hp]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_good] with ω hω
  by_cases hωD : ω ∈ D
  · have hr0 : 0 ≤ s - time n ω := sub_nonneg.2 hωD.1
    rw [indicator_of_mem hωD, Pi.one_apply, one_mul, ← lintegral_indicator_one hBm,
      ← lintegral_fresh (measurable_one.indicator hBm) hr0]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good] with ω' hω'
    have hg := hω.splice hω' n
    have hc : count s (splice n ω ω') = n ↔ s - time n ω < (ω' 0).1 := by
      rw [hg.count_eq_iff hs, time_splice_le le_rfl, time_splice_add, time_succ, time_zero]
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨hωD.1, by linarith⟩
    by_cases hw : s - time n ω < (ω' 0).1
    · have hiff : (splice n ω ω' ∈ {ω | count s ω = n ∧ (fun i ↦ proc (u i) ω) ∈ A ∧
          proc (s + t) ω - proc s ω ∈ B}) ↔
          reduce (s - time n ω) ω' ∈ {ω | proc t ω ∈ B} := by
        simp only [mem_ofPred_eq, increment_splice hω hω' ht hωD.1 hw]
        refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hc.2 hw, ?_, h⟩⟩
        have hlt := ((hg.count_eq_iff hs).1 (hc.2 hw)).2
        have : (fun i ↦ proc (u i) (splice n ω ω')) = fun i ↦ frozen n (u i) ω := by
          funext i
          rw [hg.proc_eq_frozen (hu i).1 ((hu i).2.trans_lt hlt), frozen_splice]
        rw [this]; exact hωD.2
      rw [indicator_of_mem (show (ω' 0).1 ∈ Ioi _ from hw), Pi.one_apply, one_mul]
      by_cases hB' : reduce (s - time n ω) ω' ∈ {ω | proc t ω ∈ B}
      · rw [indicator_of_mem hB', indicator_of_mem (hiff.2 hB')]; rfl
      · rw [indicator_of_notMem hB', indicator_of_notMem fun h ↦ hB' (hiff.1 h)]
    · rw [indicator_of_notMem (fun h ↦ hw (hc.1 h.1)),
        indicator_of_notMem (show (ω' 0).1 ∉ Ioi _ from hw), zero_mul]
  · rw [indicator_of_notMem hωD, zero_mul, zero_mul]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_good] with ω' hω'
    have hg := hω.splice hω' n
    refine indicator_of_notMem (fun h ↦ hωD ?_) _
    obtain ⟨h1, h2⟩ := (hg.count_eq_iff hs).1 h.1
    refine ⟨by rwa [time_splice_le le_rfl] at h1, ?_⟩
    have : (fun i ↦ proc (u i) (splice n ω ω')) = fun i ↦ frozen n (u i) ω := by
      funext i
      rw [hg.proc_eq_frozen (hu i).1 ((hu i).2.trans_lt h2), frozen_splice]
    rw [← this]; exact h.2.1

/-- `proc` is a Lévy process. -/
theorem levy_proc : levy law proc := by
  refine ⟨measurable_proc, ?_, ?_⟩
  · filter_upwards [ae_good] with ω hω
    exact ⟨hω.proc_zero, fun t ht ↦ hω.tendsto_right ht, fun t ht ↦ hω.tendsto_left ht⟩
  · intro s t hs ht k u hu A B hA hB
    have hsum : ∀ E : Set Sample, MeasurableSet E →
        law E = ∑' n, law {ω | count s ω = n ∧ ω ∈ E} := fun E hE ↦ by
      rw [← measure_iUnion]
      · congr 1; ext ω; simp
      · exact fun i j hij ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1)
      · exact fun n ↦ (measurable_count_right s (measurableSet_singleton n)).inter hE
    have hAm : MeasurableSet {ω | (fun i ↦ proc (u i) ω) ∈ A} :=
      (measurable_pi_iff.mpr fun i ↦ measurable_proc_right (u i)) hA
    have hBm : MeasurableSet {ω | proc (s + t) ω - proc s ω ∈ B} :=
      ((measurable_proc_right (s + t)).sub (measurable_proc_right s)) hB
    choose c hc using fiber hs ht hu hA
    have h1 : law {ω | (fun i ↦ proc (u i) ω) ∈ A} = ∑' n, c n := by
      rw [hsum _ hAm]
      refine tsum_congr fun n ↦ ?_
      have := hc n univ .univ
      simpa using this
    rw [h1, ← ENNReal.tsum_mul_right]
    exact (hsum _ (hAm.inter hBm)).trans (tsum_congr fun n ↦ hc n B hB)

end

end RiveroTailOscillation


/-!
# Rivero's tail-equivalence conjecture is false

For a real Lévy process `X` which drifts to `-∞`, put
`R(x) = P(∫₀^∞ e^(X_t) dt > e^x) / P(sup_{t>0} X_t > x)`. Rivero conjectured that `R(x)` converges
to a positive finite constant as `x → ∞`. We construct a Lévy process for which `R` has different
finite limits along `2 ^ (n ^ 2) - 1` and `2 ^ (n ^ 2) + 1`.

* `separated_limits` is the goal of the mission `rivero-tail-equivalence`, with the definitions
  `levy` and `ratio` of that mission.
* `separated_limits_nonarithmetic` gives in addition that `X 1` is not almost surely in a
  lattice `h ℤ`, for any real `h`.
* `ratio_not_convergent` gives a process with these properties for which `R(x)` has no finite limit
  as `x → ∞`.

## The process

It is simpler than the process of the written proof: a compound Poisson process of rate one,
without a Gaussian part and with a discrete jump law. A jump is `2 ^ (k ^ 2)` with probability
`2 ^ (-20) e^(-2 ^ (k ^ 2) / 2) / 2 ^ (k ^ 2)` for `k ≥ 1`, and `-32 √2` otherwise. The
waiting times make the law of the exponential functional free of atoms in `(0, ∞)`. The supremum
has no atoms at the points used at the offsets `-1` and `1`, since `√2` is irrational and the
positive jumps are even integers.

## Files

* `Model`: the product space of waiting times and labels, and the splitting of a sample at an index.
* `Moments`: exponential moments up to the first jump of label at least `n`.
* `Tail`: the limit theorem at the points `2 ^ (n ^ 2) + t`.
* `Functionals`: its application to the supremum and to the exponential functional.
* `Process`: the path, its independent and stationary increments, and the link to the functionals.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- The ratio of the tail of the exponential functional at `e^x` and the tail of the supremum over
positive times at `x`. This is the definition of the mission `rivero-tail-equivalence`. -/
def ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  (μ {ω | ENNReal.ofReal (Real.exp x) <
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (X t ω))}).toReal /
  (μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}).toReal

lemma law_exceeds (x : ℝ) : law {ω | ∃ t : ℝ, 0 < t ∧ x < proc t ω} = tail supV x := by
  refine measure_congr ?_
  filter_upwards [ae_good] with ω hω
  exact propext (hω.exists_lt_proc_iff x)

lemma ratio_proc (x : ℝ) : ratio law proc x = (tail intV x).toReal / (tail supV x).toReal := by
  rw [ratio, law_exceeds]
  congr 2
  refine measure_congr ?_
  filter_upwards [ae_good] with ω hω
  refine propext (?_ : ex x < _ ↔ ex x < _)
  rw [hω.lintegral_proc]

/-- The limit of the ratio at an odd distance from the levels. -/
lemma tendsto_ratio {t : ℤ} (ht : Odd t) (h0 : profile supV t ≠ 0) :
    Tendsto (fun n ↦ ratio law proc (level n + t)) atTop
      (𝓝 ((profile intV t).toReal / (profile supV t).toReal)) := by
  have hI := (ENNReal.tendsto_toReal (isPathFunctional_intV.profile_ne_top t)).comp
    (tendsto_intV t)
  have hS := (ENNReal.tendsto_toReal (isPathFunctional_supV.profile_ne_top t)).comp
    (tendsto_supV ht)
  refine (hI.div hS (ENNReal.toReal_ne_zero.2
    ⟨h0, isPathFunctional_supV.profile_ne_top t⟩)).congr fun n ↦ ?_
  have hb : (big n).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨(big_pos n).ne', big_ne_top n⟩
  rw [ratio_proc]
  simp only [Pi.div_apply, Function.comp_apply, ENNReal.toReal_div]
  exact div_div_div_cancel_right₀ hb _ _

/-- The two limits, with the constants of the written theorem. -/
theorem separated_limits_proc : ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
    Tendsto (fun n : ℕ => ratio law proc (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
    Tendsto (fun n : ℕ => ratio law proc (2 ^ (n^2) + 1)) atTop (𝓝 b) := by
  have p1 : 0 < profile supV 1 := (tail_supV_pos 1).trans_le (tail_le_profile _ _)
  have l1 := tendsto_ratio (t := -1) (by decide)
    (by push_cast; exact (zero_lt_one.trans_le one_le_profile_supV).ne')
  have l2 := tendsto_ratio (t := 1) (by decide) (by push_cast; exact p1.ne')
  push_cast at l1 l2
  refine ⟨_, _, ?_, ?_, l1.congr fun n ↦ by rw [level, sub_eq_add_neg], l2⟩
  · have h1 : (profile intV (-1)).toReal ≤ 9 := by
      simpa using ENNReal.toReal_mono (by simp) profile_intV_le
    have h2 : 1 ≤ (profile supV (-1)).toReal := by
      simpa using ENNReal.toReal_mono (isPathFunctional_supV.profile_ne_top _) one_le_profile_supV
    rw [div_lt_iff₀ (by linarith)]; linarith
  · have h1 : 1 / 27 ≤ (profile intV 1).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (isPathFunctional_intV.profile_ne_top _)).1 le_profile_intV
    have h2 : (profile supV 1).toReal ≤ 20 * (1 / 2) ^ 20 := by
      have h := ENNReal.toReal_mono (by simp [small, ENNReal.mul_eq_top]) profile_supV_le
      rwa [ENNReal.toReal_mul, small, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofNat] at h
    have h3 : 0 < (profile supV 1).toReal :=
      ENNReal.toReal_pos p1.ne' (isPathFunctional_supV.profile_ne_top _)
    rw [lt_div_iff₀ h3]
    norm_num at h1 h2 ⊢; linarith

/-- The process drifts to `-∞`. -/
theorem drift_proc : ∀ᵐ ω ∂law, Tendsto (fun t => proc t ω) atTop atBot := by
  filter_upwards [ae_good, ae_tendsto_walk] with ω h1 h2 using h1.tendsto_proc h2

/-- The process exceeds every level with positive probability. -/
theorem exceeds_proc (x : ℝ) : 0 < law {ω | ∃ t : ℝ, 0 < t ∧ x < proc t ω} := by
  rw [law_exceeds]; exact tail_supV_pos x

lemma prob_pos (k : ℕ) : 0 < prob k := by
  cases k with
  | zero =>
    refine tsub_pos_of_lt (tsum_big_le.trans_lt ?_)
    rw [small, ENNReal.ofReal_lt_one]; norm_num
  | succ k => exact big_pos (k + 1)

/-- Each jump value is a value of `proc 1` with positive probability. -/
lemma law_proc_one_pos (k : ℕ) : 0 < law {ω | proc 1 ω = jump k} := by
  set T : ℕ → Set (ℝ × ℕ) := fun i ↦ if i = 0 then Iic 1 ×ˢ {k} else Ioi 1 ×ˢ univ
  have hT : ∀ i ∈ ({0, 1} : Finset ℕ), MeasurableSet (T i) := fun i _ ↦ by
    simp only [T]; split_ifs
    · exact measurableSet_Iic.prod (measurableSet_singleton k)
    · exact measurableSet_Ioi.prod .univ
  have h := Measure.infinitePi_pi (fun _ : ℕ ↦ markLaw) hT
  have h1 : 0 < expMeasure 1 (Ioi 1) := by
    rw [expMeasure_Ioi zero_le_one]; exact ex_pos _
  have h2 : 0 < expMeasure 1 (Iic 1) := by
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, expMeasure_Ioi zero_le_one,
      tsub_pos_iff_lt, ← ex_zero, ex_lt]
    norm_num
  have h3 : 0 < law ((({0, 1} : Finset ℕ) : Set ℕ).pi T) := by
    rw [law, h, Finset.prod_pair zero_ne_one]
    simp only [T, ite_true, one_ne_zero, ite_false, markLaw, Measure.prod_prod,
      labelLaw_singleton, measure_univ, mul_one]
    exact ENNReal.mul_pos (ENNReal.mul_pos h2.ne' (prob_pos k).ne').ne' h1.ne'
  refine h3.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_good] with ω hω hmem
  have m0 := hmem 0 (by simp)
  have m1 := hmem 1 (by simp)
  simp only [T, ite_true, one_ne_zero, ite_false, mem_prod, mem_Iic, mem_singleton_iff, mem_Ioi,
    mem_univ, and_true] at m0 m1
  have hp : proc 1 ω = walk 1 ω := by
    refine hω.proc_eq ?_ ?_
    · rw [time_succ, time_zero, zero_add]; exact m0.1
    · rw [time_succ, time_succ, time_zero, zero_add]; linarith [hω.pos 0]
  change proc 1 ω = jump k
  rw [hp, walk_succ, walk_zero, zero_add, m0.2]

/-- The value at time one is not almost surely in a lattice. -/
theorem nonarithmetic_proc (h : ℝ) : ¬ ∀ᵐ ω ∂law, ∃ m : ℤ, proc 1 ω = m * h := by
  intro hae
  have key : ∀ k, ∃ m : ℤ, jump k = m * h := fun k ↦ by
    by_contra hk
    refine (law_proc_one_pos k).ne' (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae))
    change ¬ ∃ m : ℤ, proc 1 ω = m * h
    rwa [show proc 1 ω = jump k from hω]
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  simp only [jump, level, drop] at ha hb
  norm_num at hb
  have hb0 : (b : ℝ) ≠ 0 := by rintro h0; rw [h0] at hb; norm_num at hb
  have e : ((b * 32 : ℤ) : ℝ) * √2 = ((-(2 * a) : ℤ) : ℝ) := by
    push_cast
    linear_combination (-(b : ℝ)) * ha + (a : ℝ) * hb
  have hb1 : b * 32 ≠ 0 := by
    have : b ≠ 0 := by exact_mod_cast hb0
    omega
  exact (irrational_sqrt_two.intCast_mul hb1).ne_int _ e

/-- **Failure of Rivero's tail-equivalence conjecture.** There is a real Lévy process, drifting to
`-∞` and exceeding every level with positive probability, whose tail ratio has a limit below `13`
along `2 ^ (n ^ 2) - 1` and a limit above `131` along `2 ^ (n ^ 2) + 1`. -/
theorem separated_limits :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b) :=
  ⟨Sample, inferInstance, law, proc, inferInstance, levy_proc, drift_proc, exceeds_proc,
    separated_limits_proc⟩

/-- The same statement for a process whose value at time one is not almost surely in a lattice. -/
theorem separated_limits_nonarithmetic :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      (∀ h : ℝ, ¬ ∀ᵐ ω ∂μ, ∃ m : ℤ, X 1 ω = m * h) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b) :=
  ⟨Sample, inferInstance, law, proc, inferInstance, levy_proc, drift_proc, exceeds_proc,
    nonarithmetic_proc, separated_limits_proc⟩

/-- There is a real Lévy process, drifting to `-∞`, exceeding every level with positive probability
and not arithmetic at time one, for which the tail ratio `R(x)` has no finite limit as `x → ∞`. In
particular it does not converge to a positive constant. -/
theorem ratio_not_convergent :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      (∀ h : ℝ, ¬ ∀ᵐ ω ∂μ, ∃ m : ℤ, X 1 ω = m * h) ∧
      ∀ c : ℝ, ¬ Tendsto (ratio μ X) atTop (𝓝 c) := by
  obtain ⟨Ω, _, μ, X, h1, h2, h3, h4, h5, a, b, ha, hb, la, lb⟩ := separated_limits_nonarithmetic
  refine ⟨Ω, _, μ, X, h1, h2, h3, h4, h5, fun c hc ↦ ?_⟩
  have hl : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n ^ 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_pow_atTop two_ne_zero)
  have e1 := tendsto_nhds_unique la (hc.comp (tendsto_atTop_add_const_right _ (-1) hl))
  have e2 := tendsto_nhds_unique lb (hc.comp (tendsto_atTop_add_const_right _ 1 hl))
  linarith

end

end RiveroTailOscillation

theorem solution :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ Prove2MeRiveroOscillation.levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => Prove2MeRiveroOscillation.ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => Prove2MeRiveroOscillation.ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b) := by
  exact RiveroTailOscillation.separated_limits
