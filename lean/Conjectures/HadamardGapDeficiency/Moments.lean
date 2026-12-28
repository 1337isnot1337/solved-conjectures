import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moments of lacunary sums

`ν` is a probability measure on the line with `|∫ e^{iωt} dν| ≤ κ / |ω|` for `ω ≠ 0`. For a
lacunary sum `S` with coefficients of modulus at most `s`, this file estimates `∫ S`, `∫ |S|²`
and `∫ |S|⁴`.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapDeficiency

/-- The function `e^{iωt}`. -/
noncomputable def ex (ω t : ℝ) : ℂ := cexp ((ω * t : ℝ) * I)

lemma norm_ex (ω t : ℝ) : ‖ex ω t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] lemma continuous_ex (ω : ℝ) : Continuous (ex ω) := by unfold ex; fun_prop

lemma ex_mul (a b t : ℝ) : ex a t * ex b t = ex (a + b) t := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_ex (a t : ℝ) : starRingEnd ℂ (ex a t) = ex (-a) t := by
  rw [ex, ex, ← Complex.exp_conj]; congr 1; simp

lemma ex_zero (t : ℝ) : ex 0 t = 1 := by simp [ex]

/-- Decay of the characteristic function. -/
def Decay (ν : Measure ℝ) (κ : ℝ) : Prop := ∀ ω : ℝ, ω ≠ 0 → ‖∫ t, ex ω t ∂ν‖ ≤ κ / |ω|

/-- Partial sums of a lacunary series. -/
noncomputable def S (h : ℕ → ℂ) (l : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ := ∑ i ∈ range n, h i * ex (l i) t

@[fun_prop] lemma continuous_S (h : ℕ → ℂ) (l : ℕ → ℝ) (n : ℕ) : Continuous (S h l n) := by
  unfold S; fun_prop

lemma S_succ (h : ℕ → ℂ) (l : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    S h l (n + 1) t = S h l n t + h n * ex (l n) t := sum_range_succ _ _

/-- The constant `∑ (i+1)³ ρ^i`. -/
noncomputable def cub (ρ : ℝ) : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ 3 * ρ ^ i

lemma summable_cub {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun i : ℕ => ((i : ℝ) + 1) ^ 3 * ρ ^ i := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3
    (r := ρ) (by rwa [Real.norm_eq_abs, abs_of_pos h0]))
  refine (h.mul_left ρ⁻¹).congr fun i => ?_
  push_cast
  rw [pow_succ ρ]
  field_simp

lemma sum_le_cub {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ 3 * ρ ^ i ≤ cub ρ :=
  (summable_cub h0 h1).sum_le_tsum _ fun i _ => by positivity

lemma cub_nonneg {ρ : ℝ} (h0 : 0 < ρ) : 0 ≤ cub ρ := tsum_nonneg fun i => by positivity

section
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ : ℝ}

lemma integrable_of_bdd {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ} (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

lemma integrable_of_bdd' {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ t, |f t| ≤ C) :
    Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

lemma integrable_ex (ω : ℝ) : Integrable (ex ω) ν :=
  integrable_of_bdd (continuous_ex ω) fun t => (norm_ex ω t).le

lemma norm_S_le {h : ℕ → ℂ} {s : ℝ} (hh : ∀ i, ‖h i‖ ≤ s) (l : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ‖S h l n t‖ ≤ n * s := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range n, ‖h i * ex (l i) t‖ ≤ ∑ i ∈ range n, s :=
        sum_le_sum fun i _ => by rw [norm_mul, norm_ex, mul_one]; exact hh i
    _ = n * s := by simp

/-- Lacunary frequencies. -/
structure Lac (q : ℝ) (l : ℕ → ℝ) : Prop where
  one_lt : 1 < q
  one_le : 1 ≤ l 0
  gap : ∀ i, q * l i ≤ l (i + 1)

namespace Lac
variable {q : ℝ} {l : ℕ → ℝ}

lemma pow_le (H : Lac q l) (i : ℕ) : q ^ i ≤ l i := by
  induction i with
  | zero => simpa using H.one_le
  | succ i ih =>
    have := H.one_lt
    calc q ^ (i + 1) = q * q ^ i := by ring
      _ ≤ q * l i := by gcongr
      _ ≤ _ := H.gap i

lemma pos (H : Lac q l) (i : ℕ) : 0 < l i :=
  lt_of_lt_of_le (pow_pos (by linarith [H.one_lt]) i) (H.pow_le i)

lemma mono (H : Lac q l) : Monotone l := monotone_nat_of_le_succ fun i => by
  have := H.gap i; nlinarith [H.one_lt, H.pos i]

lemma lt_gap (H : Lac q l) {i j : ℕ} (h : i < j) : q * l i ≤ l j :=
  (H.gap i).trans (H.mono h)

lemma inv_le (H : Lac q l) (i : ℕ) : (l i)⁻¹ ≤ (q⁻¹) ^ i := by
  rw [inv_pow]; exact inv_anti₀ (pow_pos (by linarith [H.one_lt]) i) (H.pow_le i)

/-- `l j - l i ≥ (1 - 1/q) l j`. -/
lemma sub_ge (H : Lac q l) {i j : ℕ} (h : i < j) : (1 - q⁻¹) * l j ≤ l j - l i := by
  have h1 := H.lt_gap h
  have h2 : l i ≤ q⁻¹ * l j := by
    rw [le_inv_mul_iff₀ (by linarith [H.one_lt])]; exact h1
  linarith

lemma gap_pos (H : Lac q l) : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ H.one_lt)

end Lac

variable {q s : ℝ} {l : ℕ → ℝ} {h : ℕ → ℂ}

/-- The constant of the second moment estimate, whose error bound is `κ * s ^ 2 * c2 q`. -/
noncomputable def c2 (q : ℝ) : ℝ := 2 * (1 - q⁻¹)⁻¹ * cub q⁻¹

lemma Lac.c2_nonneg (H : Lac q l) : 0 ≤ c2 q := by
  have := H.gap_pos
  have := cub_nonneg (ρ := q⁻¹) (by have := H.one_lt; positivity)
  unfold c2; positivity

lemma norm_integral_S_le (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac q l) (hs : 0 ≤ s)
    (hh : ∀ i, ‖h i‖ ≤ s) (n : ℕ) : ‖∫ t, S h l n t ∂ν‖ ≤ κ * s * cub q⁻¹ := by
  have hq := H.one_lt
  unfold S
  rw [integral_finsetSum _ fun i _ => (integrable_ex (l i)).const_mul (h i)]
  calc _ ≤ ∑ i ∈ range n, ‖∫ t, h i * ex (l i) t ∂ν‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, κ * s * (((i : ℝ) + 1) ^ 3 * (q⁻¹) ^ i) := by
        refine sum_le_sum fun i _ => ?_
        rw [integral_const_mul, norm_mul]
        have h1 := hν (l i) (H.pos i).ne'
        rw [abs_of_pos (H.pos i)] at h1
        have h2 := H.inv_le i
        have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
        calc ‖h i‖ * ‖∫ t, ex (l i) t ∂ν‖ ≤ s * (κ * (q⁻¹) ^ i) := by
              gcongr
              · exact hh i
              · exact h1.trans (by rw [div_eq_mul_inv]; gcongr)
          _ = κ * s * (1 * (q⁻¹) ^ i) := by ring
          _ ≤ _ := by gcongr
    _ ≤ _ := by
        rw [← mul_sum]; gcongr
        exact sum_le_cub (by positivity) (inv_lt_one_of_one_lt₀ hq) n

/-- The correlation of a partial sum with a later frequency. -/
lemma norm_integral_S_mul_ex_le (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac q l) (hs : 0 ≤ s)
    (hh : ∀ i, ‖h i‖ ≤ s) (n : ℕ) :
    ‖∫ t, S h l n t * ex (-l n) t ∂ν‖ ≤ n * (s * κ * ((1 - q⁻¹)⁻¹ * (q⁻¹) ^ n)) := by
  have hg := H.gap_pos
  have e : ∀ t, S h l n t * ex (-l n) t = ∑ i ∈ range n, h i * ex (l i - l n) t := by
    intro t
    rw [S, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ex_mul, sub_eq_add_neg]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (integrable_ex _).const_mul (h i)]
  calc _ ≤ ∑ i ∈ range n, ‖∫ t, h i * ex (l i - l n) t ∂ν‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, s * κ * ((1 - q⁻¹)⁻¹ * (q⁻¹) ^ n) := by
        refine sum_le_sum fun i hi => ?_
        have hi := mem_range.1 hi
        have h1 := H.sub_ge hi
        have hp : 0 < (1 - q⁻¹) * l n := mul_pos hg (H.pos n)
        have h2 := hν (l i - l n) (by linarith)
        rw [abs_of_neg (by linarith)] at h2
        rw [integral_const_mul, norm_mul, mul_assoc s]
        gcongr
        · exact hh i
        · refine h2.trans ?_
          rw [div_eq_mul_inv]
          gcongr
          calc (-(l i - l n))⁻¹ ≤ ((1 - q⁻¹) * l n)⁻¹ := inv_anti₀ hp (by linarith)
            _ = (1 - q⁻¹)⁻¹ * (l n)⁻¹ := mul_inv _ _
            _ ≤ _ := by gcongr; exact H.inv_le n
    _ = _ := by simp

lemma normSq_add (a w : ℂ) : ‖a + w‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 + 2 * (a * starRingEnd ℂ w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma integrable_S_sq (hh : ∀ i, ‖h i‖ ≤ s) (n : ℕ) (k : ℕ) :
    Integrable (fun t => ‖S h l n t‖ ^ k) ν := by
  refine integrable_of_bdd' (by fun_prop) (C := (n * s) ^ k) fun t => ?_
  rw [abs_of_nonneg (by positivity)]
  gcongr; exact norm_S_le hh l n t


/-- The second moment. -/
lemma second_moment (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac q l) (hs : 0 ≤ s)
    (hh : ∀ i, ‖h i‖ ≤ s) (n : ℕ) :
    |∫ t, ‖S h l n t‖ ^ 2 ∂ν - ∑ i ∈ range n, ‖h i‖ ^ 2| ≤ κ * s ^ 2 * c2 q := by
  have hq := H.one_lt
  have hg := H.gap_pos
  have main : |∫ t, ‖S h l n t‖ ^ 2 ∂ν - ∑ i ∈ range n, ‖h i‖ ^ 2|
      ≤ ∑ i ∈ range n, 2 * (κ * s ^ 2 * (1 - q⁻¹)⁻¹) * (((i : ℝ) + 1) ^ 3 * (q⁻¹) ^ i) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have e : ∀ t, ‖S h l (n + 1) t‖ ^ 2 = ‖S h l n t‖ ^ 2 + ‖h n‖ ^ 2
          + 2 * (starRingEnd ℂ (h n) * (S h l n t * ex (-l n) t)).re := by
        intro t
        rw [S_succ, normSq_add, norm_mul, norm_ex, mul_one, map_mul, conj_ex]
        congr 3; ring
      have i1 : Integrable (fun t => S h l n t * ex (-l n) t) ν :=
        integrable_of_bdd (by fun_prop) (C := n * s) fun t => by
          rw [norm_mul, norm_ex, mul_one]; exact norm_S_le hh l n t
      have i2 := (i1.const_mul (starRingEnd ℂ (h n)))
      have i3 : Integrable (fun t => 2 * (starRingEnd ℂ (h n) * (S h l n t * ex (-l n) t)).re) ν :=
        i2.re.const_mul 2
      have i4 : Integrable (fun t => ‖S h l n t‖ ^ 2 + ‖h n‖ ^ 2) ν :=
        (integrable_S_sq (ν := ν) (l := l) hh n 2).add (integrable_const (‖h n‖ ^ 2))
      have e2 : ∫ t, ‖S h l (n + 1) t‖ ^ 2 ∂ν = ∫ t, ‖S h l n t‖ ^ 2 ∂ν + ‖h n‖ ^ 2
          + 2 * (starRingEnd ℂ (h n) * ∫ t, S h l n t * ex (-l n) t ∂ν).re := by
        simp only [e]
        rw [integral_add i4 i3, integral_const_mul, ← integral_const_mul (starRingEnd ℂ (h n))]
        have := integral_re i2
        simp only [RCLike.re_eq_complex_re] at this
        rw [this, integral_add (integrable_S_sq hh n 2) (integrable_const _)]
        simp
      rw [e2, sum_range_succ, sum_range_succ]
      have b := norm_integral_S_mul_ex_le hν hκ H hs hh n
      have b2 : |2 * (starRingEnd ℂ (h n) * ∫ t, S h l n t * ex (-l n) t ∂ν).re|
          ≤ 2 * (κ * s ^ 2 * (1 - q⁻¹)⁻¹) * (((n : ℝ) + 1) ^ 3 * (q⁻¹) ^ n) := by
        rw [abs_mul, abs_two]
        have h3 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
          have := n.cast_nonneg (α := ℝ)
          nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this]
        calc _ ≤ 2 * (‖h n‖ * ‖∫ t, S h l n t * ex (-l n) t ∂ν‖) := by
              gcongr
              refine (Complex.abs_re_le_norm _).trans ?_
              rw [norm_mul, RCLike.norm_conj]
          _ ≤ 2 * (s * (((n : ℝ) + 1) ^ 3 * (s * κ * ((1 - q⁻¹)⁻¹ * (q⁻¹) ^ n)))) := by
              gcongr
              · exact hh n
              · exact b.trans (by gcongr)
          _ = _ := by ring
      calc _ = |(∫ t, ‖S h l n t‖ ^ 2 ∂ν - ∑ i ∈ range n, ‖h i‖ ^ 2)
            + 2 * (starRingEnd ℂ (h n) * ∫ t, S h l n t * ex (-l n) t ∂ν).re| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih b2)
  refine main.trans ?_
  rw [← mul_sum]
  calc _ ≤ 2 * (κ * s ^ 2 * (1 - q⁻¹)⁻¹) * cub q⁻¹ := by
        gcongr; exact sum_le_cub (by positivity) (inv_lt_one_of_one_lt₀ hq) n
    _ = _ := by rw [c2]; ring

lemma norm_pow_four_add_le (a w : ℂ) :
    ‖a + w‖ ^ 4 ≤ ‖a‖ ^ 4 + 3 * ‖w‖ ^ 4 + 8 * (‖a‖ ^ 2 * ‖w‖ ^ 2)
      + 4 * (‖a‖ ^ 2 * (a * starRingEnd ℂ w).re) := by
  have h1 := normSq_add a w
  have h2 : ((a * starRingEnd ℂ w).re) ^ 2 ≤ ‖a‖ ^ 2 * ‖w‖ ^ 2 := by
    have := Complex.abs_re_le_norm (a * starRingEnd ℂ w)
    rw [norm_mul, RCLike.norm_conj] at this
    rw [← mul_pow, ← sq_abs]; gcongr
  have e : ‖a + w‖ ^ 4 = (‖a + w‖ ^ 2) ^ 2 := by ring
  rw [e, h1]
  set r := (a * starRingEnd ℂ w).re
  have h3 : 2 * r ≤ ‖a‖ ^ 2 + ‖w‖ ^ 2 := by
    have := h1 ▸ sq_nonneg ‖a + w‖
    nlinarith [sq_nonneg (‖a‖ - ‖w‖), sq_nonneg (‖a‖ * ‖w‖ - r), norm_nonneg a, norm_nonneg w,
      abs_le_of_sq_le_sq' (h2.trans_eq (mul_pow ‖a‖ ‖w‖ 2).symm) (by positivity)]
  nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖w‖)]

/-- The cubic correlation with a later frequency, for ratio at least 4. -/
lemma norm_integral_cubic_le (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac 4 l) (hs : 0 ≤ s)
    (hh : ∀ i, ‖h i‖ ≤ s) (n : ℕ) :
    ‖∫ t, (‖S h l n t‖ ^ 2 : ℝ) * (S h l n t * ex (-l n) t) ∂ν‖
      ≤ (n : ℝ) ^ 3 * (s ^ 3 * κ * (2 * (4⁻¹ : ℝ) ^ n)) := by
  have e : ∀ t, ((‖S h l n t‖ ^ 2 : ℝ) : ℂ) * (S h l n t * ex (-l n) t)
      = ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
        h i * h j * starRingEnd ℂ (h k) * ex (l i + l j - l k - l n) t := by
    intro t
    have h1 : ((‖S h l n t‖ ^ 2 : ℝ) : ℂ) = S h l n t * starRingEnd ℂ (S h l n t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have h2 : starRingEnd ℂ (S h l n t) = ∑ k ∈ range n, starRingEnd ℂ (h k) * ex (-l k) t := by
      simp [S, conj_ex]
    have h3 : ∀ i j k, h i * h j * starRingEnd ℂ (h k) * ex (l i + l j - l k - l n) t
        = h i * ex (l i) t * (h j * ex (l j) t * (starRingEnd ℂ (h k) * ex (-l k) t * ex (-l n) t))
        := by
      intro i j k
      have : ex (l i + l j - l k - l n) t = ex (l i) t * (ex (l j) t * (ex (-l k) t * ex (-l n) t))
          := by rw [ex_mul, ex_mul, ex_mul]; congr 1; ring
      rw [this]; ring
    simp only [h3, ← mul_sum, ← sum_mul]
    rw [← h2]
    simp only [S]
    ring
  simp only [e]
  have ii : ∀ i j k, Integrable (fun t => h i * h j * starRingEnd ℂ (h k)
      * ex (l i + l j - l k - l n) t) ν := fun i j k => (integrable_ex _).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => ii i j k]
  have b : ∀ i ∈ range n, ∀ j ∈ range n, ∀ k ∈ range n,
      ‖∫ t, h i * h j * starRingEnd ℂ (h k) * ex (l i + l j - l k - l n) t ∂ν‖
        ≤ s ^ 3 * κ * (2 * (4⁻¹ : ℝ) ^ n) := by
    intro i hi j hj k _
    have hi := H.lt_gap (mem_range.1 hi)
    have hj := H.lt_gap (mem_range.1 hj)
    have hk := H.pos k
    have hn := H.pos n
    have h2 := hν (l i + l j - l k - l n) (by linarith)
    rw [abs_of_neg (by linarith)] at h2
    rw [integral_const_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, pow_three',
      mul_assoc (s * s * s)]
    gcongr
    · exact hh i
    · exact hh j
    · exact hh k
    · refine h2.trans ?_
      rw [div_eq_mul_inv]
      gcongr
      calc (-(l i + l j - l k - l n))⁻¹ ≤ (l n / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        _ = 2 * (l n)⁻¹ := by rw [inv_div]; ring
        _ ≤ _ := by gcongr; exact H.inv_le n
  calc _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, s ^ 3 * κ * (2 * (4⁻¹ : ℝ) ^ n) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ii i j k]
        refine norm_sum_le_of_le _ fun j hj => ?_
        rw [integral_finsetSum _ fun k _ => ii i j k]
        exact norm_sum_le_of_le _ fun k hk => b i hi j hj k hk
    _ = _ := by simp; ring

/-- The fourth moment for ratio at least 4. -/
lemma fourth_moment_four (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac 4 l) (hs : 0 ≤ s)
    (hh : ∀ i, ‖h i‖ ≤ s) {n : ℕ} (hE : ∑ i ∈ range n, ‖h i‖ ^ 2 ≤ s ^ 2) :
    ∫ t, ‖S h l n t‖ ^ 4 ∂ν ≤ (11 + 8 * κ * c2 4 + 8 * κ * cub 4⁻¹) * s ^ 4 := by
  have hc := H.c2_nonneg
  have main : ∀ N ≤ n, ∫ t, ‖S h l N t‖ ^ 4 ∂ν
      ≤ ∑ i ∈ range N, ((11 + 8 * κ * c2 4) * s ^ 2 * ‖h i‖ ^ 2
        + 8 * κ * s ^ 4 * (((i : ℝ) + 1) ^ 3 * (4⁻¹ : ℝ) ^ i)) := by
    intro N hN
    induction N with
    | zero => simp [S]
    | succ N ih =>
      have ih := ih (by omega)
      rw [sum_range_succ]
      have i1 : Integrable (fun t => ((‖S h l N t‖ ^ 2 : ℝ) : ℂ) * (S h l N t * ex (-l N) t)) ν :=
        integrable_of_bdd (by fun_prop) (C := (N * s) ^ 2 * (N * s)) fun t => by
          rw [norm_mul, norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have := norm_S_le hh l N t
          gcongr
      have i2 := (i1.const_mul (starRingEnd ℂ (h N)))
      have i3 : Integrable (fun t => 4 * (starRingEnd ℂ (h N) *
          (((‖S h l N t‖ ^ 2 : ℝ) : ℂ) * (S h l N t * ex (-l N) t))).re) ν := i2.re.const_mul 4
      have j4 := integrable_S_sq (ν := ν) (l := l) hh N 4
      have j2 := integrable_S_sq (ν := ν) (l := l) hh N 2
      have i4 : Integrable (fun t => ‖S h l N t‖ ^ 4 + 3 * ‖h N‖ ^ 4) ν :=
        j4.add (integrable_const _)
      have i5 : Integrable (fun t => 8 * ‖h N‖ ^ 2 * ‖S h l N t‖ ^ 2) ν := j2.const_mul _
      have i6 : Integrable (fun t => ‖S h l N t‖ ^ 4 + 3 * ‖h N‖ ^ 4
          + 8 * ‖h N‖ ^ 2 * ‖S h l N t‖ ^ 2) ν := i4.add i5
      have e : ∀ t, ‖S h l (N + 1) t‖ ^ 4 ≤ ‖S h l N t‖ ^ 4 + 3 * ‖h N‖ ^ 4
          + 8 * ‖h N‖ ^ 2 * ‖S h l N t‖ ^ 2 + 4 * (starRingEnd ℂ (h N) *
          (((‖S h l N t‖ ^ 2 : ℝ) : ℂ) * (S h l N t * ex (-l N) t))).re := by
        intro t
        rw [S_succ]
        refine (norm_pow_four_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_ex, mul_one, map_mul, conj_ex, ← Complex.re_ofReal_mul]
        congr 1
        · ring
        · congr 2; ring
      have hsq : ∫ t, ‖S h l N t‖ ^ 2 ∂ν ≤ s ^ 2 * (1 + κ * c2 4) := by
        have h1 := (abs_le.1 (second_moment hν hκ H hs hh N)).2
        have h2 : ∑ i ∈ range N, ‖h i‖ ^ 2 ≤ s ^ 2 := le_trans
          (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity) hE
        linarith
      have hcu := norm_integral_cubic_le hν hκ H hs hh N
      have hcu2 : 4 * (starRingEnd ℂ (h N) * ∫ t, ((‖S h l N t‖ ^ 2 : ℝ) : ℂ)
          * (S h l N t * ex (-l N) t) ∂ν).re
          ≤ 8 * κ * s ^ 4 * (((N : ℝ) + 1) ^ 3 * (4⁻¹ : ℝ) ^ N) := by
        calc _ ≤ 4 * (‖h N‖ * ‖∫ t, ((‖S h l N t‖ ^ 2 : ℝ) : ℂ)
              * (S h l N t * ex (-l N) t) ∂ν‖) := by
              gcongr
              refine (Complex.re_le_norm _).trans ?_
              rw [norm_mul, RCLike.norm_conj]
          _ ≤ 4 * (s * (((N : ℝ) + 1) ^ 3 * (s ^ 3 * κ * (2 * (4⁻¹ : ℝ) ^ N)))) := by
              gcongr
              · exact hh N
              · refine hcu.trans ?_
                gcongr; linarith
          _ = _ := by ring
      have h4 : ‖h N‖ ^ 4 ≤ s ^ 2 * ‖h N‖ ^ 2 := by
        have : ‖h N‖ ^ 2 ≤ s ^ 2 := by gcongr; exact hh N
        nlinarith [sq_nonneg ‖h N‖]
      calc _ ≤ ∫ t, (‖S h l N t‖ ^ 4 + 3 * ‖h N‖ ^ 4
          + 8 * ‖h N‖ ^ 2 * ‖S h l N t‖ ^ 2 + 4 * (starRingEnd ℂ (h N) *
          (((‖S h l N t‖ ^ 2 : ℝ) : ℂ) * (S h l N t * ex (-l N) t))).re) ∂ν :=
            integral_mono (integrable_S_sq hh (N + 1) 4) (i6.add i3) e
        _ = ∫ t, ‖S h l N t‖ ^ 4 ∂ν + 3 * ‖h N‖ ^ 4
          + 8 * ‖h N‖ ^ 2 * ∫ t, ‖S h l N t‖ ^ 2 ∂ν + 4 * (starRingEnd ℂ (h N) *
          ∫ t, ((‖S h l N t‖ ^ 2 : ℝ) : ℂ) * (S h l N t * ex (-l N) t) ∂ν).re := by
            have := integral_re i2
            simp only [RCLike.re_eq_complex_re] at this
            rw [integral_add i6 i3, integral_const_mul 4, this,
              integral_const_mul (starRingEnd ℂ (h N)), integral_add i4 i5, integral_const_mul,
              integral_add j4 (integrable_const _)]
            simp
        _ ≤ _ := by
            have h8 : 8 * ‖h N‖ ^ 2 * ∫ t, ‖S h l N t‖ ^ 2 ∂ν
                ≤ 8 * ‖h N‖ ^ 2 * (s ^ 2 * (1 + κ * c2 4)) := by gcongr
            nlinarith
  refine (main n le_rfl).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  calc _ ≤ (11 + 8 * κ * c2 4) * s ^ 2 * s ^ 2 + 8 * κ * s ^ 4 * cub 4⁻¹ := by
        gcongr
        exact sum_le_cub (by norm_num) (by norm_num) n
    _ = _ := by ring

/-- The number of residue classes of indices in the fourth moment estimate. -/
lemma exists_step {q : ℝ} (hq : 1 < q) : ∃ p : ℕ, 0 < p ∧ 4 ≤ q ^ p := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt 4 hq
  refine ⟨p, Nat.pos_of_ne_zero ?_, hp.le⟩
  rintro rfl
  norm_num at hp

lemma Lac.pow_gap (H : Lac q l) (p i : ℕ) : q ^ p * l i ≤ l (i + p) := by
  have hq := H.one_lt
  induction p with
  | zero => simp
  | succ p ih =>
    calc q ^ (p + 1) * l i = q * (q ^ p * l i) := by ring
      _ ≤ q * l (i + p) := by gcongr
      _ ≤ _ := H.gap _

lemma S_split (h : ℕ → ℂ) (l : ℕ → ℝ) (p n : ℕ) (t : ℝ) :
    S h l (p * n) t = ∑ r ∈ range p, S (fun i => h (r + p * i)) (fun i => l (r + p * i)) n t := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    simp only [S_succ, sum_add_distrib]
    rw [← ih, S, S, mul_add, mul_one, sum_range_add]
    congr 1
    exact sum_congr rfl fun i _ => by rw [add_comm]

/-- The fourth moment for every ratio `q > 1`. -/
lemma fourth_moment (hq : 1 < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (κ : ℝ), Decay ν κ → 0 ≤ κ → κ ≤ 2 → ∀ (l : ℕ → ℝ) (h : ℕ → ℂ) (s : ℝ) (n : ℕ), Lac q l →
    0 ≤ s → (∀ i, ‖h i‖ ≤ s) → ∑ i ∈ range n, ‖h i‖ ^ 2 ≤ s ^ 2 →
    ∫ t, ‖S h l n t‖ ^ 4 ∂ν ≤ C * s ^ 4 := by
  obtain ⟨p, hp0, hp⟩ := exists_step hq
  have hc4 : 0 ≤ c2 4 := (⟨by norm_num, by norm_num, fun i => by
    rw [pow_succ]; linarith⟩ : Lac 4 fun i => 4 ^ i).c2_nonneg
  have hcub : 0 ≤ cub 4⁻¹ := cub_nonneg (by norm_num)
  refine ⟨(p : ℝ) ^ 4 * (11 + 16 * c2 4 + 16 * cub 4⁻¹), by positivity, ?_⟩
  intro ν _ κ hν hκ hκ2 l h s n H hs hh hE
  -- extend the coefficients by zero
  let g : ℕ → ℂ := fun i => if i < n then h i else 0
  have hg : ∀ i, ‖g i‖ ≤ s := fun i => by
    simp only [g]; split_ifs
    · exact hh i
    · simpa using hs
  have hzero : ∀ N ≥ n, ∑ i ∈ range N, ‖g i‖ ^ 2 ≤ s ^ 2 := by
    intro N hN
    refine le_trans (le_of_eq ?_) hE
    rw [← sum_subset (range_mono hN)]
    · exact sum_congr rfl fun i hi => by simp [g, mem_range.1 hi]
    · intro i _ hi; simp [g, mt mem_range.2 hi]
  have hSe : ∀ t, S h l n t = S g l (p * n) t := by
    intro t
    have hN : n ≤ p * n := Nat.le_mul_of_pos_left n hp0
    rw [S, S, ← sum_subset (range_mono hN)]
    · exact sum_congr rfl fun i hi => by simp [g, mem_range.1 hi]
    · intro i _ hi; simp [g, mt mem_range.2 hi]
  simp only [hSe, S_split]
  have hb : ∀ r ∈ range p, ∫ t, ‖S (fun i => g (r + p * i)) (fun i => l (r + p * i)) n t‖ ^ 4 ∂ν
      ≤ (11 + 16 * c2 4 + 16 * cub 4⁻¹) * s ^ 4 := by
    intro r hr
    have hL : Lac 4 fun i => l (r + p * i) := by
      refine ⟨by norm_num, H.one_le.trans (H.mono (Nat.zero_le _)), fun i => ?_⟩
      have := H.pow_gap p (r + p * i)
      have h2 := H.pos (r + p * i)
      calc 4 * l (r + p * i) ≤ q ^ p * l (r + p * i) := by gcongr
        _ ≤ _ := this.trans_eq (by congr 1; ring)
    have hsub : ∑ i ∈ range n, ‖g (r + p * i)‖ ^ 2 ≤ s ^ 2 := by
      have inj : Set.InjOn (fun i => r + p * i) (range n : Set ℕ) := fun a _ b _ hab =>
        Nat.eq_of_mul_eq_mul_left hp0 (Nat.add_left_cancel hab)
      rw [← sum_image (g := fun i => r + p * i) (f := fun i => ‖g i‖ ^ 2) inj]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (r + p * n + n)) ?_
        fun _ _ _ => by positivity) (hzero _ (by omega))
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      have hj := mem_range.1 hj
      have : p * j ≤ p * n := Nat.mul_le_mul_left p hj.le
      rw [mem_range]; omega
    refine (fourth_moment_four hν hκ hL hs (fun i => hg _) hsub).trans ?_
    gcongr ?_ * s ^ 4
    nlinarith
  calc _ ≤ ∫ t, (p : ℝ) ^ 3 * ∑ r ∈ range p,
        ‖S (fun i => g (r + p * i)) (fun i => l (r + p * i)) n t‖ ^ 4 ∂ν := by
        refine integral_mono ?_ ?_ fun t => ?_
        · refine integrable_of_bdd' (by fun_prop) (C := (p * (n * s)) ^ 4) fun t => ?_
          rw [abs_of_nonneg (by positivity)]
          gcongr
          refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => norm_S_le (fun i => hg _) _ n t).trans_eq (by simp))
        · exact (integrable_finsetSum _ fun r _ => integrable_S_sq (fun i => hg _) n 4).const_mul _
        · have h1 := pow_sum_div_card_le_sum_pow (s := range p) (f := fun r =>
            ‖S (fun i => g (r + p * i)) (fun i => l (r + p * i)) n t‖) (fun _ _ => norm_nonneg _) 3
          rw [card_range, div_le_iff₀ (by positivity)] at h1
          rw [mul_comm]
          refine le_trans ?_ h1
          gcongr
          exact norm_sum_le _ _
    _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ fun r _ => integrable_S_sq (fun i => hg _) n 4]
        calc _ ≤ (p : ℝ) ^ 3 * ∑ r ∈ range p, (11 + 16 * c2 4 + 16 * cub 4⁻¹) * s ^ 4 := by
              gcongr with r hr; exact hb r hr
          _ = _ := by simp; ring

end
end HadamardGapDeficiency
