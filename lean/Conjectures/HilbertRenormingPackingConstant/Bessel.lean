import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Field.Power

/-!
# The Bessel function `J_200` and the bound `j_200 < 423/2`

For an integer order `ν`, the Bessel function of the first kind is
`J_ν(x) = ∑_k (-1)^k (x/2)^(2k+ν) / (k! (k+ν)!)`, and `j_ν` denotes its smallest positive zero.
We prove `J_200(423/2) < 0` and `J_200(2) > 0`, hence `j_200 < 423/2` by the intermediate value
theorem, and the numerical inequality `(423/2)^400 · 2^200 < (200!)² · 4^400` of Section 2.
The finite sums are evaluated exactly by the kernel (`decide +kernel` on integers).
-/

namespace HilbertRenormingPackingConstant

open Finset Filter Topology Set
open scoped Nat

/-- The nonnegative coefficient `(x/2)^(2k+ν) / (k! (k+ν)!)`. -/
noncomputable def besselCoeff (ν k : ℕ) (x : ℝ) : ℝ := (x / 2) ^ (2 * k + ν) / ((k ! : ℝ) * ((k + ν)! : ℝ))

/-- The Bessel function of the first kind of integer order `ν`. -/
noncomputable def besselJ (ν : ℕ) (x : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * besselCoeff ν k x

/-- The smallest positive zero `j_ν` of `J_ν` (the infimum of its positive zeros). -/
noncomputable def besselZero (ν : ℕ) : ℝ := sInf {x : ℝ | 0 < x ∧ besselJ ν x = 0}

theorem besselCoeff_nonneg (ν k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselCoeff ν k x := by
  unfold besselCoeff; positivity

theorem besselCoeff_mono (ν k : ℕ) {x q : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) :
    besselCoeff ν k x ≤ besselCoeff ν k q := by
  unfold besselCoeff
  gcongr

theorem besselCoeff_succ (ν k : ℕ) (x : ℝ) :
    besselCoeff ν (k + 1) x = besselCoeff ν k x * ((x / 2) ^ 2 / ((k + 1) * (k + 1 + ν))) := by
  unfold besselCoeff
  rw [show 2 * (k + 1) + ν = (2 * k + ν) + 2 by ring, pow_add, Nat.factorial_succ,
    show k + 1 + ν = (k + ν) + 1 by ring, Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (k ! : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((k + ν)! : ℝ) := by positivity
  field_simp
  ring

theorem summable_besselCoeff (ν : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Summable fun k => besselCoeff ν k q := by
  refine Summable.of_nonneg_of_le (fun k => besselCoeff_nonneg ν k hq) (fun k => ?_)
    ((Real.summable_pow_div_factorial ((q / 2) ^ 2)).mul_left ((q / 2) ^ ν))
  unfold besselCoeff
  rw [pow_add, pow_mul, mul_div_assoc', mul_comm ((q / 2) ^ ν)]
  have h1 : (0 : ℝ) < (k ! : ℝ) := by positivity
  have h2 : (1 : ℝ) ≤ ((k + ν)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [div_le_div_iff₀ (by positivity) h1]
  have h3 : 0 ≤ ((q / 2) ^ 2) ^ k * (q / 2) ^ ν := by positivity
  have h4 : (k ! : ℝ) ≤ k ! * (k + ν)! := le_mul_of_one_le_right h1.le h2
  exact mul_le_mul_of_nonneg_left h4 h3

theorem summable_besselTerm (ν : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun k => (-1 : ℝ) ^ k * besselCoeff ν k x :=
  Summable.of_norm_bounded (summable_besselCoeff ν hx) fun k => by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (besselCoeff_nonneg ν k hx)]

theorem continuousOn_besselJ (ν : ℕ) {q : ℝ} (hq : 0 ≤ q) : ContinuousOn (besselJ ν) (Icc 0 q) := by
  refine continuousOn_tsum (fun k => ?_) (summable_besselCoeff ν hq) (fun k x hx => ?_)
  · unfold besselCoeff
    fun_prop
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (besselCoeff_nonneg ν k hx.1)]
    exact besselCoeff_mono ν k hx.1 hx.2

/-- Splitting off the first `K` terms; the tail is an alternating series. -/
theorem besselJ_split (ν K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselJ ν x = ∑ k ∈ range K, (-1 : ℝ) ^ k * besselCoeff ν k x +
      (-1 : ℝ) ^ K * ∑' i, (-1 : ℝ) ^ i * besselCoeff ν (i + K) x := by
  unfold besselJ
  rw [← (summable_besselTerm ν hx).sum_add_tsum_nat_add K, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  rw [pow_add]; ring

/-- Bounds for an alternating tail with antitone nonnegative terms. -/
theorem alternating_tail_bounds {f : ℕ → ℝ} (hf : Antitone f) (hs : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) :
    0 ≤ ∑' i, (-1 : ℝ) ^ i * f i ∧ f 0 - f 1 ≤ ∑' i, (-1 : ℝ) ^ i * f i ∧
      ∑' i, (-1 : ℝ) ^ i * f i ≤ f 0 := by
  have hs' : Summable fun i => (-1 : ℝ) ^ i * f i :=
    Summable.of_norm_bounded hs fun i => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hf0 i)]
  have ht := hs'.hasSum.tendsto_sum_nat
  refine ⟨?_, ?_, ?_⟩
  · simpa using Antitone.alternating_series_le_tendsto ht hf 0
  · have := Antitone.alternating_series_le_tendsto ht hf 1
    simpa [Finset.sum_range_succ] using this
  · have := Antitone.tendsto_le_alternating_series ht hf 0
    simpa using this

/-- The integer form of the partial sum `∑_{k ≤ 166} (-1)^k b_k(423/2)`, scaled by
`16^166 · 166! · 366! / (423/4)^200`. -/
def scaledTerm (k : ℕ) : ℕ :=
  423 ^ (2 * k) * 16 ^ (166 - k) * (166 ! / k !) * (366 ! / (k + 200)!)

/-- Exact kernel evaluation of the alternating partial sum (the computation of `check.py`). -/
theorem scaled_partial_sum_neg :
    (∑ k ∈ range 167, (-1 : ℤ) ^ k * (scaledTerm k : ℤ)) < 0 := by
  decide +kernel

theorem besselCoeff_q_eq (k : ℕ) (hk : k ≤ 166) :
    besselCoeff 200 k (423 / 2) = (scaledTerm k : ℝ) *
      ((423 / 4 : ℝ) ^ 200 / ((16 : ℝ) ^ 166 * (166 ! : ℝ) * (366 ! : ℝ))) := by
  obtain ⟨m, hm⟩ : ∃ m, 166 = k + m := ⟨166 - k, by omega⟩
  have hA : k ! ∣ (k + m)! := Nat.factorial_dvd_factorial (by omega)
  have hB : (k + 200)! ∣ 366 ! := Nat.factorial_dvd_factorial (by omega)
  obtain ⟨A, hA'⟩ := hA
  obtain ⟨B, hB'⟩ := hB
  have hkA : (k + m)! / k ! = A := by rw [hA']; exact Nat.mul_div_cancel_left _ (Nat.factorial_pos _)
  have hkB : 366 ! / (k + 200)! = B := by rw [hB']; exact Nat.mul_div_cancel_left _ (Nat.factorial_pos _)
  unfold scaledTerm besselCoeff
  rw [hm, hkA, hkB, show k + m - k = m by omega, hA', hB']
  push_cast
  have h1 : (0 : ℝ) < (k ! : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((k + 200)! : ℝ) := by positivity
  have hA0 : (A : ℝ) ≠ 0 := by
    intro h
    have : A = 0 := by exact_mod_cast h
    rw [this, mul_zero] at hA'
    exact Nat.factorial_ne_zero _ hA'
  have hB0 : (B : ℝ) ≠ 0 := by
    intro h
    have : B = 0 := by exact_mod_cast h
    rw [this, mul_zero] at hB'
    exact Nat.factorial_ne_zero _ hB'
  rw [show (423 / 2 / 2 : ℝ) = 423 / 4 by norm_num, pow_add, pow_add, pow_mul, pow_mul]
  field_simp
  rw [← mul_pow]
  norm_num

/-- `J_200(423/2) < 0`. -/
theorem besselJ_q_neg : besselJ 200 (423 / 2) < 0 := by
  have hx : (0 : ℝ) ≤ 423 / 2 := by norm_num
  rw [besselJ_split 200 167 hx]
  set f : ℕ → ℝ := fun i => besselCoeff 200 (i + 167) (423 / 2) with hf
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun i => ?_
    simp only [hf]
    rw [show i + 1 + 167 = (i + 167) + 1 by ring, besselCoeff_succ]
    have h0 := besselCoeff_nonneg 200 (i + 167) hx
    have h3 : (423 / 2 / 2 : ℝ) ^ 2 / ((((i + 167 : ℕ) : ℝ) + 1) * (((i + 167 : ℕ) : ℝ) + 1 + 200))
        ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      nlinarith
    calc besselCoeff 200 (i + 167) (423 / 2) * _ ≤ besselCoeff 200 (i + 167) (423 / 2) * 1 := by
          push_cast at h3 ⊢
          exact mul_le_mul_of_nonneg_left h3 h0
      _ = _ := mul_one _
  have hsum : Summable f :=
    (summable_nat_add_iff 167).2 (summable_besselCoeff 200 hx)
  obtain ⟨htail, -, -⟩ := alternating_tail_bounds hanti hsum fun i => besselCoeff_nonneg _ _ hx
  have hS : ∑ k ∈ range 167, (-1 : ℝ) ^ k * besselCoeff 200 k (423 / 2) < 0 := by
    have hc : (0 : ℝ) < (423 / 4 : ℝ) ^ 200 / ((16 : ℝ) ^ 166 * (166 ! : ℝ) * (366 ! : ℝ)) := by
      positivity
    have : ∑ k ∈ range 167, (-1 : ℝ) ^ k * besselCoeff 200 k (423 / 2) =
        ((∑ k ∈ range 167, (-1 : ℤ) ^ k * (scaledTerm k : ℤ) : ℤ) : ℝ) *
          ((423 / 4 : ℝ) ^ 200 / ((16 : ℝ) ^ 166 * (166 ! : ℝ) * (366 ! : ℝ))) := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [besselCoeff_q_eq k (by simp at hk; omega)]
      ring
    rw [this]
    have hneg : ((∑ k ∈ range 167, (-1 : ℤ) ^ k * (scaledTerm k : ℤ) : ℤ) : ℝ) < 0 := by
      exact_mod_cast scaled_partial_sum_neg
    exact mul_neg_of_neg_of_pos hneg hc
  have : (-1 : ℝ) ^ 167 = -1 := by norm_num
  rw [this]
  simp only [hf] at htail
  linarith

/-- `J_200(2) > 0`. -/
theorem besselJ_two_pos : 0 < besselJ 200 2 := by
  have hx : (0 : ℝ) ≤ 2 := by norm_num
  rw [besselJ_split 200 0 hx]
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, add_zero]
  set f : ℕ → ℝ := fun i => besselCoeff 200 i 2 with hf
  have hratio : ∀ i, f (i + 1) = f i * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 200))) := by
    intro i
    simp only [hf]
    rw [besselCoeff_succ]
    norm_num
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun i => ?_
    rw [hratio]
    have h0 : 0 ≤ f i := besselCoeff_nonneg _ _ hx
    have : 1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 200)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc f i * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 200))) ≤ f i * 1 :=
          mul_le_mul_of_nonneg_left this h0
      _ = f i := mul_one _
  have hsum : Summable f := summable_besselCoeff 200 hx
  obtain ⟨-, h2, -⟩ := alternating_tail_bounds hanti hsum fun i => besselCoeff_nonneg _ _ hx
  have hf0 : 0 < f 0 := by simp only [hf, besselCoeff]; positivity
  have hf1 : f 1 = f 0 * (1 / 201) := by rw [hratio 0]; norm_num
  simp only [hf] at h2 hf1 hf0 ⊢
  linarith

/-- `0 ≤ j_200 < 423/2`. -/
theorem besselZero_200_lt : 0 ≤ besselZero 200 ∧ besselZero 200 < 423 / 2 := by
  have hcont : ContinuousOn (besselJ 200) (Icc 2 (423 / 2)) :=
    (continuousOn_besselJ 200 (q := 423 / 2) (by norm_num)).mono
      (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num) hcont
    ⟨besselJ_q_neg.le, besselJ_two_pos.le⟩
  have hxq : x < 423 / 2 := by
    rcases hx.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hx0; linarith [besselJ_q_neg]
  have hmem : x ∈ {x : ℝ | 0 < x ∧ besselJ 200 x = 0} := ⟨by linarith [hx.1], hx0⟩
  refine ⟨le_csInf ⟨x, hmem⟩ fun y hy => hy.1.le, ?_⟩
  exact lt_of_le_of_lt (csInf_le ⟨0, fun y hy => hy.1.le⟩ hmem) hxq

set_option exponentiation.threshold 1000 in
/-- The second inequality of Section 2: `(423/2)^400 · 2^200 < (200!)² · 4^400`. -/
theorem levenshtein_numeric :
    (423 / 2 : ℝ) ^ 400 * 2 ^ 200 < ((200 ! : ℕ) : ℝ) ^ 2 * 4 ^ 400 := by
  have h : (423 ^ 400 * 2 ^ 200 : ℕ) < (200 !) ^ 2 * 4 ^ 400 * 2 ^ 400 := by decide +kernel
  have h' : ((423 ^ 400 * 2 ^ 200 : ℕ) : ℝ) < (((200 !) ^ 2 * 4 ^ 400 * 2 ^ 400 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [div_pow]
  have : (0 : ℝ) < 2 ^ 400 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ this]
  linarith

set_option exponentiation.threshold 1000 in
/-- `j_200^400 / ((200!)² 4^400) < 2^(-200)`: Levenshtein's bound is below `2^(-200)`. -/
theorem levenshtein_bound_lt :
    besselZero 200 ^ 400 / ((200 ! : ℝ) ^ 2 * 4 ^ 400) < 1 / 2 ^ 200 := by
  obtain ⟨h0, h1⟩ := besselZero_200_lt
  have hp : besselZero 200 ^ 400 ≤ (423 / 2 : ℝ) ^ 400 := pow_le_pow_left₀ h0 h1.le 400
  have hn := levenshtein_numeric
  have hd : (0 : ℝ) < (200 ! : ℝ) ^ 2 * 4 ^ 400 := by positivity
  rw [div_lt_div_iff₀ hd (by positivity)]
  nlinarith

end HilbertRenormingPackingConstant
