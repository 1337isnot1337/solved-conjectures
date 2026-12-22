import Conjectures.CliqueFreePackingSharpTails
import Conjectures.CliqueFreePackingSharpConcentration

/-! Turn the size-biased dyadic weights into probabilities by dividing
by the corresponding positive values. The unused probability is placed
at zero. -/

namespace CliqueFreePacking.Sharp
open Finset Drift
noncomputable section

def gate (R h x : ℝ) : ℝ := if h*x ≤ R then 1 else 0

namespace Dyadic

abbrev Draw (m : ℕ) := Option (Fin (m+1))

variable {α L U ε R h : ℝ} {m : ℕ}

def value (L : ℝ) (m : ℕ) : Draw m → ℝ
  | none => 0
  | some i => amount L m i

def prob (α L : ℝ) (m : ℕ) : Draw m → ℝ
  | none => 1-∑ i, weight α m i / amount L m i
  | some i => weight α m i / amount L m i

theorem prob_sum (α L : ℝ) (m : ℕ) : ∑ i, prob α L m i = 1 := by
  rw [Fintype.sum_option]
  simp only [prob]
  ring

theorem positive_mass (a : Cutoff α L U ε m) :
    ∑ i, prob α L m (some i) ≤ 1/L := by
  have hl := zero_lt_one.trans_le a.low
  calc
    _ ≤ ∑ i, weight α m i / L := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (weight_nn a.alpha a.small m i)
        hl ?_
      linarith only [(amount_bounds hl m i).1,hl]
    _ = _ := by rw [← sum_div,weight_sum]

theorem prob_nn (a : Cutoff α L U ε m) (j : Draw m) : 0 ≤ prob α L m j := by
  cases j with
  | none =>
    have h := (positive_mass a).trans a.reciprocal
    simp only [prob] at *
    linarith only [h,a.small]
  | some i =>
    have hl := zero_lt_one.trans_le a.low
    exact div_nonneg (weight_nn a.alpha a.small m i)
      (le_trans (by positivity : 0 ≤ 2*L) (amount_bounds hl m i).1)

theorem value_bounds (a : Cutoff α L U ε m) (j : Draw m) :
    0 ≤ value L m j ∧ value L m j ≤ U := by
  have hl := zero_lt_one.trans_le a.low
  cases j with
  | none => exact ⟨le_rfl,le_trans (by positivity) a.high⟩
  | some i =>
    obtain ⟨he,hu⟩ := amount_bounds hl m i
    exact ⟨by exact (show 0 ≤ 2*L by positivity).trans he,hu.trans a.high⟩

theorem mean_eq (a : Cutoff α L U ε m) :
    mean (prob α L m) (value L m) = 1 := by
  have hl := zero_lt_one.trans_le a.low
  rw [mean,Fintype.sum_option]
  simp only [prob,value,mul_zero,zero_add]
  refine (sum_congr rfl fun i _ => ?_).trans (weight_sum α m)
  exact div_mul_cancel₀ _ (ne_of_gt ((show 0 < 2*L by positivity).trans_le (amount_bounds hl m i).1))

theorem lost_eq (α L : ℝ) (m : ℕ) (hr : 0 < R) (h : ℝ) :
    mean (prob α L m) (fun j => 1-gate R h (value L m j)) = tail α L R m h := by
  have ht : gate R h 0 = 1 := by simp [gate,hr.le]
  rw [mean,Fintype.sum_option]
  simp only [prob,value,ht,sub_self,mul_zero,zero_add,tail,avg]
  refine sum_congr rfl fun i _ => ?_
  unfold gate
  by_cases hi : h*amount L m i ≤ R
  · simp [hi,not_lt.mpr hi]
  simp [hi,lt_of_not_ge hi,div_eq_mul_inv]

theorem cost_eq (a : Cutoff α L U ε m) (R h : ℝ) :
    mean (prob α L m) (fun j => value L m j * (1-gate R h (value L m j))) =
      psi α L R m h := by
  have hl := zero_lt_one.trans_le a.low
  rw [mean,Fintype.sum_option]
  simp only [prob,value,zero_mul,mul_zero,zero_add,psi,avg]
  refine sum_congr rfl fun i _ => ?_
  have hi := (show 0 < 2*L by positivity).trans_le (amount_bounds hl m i).1
  by_cases he : h*amount L m i ≤ R
  · simp [gate,he,not_lt.mpr he]
  simp [gate,he,lt_of_not_ge he,div_mul_cancel₀ _ hi.ne']

theorem second_eq (a : Cutoff α L U ε m) (R h : ℝ) :
    mean (prob α L m) (fun j => (value L m j)^2 * gate R h (value L m j)) =
      survive α L R m h := by
  have hl := zero_lt_one.trans_le a.low
  rw [mean,Fintype.sum_option]
  simp only [prob,value,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add,survive,avg]
  refine sum_congr rfl fun i _ => ?_
  have hi := (show 0 < 2*L by positivity).trans_le (amount_bounds hl m i).1
  by_cases he : h*amount L m i ≤ R
  · simp only [gate,he,ite_true,mul_one,pow_two,← mul_assoc,div_mul_cancel₀ _ hi.ne']
  simp [gate,he]

end Dyadic
end
end CliqueFreePacking.Sharp
