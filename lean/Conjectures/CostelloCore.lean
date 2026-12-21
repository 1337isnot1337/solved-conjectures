import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Normalized averages on residue classes. -/
namespace Costello
open Finset
noncomputable section

variable {q p : ℕ} [NeZero q] [NeZero p]

def avg (f : ZMod q → ℝ) := (∑ x, f x) / (q:ℝ)
def mean (f : ZMod q → ℂ) := (∑ x, f x) / (q:ℂ)

theorem avg_cast (f : ZMod q → ℝ) : (avg f:ℂ) = mean (fun x => (f x:ℂ)) := by
  simp [avg,mean]

@[simp] theorem avg_const (c : ℝ) : avg (fun _ : ZMod q => c) = c := by
  rw [avg,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

@[simp] theorem mean_const (c : ℂ) : mean (fun _ : ZMod q => c) = c := by
  rw [mean,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

theorem avg_nonneg {f : ZMod q → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem avg_mono {f g : ZMod q → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_le {f : ZMod q → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : avg f ≤ a :=
  (avg_mono h).trans (avg_const a).le

theorem norm_mean_le (f : ZMod q → ℂ) : ‖mean f‖ ≤ avg (fun x => ‖f x‖) := by
  rw [mean,avg,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem avg_add (f g : ZMod q → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,sum_add_distrib,add_div];rfl

theorem avg_sub (f g : ZMod q → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg,sum_sub_distrib,sub_div];rfl

theorem avg_mul (c : ℝ) (f : ZMod q → ℝ) : avg (fun x => c * f x) = c * avg f := by
  rw [avg,← mul_sum,mul_div_assoc];rfl

theorem avg_comm (f : ZMod q → ZMod p → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem mean_add (f g : ZMod q → ℂ) : mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean,sum_add_distrib,add_div];rfl

theorem mean_sub (f g : ZMod q → ℂ) : mean (fun x => f x - g x) = mean f - mean g := by
  rw [mean,sum_sub_distrib,sub_div];rfl

theorem mean_mul (c : ℂ) (f : ZMod q → ℂ) : mean (fun x => c * f x) = c * mean f := by
  rw [mean,← mul_sum,mul_div_assoc];rfl

theorem mean_mul' (f : ZMod q → ℂ) (c : ℂ) : mean (fun x => f x * c) = mean f * c := by
  rw [mean,← sum_mul,← div_mul_eq_mul_div];rfl

theorem mean_comm (f : ZMod q → ZMod p → ℂ) :
    mean (fun x => mean (f x)) = mean (fun y => mean fun x => f x y) := by
  simp only [mean,← sum_div]
  rw [sum_comm,div_right_comm]

theorem mean_sum {I : Type} (s : Finset I) (f : I → ZMod q → ℂ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

end
end Costello
