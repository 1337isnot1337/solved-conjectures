import Conjectures.EightCycleBoundaryRandom
import Mathlib.Data.Nat.Choose.Bounds

namespace EightCycle.Boundary.Random
open Finset PCF Real
open scoped Classical
noncomputable section

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [Nonempty X]

/-- With m successes the sample contains an all-successful m-subset.
This form also applies after exposing other coordinates. -/
theorem upper {m : ℕ} {b : ℝ} (hb : 0 < b)
    (U : Finset A) (E : X → Prop) [DecidablePred E]
    (mean : 3*U.card * prob E * b ≤ m) :
    prob (fun w : A → X => m < (U.filter fun i => E (w i)).card) ≤ (1/b)^m := by
  let T := powersetCard m U
  let event (S : Finset A) (w : A → X) := ∀ i ∈ S, E (w i)
  have ev (S : Finset A) (hs : S ∈ T) : prob (event S) ≤ prob E ^ m := by
    unfold event
    rw [prob_all S (fun _ => E),prod_const,(mem_powersetCard.mp hs).2]
  refine (prob_mono ?_).trans ((prob_exists T event).trans ((sum_le_sum ev).trans ?_))
  · intro w hw
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (Nat.le_of_lt hw)
    exact ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩,
      fun i hi => (mem_filter.mp (hs hi)).2⟩
  rw [sum_const,nsmul_eq_mul,show T.card = U.card.choose m from card_powersetCard _ _]
  have h₀ := prob_nonneg E
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h : U.card * prob E ≤ (m:ℝ)/(3*b) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [mean])
  calc
    _ ≤ ((U.card:ℝ)^m/(m.factorial:ℝ)) * prob E ^ m :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (U.card * prob E)^m / m.factorial := by rw [div_mul_eq_mul_div,mul_pow]
    _ ≤ ((m:ℝ)/(3*b))^m / m.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) hf.le
    _ = ((m:ℝ)^m / m.factorial)/(3*b)^m := by rw [div_pow,div_right_comm]
    _ ≤ exp m / (3*b)^m := div_le_div_of_nonneg_right
      (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _) (by positivity)
    _ ≤ _ := by
      rw [← mul_one (m:ℝ),exp_nat_mul,← div_pow]
      refine pow_le_pow_left₀ (by positivity) (div_le_div_iff₀ (by positivity) hb |>.mpr ?_) _
      linarith only [mul_le_mul_of_nonneg_right exp_one_lt_three.le hb.le]

end
end EightCycle.Boundary.Random
