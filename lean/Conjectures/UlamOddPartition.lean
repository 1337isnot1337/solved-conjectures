import Conjectures.UlamOddBound
import Conjectures.UlamOddGreedy

/-! Greedy partitioning at a single transition scale. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real
variable {d : ℕ}

theorem sufficient (hd : 2 ≤ d) (lo : Lower d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ⦃m : ℕ⦄ (H : Fin 2 → System (Fin n)),
      Inputs d H m → ∃ r, Split H r ∧ (r:ℝ) ≤ C * rate d n := by
  obtain ⟨c,hc,lower⟩ := lo
  let b := c/(1+(arity d:ℝ))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨24/b,by positivity,?_⟩
  filter_upwards [lower,eventually_gt_atTop 1] with n estimate hn
  have pn : 1 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨pm,pt⟩ := amounts pn d
  intro m H h
  refine decompose pm pt hb ?_ h
  intro u G input hu
  obtain ⟨F,piece,enough⟩ := estimate input hu
  refine ⟨F,piece,?_⟩
  calc
    _ ≤ b*((1+(arity d:ℝ))*twoRate d n u) :=
      mul_le_mul_of_nonneg_left (budget_le hd pn hu) hb.le
    _ = c*twoRate d n u := by
      rw [← mul_assoc]
      unfold b
      rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := enough

end
end Ulam.Odd
