import Conjectures.PCFDiscardChance
import Conjectures.PCFDiscardChange

/-! Concentration for one slot with its previous history and external
neighbor proposals fixed. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

theorem Slot.mean (h : Slot ε n Q R J A L B S) :
    avg (count A L B J S) + ε/(100*R)*n ≤ ε*n/R := by
  have he := h.pos
  have hr := h.rounds_pos
  have e : avg (count A L B J S) = ∑ x ∈ S, prob (fun ω => Lost A L B J S ω x) :=
    avg_filter S (Lost A L B J S)
  have upper := sum_le_sum (s := S) (fun _ hx => h.chance hx)
  rw [sum_const,nsmul_eq_mul] at upper
  rw [e]
  apply (add_le_add_left (upper.trans (mul_le_mul_of_nonneg_right h.size
    (by positivity : (0:ℝ) ≤ 3*ε/10))) _).trans
  field_simp
  nlinarith only [mul_nonneg he.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem Slot.tail (h : Slot ε n Q R J A L B S) :
    prob (fun ω => ε*n/R < count A L B J S ω) ≤ exp (-((ε/(100*R))^2/16)*n) := by
  have he := h.pos
  have hr := h.rounds_pos
  have room : ε/(100*R) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.small,h.toRates.length]
  exact (prob_mono (fun _ e => lt_of_le_of_lt h.mean e)).trans
    (prob_upper _ S (variation A L B J S) (by positivity) room n h.card)

end Discard

end
end PCF
