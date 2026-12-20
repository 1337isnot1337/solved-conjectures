import Conjectures.PCFDiscardLoss

/-! A two-coordinate bound for the loss count with the other tapes fixed. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

omit [DecidableEq C]

def count (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ) (S : Finset V)
    (u : Tape V C) := ((losses A L B J S u).card:ℝ)

private theorem count_le (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (x : V) (u v : Tape V C) (same : ∀ i, i ≠ x → u i = v i) :
    count A L B J S u - count A L B J S v ≤ if x ∈ S then 2 else 0 := by
  have e := loss_diff A L B J S x u v same
  have h := card_sdiff_add_card_inter (losses A L B J S u) (losses A L B J S v)
  have l : (losses A L B J S u ∩ losses A L B J S v).card ≤ (losses A L B J S v).card :=
    card_le_card inter_subset_right
  rw [sub_le_iff_le_add]
  unfold count
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx] at e ⊢
    exact_mod_cast (by omega : (losses A L B J S u).card ≤ 2 + (losses A L B J S v).card)
  rw [ite_eq_right hx] at e ⊢
  exact_mod_cast (by omega : (losses A L B J S u).card ≤ 0 + (losses A L B J S v).card)

theorem variation (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) : Changes (fun x => if x ∈ S then 2 else 0) (count A L B J S) := by
  intro x u v same
  rw [abs_sub_le_iff]
  exact ⟨count_le _ _ _ _ _ x u v same,count_le _ _ _ _ _ x v u fun i hi => (same i hi).symm⟩

end Discard

end
end PCF
