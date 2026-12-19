import Conjectures.SaxtonRaise
import Conjectures.SaxtonInduction

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

omit [DecidableEq I] [DecidableEq J] in
theorem zero_budget (c : I → J → K) (D : Finset J) (h : budget a R = 0) :
    Survives c a R D := by
  have hz : ∀ i ∈ R, a i = 0 := sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h
  have ht : target a R = 0 := sum_eq_zero fun i hi => by rw [hz i hi,Finsupp.single_zero]
  exact ⟨∅,empty_subset _,by simp [h],by simp [weight,ht,product]⟩

theorem enough_columns {q : ℕ} (h : Sufficient c R D q)
    (hD : budget a R + q ≤ D.card + 1) : Survives c a R D := by
  induction hn : budget a R generalizing a with
  | zero => exact zero_budget _ _ hn
  | succ n ih =>
    have hx : ∃ i ∈ R, 0 < a i := by
      by_contra! hz
      have h0 : budget a R = 0 := sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hz i hi)
      omega
    obtain ⟨i,hi,ha⟩ := hx
    have hl := lower_budget hi ha
    obtain ⟨B,hB,hb,hw⟩ := ih (a:=lower a i) (by omega) (by omega)
    have hp := h (D \ B) sdiff_subset (by rw [card_sdiff_of_subset hB];omega)
    obtain ⟨j,hj,hv⟩ := insert_weight hi ha hw hp
    obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
    exact ⟨insert j B,insert_subset hj' hB,by rw [card_insert_of_notMem hj'',hb,hl],hv⟩

/-- In particular, when every set of as many columns as rows spans,
the weighted conclusion holds over every field. -/
theorem full_spark (h : Sufficient c R D R.card) (he : Expands c a R D) :
    Survives c a R D := by
  rcases R.eq_empty_or_nonempty with rfl|hn
  · exact empty _ _ _
  exact enough_columns h ((he R subset_rfl hn).trans
    (Nat.add_le_add_right (card_le_card (hits_sub _ _ _)) 1))

end
end Saxton
