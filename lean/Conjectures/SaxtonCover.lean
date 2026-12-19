import Conjectures.SaxtonDeficit
import Conjectures.SaxtonFreeze
import Conjectures.SaxtonTwoRows

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- The precise use of the permanent theorem in the essential-cover
lower bound. Only regular subsystems of the given family are required. -/
theorem cover_lower [Finite J] {b : I → K} (hc : Essential c b R D)
    (hp : ∀ S ⊆ R, ∀ B ⊆ D, regular c S B → FullPermanent c S B) :
    (D.card + 1) / 2 + 1 ≤ R.card := by
  by_contra! hn
  obtain ⟨i,hi,_⟩ := hc.1 (fun _ => 0) (fun _ => Or.inl rfl)
  obtain ⟨S,hs,hsr⟩ := regular_remainder hc.2.2 (by omega) ⟨i,hi⟩
  exact escape (hc.2.1 S hs) (hp _ sdiff_subset _ sdiff_subset hsr) hc.1

theorem at_most_two [CharZero K] (hc : R.card ≤ 2) (h : Expands c a R D) :
    Survives c a R D := by
  match hR : R.card with
  | 0 => rw [card_eq_zero.mp hR]; exact empty _ _ _
  | 1 =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp hR
    exact singleton i h
  | 2 =>
    obtain ⟨i,k,hik,rfl⟩ := card_eq_two.mp hR
    exact two_rows h hik
  | _+3 => omega

theorem regular_two [CharZero K] (hc : R.card ≤ 2) (h : regular c R D) :
    FullPermanent c R D :=
  permanent_iff.mpr (at_most_two hc (regular_iff.mp h))

theorem cover_two [Finite J] [CharZero K] {b : I → K} (hc : Essential c b R D)
    (hr : R.card ≤ 2) : (D.card + 1) / 2 + 1 ≤ R.card :=
  cover_lower hc (fun _ hS _ _ h => regular_two ((card_le_card hS).trans hr) h)
end
end Saxton
