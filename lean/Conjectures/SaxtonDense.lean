import Conjectures.SaxtonMany
import Conjectures.SaxtonPermanent

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K]

theorem frequent_permanent
    (h : ∀ i ∈ R, 2 * R.card ≤ (hits c D {i}).card + 1) :
    FullPermanent c R D := by
  apply permanent_iff.mpr
  apply wide
  intro i hi _
  simpa [budget] using h i hi

theorem dense_permanent (h : ∀ i ∈ R, ∀ j ∈ D, c i j ≠ 0)
    (hn : 2 * R.card ≤ D.card + 1) : FullPermanent c R D := by
  apply frequent_permanent
  intro i hi
  have he : hits c D {i} = D := by
    ext j
    simp only [in_hits]
    exact ⟨And.left,fun hj => ⟨hj,i,mem_singleton_self _,h i hi j hj⟩⟩
  rw [he]
  exact hn

theorem dense_regular (h : ∀ i ∈ R, ∀ j ∈ D, c i j ≠ 0)
    (hr : regular c R D) : FullPermanent c R D := by
  apply dense_permanent h
  rcases R.eq_empty_or_nonempty with rfl|hn
  · simp
  exact (hr R subset_rfl hn).trans (Nat.add_le_add_right (card_le_card (hits_sub _ _ _)) 1)
end
end Saxton
