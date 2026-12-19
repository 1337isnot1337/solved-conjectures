import Conjectures.SaxtonSides
import Conjectures.SaxtonCover

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K] {i : I}

theorem three_mid (h : Expands c ones R D) (hR : R.card = 3) (hn : ¬ Survives c ones R D)
    (hi : i ∈ R) : 3 ≤ (hits c D {i}).card ∧ (hits c D {i}).card ≤ 4 := by
  have hk : (R.erase i).card = 2 := by rw [card_erase_of_mem hi,hR]
  constructor
  · by_contra! hs
    have hh := singleton i (restrict h (singleton_subset_iff.mpr hi))
    have hs' : (R \ {i}).card ≤ 2 := by simp [sdiff_singleton_eq_erase,hk]
    exact hn (split_survives (singleton_subset_iff.mpr hi) hh
      (at_most_two hs' (small_delete h hi (by omega))))
  · by_contra! hs
    exact wide_delete hi hn (by omega)
      (at_most_two hk.le fun T ht => h T (ht.trans (erase_subset _ _)))

theorem three_zero (h : Expands c ones R D) (hR : R.card = 3) (hn : ¬ Survives c ones R D)
    (hi : i ∈ R) : ∃ p ∈ hits c D R, c i p = 0 := by
  have hhit := regular_iff.mpr h R subset_rfl (card_pos.mp (by omega))
  have hs := (three_mid h hR hn hi).2
  obtain ⟨p,hp,h₀⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : (hits c D {i}).card < (hits c D R).card)
  exact ⟨p,hp,by by_contra hh;exact h₀ (meets.mpr ⟨(in_hits.mp hp).1,hh⟩)⟩
end
end Saxton
