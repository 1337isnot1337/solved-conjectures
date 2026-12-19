import Conjectures.SaxtonMiddle
import Conjectures.SaxtonCross

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K] {i k : I} {p : J}

theorem three_forced (h : Expands c ones R D) (hR : R.card = 3)
    (hn : ¬ Survives c ones R D) (hi : i ∈ R) (hp : p ∈ hits c D R)
    (hz : c i p = 0) (hk : k ∈ R.erase i) : c k p ≠ 0 := by
  intro h₀
  obtain ⟨hp',l,hl,hlp⟩ := in_hits.mp hp
  have hkl : k ≠ l := by rintro rfl; contradiction
  have he : R.erase i = {k,l} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hk (singleton_subset_iff.mpr ?_)) ?_
    · exact mem_erase.mpr ⟨by rintro rfl;contradiction,hl⟩
    · simp [card_erase_of_mem hi,hR,hkl]
  have hw := (three_mid h hR hn (mem_of_mem_erase hk)).1
  obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < (hits c D {k}).card)
  obtain ⟨hq',hkq⟩ := meets.mp hq
  have hpq : p ≠ q := by rintro rfl; contradiction
  have hh := cross hi hkl he hn (three_mid h hR hn hi).1 hp' hz hq' hpq
  rw [h₀,zero_mul,zero_add] at hh
  exact mul_ne_zero hlp hkq hh

theorem three_rows (h : Expands c ones R D) (hR : R.card = 3) :
    Survives c ones R D := by
  by_contra hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp
    (show (R.erase i).card = 2 by rw [card_erase_of_mem hi,hR])
  have hk : k ∈ R.erase i := by simp [he]
  have hl : l ∈ R.erase i := by simp [he]
  obtain ⟨p,hp,hz⟩ := three_zero h hR hn hi
  obtain ⟨q,hq,hz'⟩ := three_zero h hR hn (mem_of_mem_erase hk)
  have h₁ := three_forced h hR hn hi hp hz hk
  have h₂ := three_forced h hR hn (mem_of_mem_erase hk) hq hz'
    (mem_erase.mpr ⟨hkl.symm,mem_of_mem_erase hl⟩)
  have hpq : p ≠ q := by rintro rfl; contradiction
  have hv := cross hi hkl he hn (three_mid h hR hn hi).1 (in_hits.mp hp).1 hz
    (in_hits.mp hq).1 hpq
  rw [hz',mul_zero,add_zero] at hv
  exact mul_ne_zero h₁ h₂ hv

theorem regular_three (hc : R.card ≤ 3) (h : regular c R D) : FullPermanent c R D := by
  rcases lt_or_eq_of_le hc with hR|hR
  · exact regular_two (by omega) h
  exact permanent_iff.mpr (three_rows (regular_iff.mp h) hR)
end
end Saxton
