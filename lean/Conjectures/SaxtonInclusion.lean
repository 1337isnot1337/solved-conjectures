import Conjectures.SaxtonSlices

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [DecidableEq J] [CharZero K]
  {W : Finset J} {u : Finset J → K} {w : J → K} {m : ℕ}

/-- Weighted inclusion between two consecutive layers of the Boolean
lattice is injective if at least 2m+1 of the weights are nonzero. -/
theorem ZeroSum.vanish (h : ZeroSum D m w u) (hw : W ⊆ D) (hn : 2*m < W.card)
    (hw' : ∀ i ∈ W, w i ≠ 0) (hb : B ⊆ D) (hm : B.card = m) : u B = 0 := by
  induction m generalizing D B W u with
  | zero =>
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < W.card)
    have he := h {p} (singleton_subset_iff.mpr (hw hp)) (by simp)
    rw [card_eq_zero.mp hm]
    simpa [hw' p hp] using he
  | succ m ih =>
    obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card < W.card)
    have hs := h.insert_eq hb hm (hw hp) hp'
    have he : (∑ j ∈ B, w j * u (insert p (B.erase j))) =
        ∑ _ ∈ B, w p * u B := by
      refine sum_congr rfl fun j hj => ?_
      have ht := h.reduce (hw hp) (hb hj)
      have hW : (W.erase p).erase j ⊆ (D.erase p).erase j :=
        erase_subset_erase _ (erase_subset_erase _ hw)
      have hB : B.erase j ⊆ (D.erase p).erase j := by
        exact erase_subset_erase _ (subset_erase.mpr ⟨hb,hp'⟩)
      have hl : 2*m < ((W.erase p).erase j).card := by
        have hlow := pred_card_le_card_erase (s:=W.erase p) (a:=j)
        rw [card_erase_of_mem hp] at hlow
        omega
      have heq := ih ht hW hl (fun i hi => hw' _ (mem_of_mem_erase (mem_of_mem_erase hi)))
        hB (by rw [card_erase_of_mem hj,hm];omega)
      rw [contrast,insert_erase hj] at heq
      exact sub_eq_zero.mp heq
    rw [he,sum_const,nsmul_eq_mul] at hs
    have hh : ((↑B.card:K) + 1) * (w p * u B) = 0 := by
      rw [add_mul,one_mul,hs,neg_add_cancel]
    have hc : (↑B.card:K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero B.card
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)).resolve_left (hw' p hp)
end
end Saxton
