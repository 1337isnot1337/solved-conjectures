import Conjectures.CoverProductBitsCover

namespace CoverProduct.Bits
open Finset
noncomputable section

variable {n k d x u v : ℕ} {A B : Finset ℕ}


def free : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, u => cover n 0 (lo n u) && free n (lo n u ||| hi n u)

theorem free_sound (hf : free n u = true) (hx : x ∈ range n) :
    ∃ B ⊆ range n, has n u B ∧ x ∉ B := by
  induction n generalizing u with
  | zero => simp at hx
  | succ n ih =>
    rw [free,Bool.and_eq_true] at hf
    rw [range_add_one] at hx
    rcases mem_insert.mp hx with h|h
    · subst x
      obtain ⟨B,hb,h,_⟩ := cover_sound hf.1 (empty_subset _) (card_empty (α:=ℕ))
      exact ⟨B,up hb,by rwa [has,ite_eq_right (absent hb)],absent hb⟩
    obtain ⟨B,hb,h',ho⟩ := ih hf.2 h
    obtain ⟨C,hs,hC,_,hv⟩ := lift_block hb h'
    have hn := (mem_range.mp h).ne
    exact ⟨C,hs,hC,by grind⟩

end
end CoverProduct.Bits
