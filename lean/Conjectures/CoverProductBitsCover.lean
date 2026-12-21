import Conjectures.CoverProductBitsCore

namespace CoverProduct.Bits
open Finset
noncomputable section

variable {n k d x u v : ℕ} {A B : Finset ℕ}


/-- Every d-set occurs in a member. A d-set avoiding the last point
can use either half of the table. -/
def cover : ℕ → ℕ → ℕ → Bool
  | 0, d, u => d != 0 || u.testBit 0
  | n+1, d, u => if n+1 < d then true else
    cover n d (lo n u ||| hi n u) && (d == 0 || cover n (d-1) (hi n u))

theorem lift_block (hb : B ⊆ range n) (hu : has n (lo n u ||| hi n u) B) :
    ∃ C ⊆ range (n+1), has (n+1) u C ∧ B ⊆ C ∧ C ⊆ insert n B := by
  rcases has_or.mp hu with h|h
  · exact ⟨B,up hb,by rwa [has,ite_eq_right (absent hb)],Subset.rfl,subset_insert _ _⟩
  exact ⟨insert n B,by rw [range_add_one];grind,(has_insert (absent hb)).mpr h,
    subset_insert _ _,Subset.rfl⟩

theorem cover_sound (hc : cover n d u = true) (hs : A ⊆ range n) (ha : A.card = d) :
    ∃ B ⊆ range n, has n u B ∧ A ⊆ B := by
  induction n generalizing u d A with
  | zero =>
    have h : A = ∅ := by simpa using hs
    subst A
    simp only [card_empty] at ha
    subst d
    exact ⟨∅,hs,by simpa [has,cover] using hc,Subset.rfl⟩
  | succ n ih =>
    have ht := card_le_card hs
    rw [card_range] at ht
    rw [cover,ite_eq_right (by omega : ¬ n+1 < d),Bool.and_eq_true] at hc
    by_cases hx : n ∈ A
    · have he := card_erase_add_one hx
      have hd : d ≠ 0 := by omega
      obtain ⟨B,hb,h,h'⟩ := ih
        (show cover n (d-1) (hi n u) = true by simpa [hd] using hc.2)
        (erased hs) (by omega)
      exact ⟨insert n B,by rw [range_add_one];grind,(has_insert (absent hb)).mpr h,by grind⟩
    obtain ⟨B,hb,h,h'⟩ := ih hc.1 (smaller hs hx) ha
    obtain ⟨C,hs,hC,hu,_⟩ := lift_block hb h
    exact ⟨C,hs,hC,h'.trans hu⟩

end
end CoverProduct.Bits
