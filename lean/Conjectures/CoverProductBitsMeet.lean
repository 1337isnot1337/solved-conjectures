import Conjectures.CoverProductBitsCore

namespace CoverProduct.Bits
open Finset
noncomputable section

variable {n k d x u v : ℕ} {A B : Finset ℕ}


/-- Check disjointness by branching only on the first set.
If it omits the last point, either choice for the second set works. -/
def cross : ℕ → ℕ → ℕ → Bool
  | 0, u, v => !(u.testBit 0 && v.testBit 0)
  | n+1, u, v => if u = 0 ∨ v = 0 then true else
    cross n (lo n u) (lo n v ||| hi n v) && cross n (hi n u) (lo n v)

theorem project (h : has (n+1) u A) :
    ∃ B ⊆ A, has n (lo n u ||| hi n u) B := by
  rw [has] at h
  split at h
  · exact ⟨_,erase_subset _ _,has_or.mpr (.inr h)⟩
  exact ⟨A,Subset.rfl,has_or.mpr (.inl h)⟩

theorem cross_sound (hc : cross n u v = true) (ha : has n u A) (hb : has n v B) :
    (A ∩ B).Nonempty := by
  induction n generalizing u v A B with
  | zero =>
    rw [has] at ha hb
    simp [cross,ha.2,hb.2] at hc
  | succ n ih =>
    have hz : ¬(u = 0 ∨ v = 0) := not_or.mpr ⟨has_ne ha,has_ne hb⟩
    rw [cross,ite_eq_right hz,Bool.and_eq_true] at hc
    rw [has] at ha
    split at ha
    · rename_i hx
      by_cases hy : n ∈ B
      · exact ⟨n,mem_inter.mpr ⟨hx,hy⟩⟩
      rw [has,ite_eq_right hy] at hb
      exact (ih hc.2 ha hb).mono (by grind)
    obtain ⟨T,ht,h⟩ := project hb
    exact (ih hc.1 ha h).mono (by grind)

end
end CoverProduct.Bits
