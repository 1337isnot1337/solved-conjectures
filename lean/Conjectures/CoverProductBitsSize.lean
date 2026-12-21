import Conjectures.CoverProductBitsCore

namespace CoverProduct.Bits
open Finset
noncomputable section

variable {n k d x u v : ℕ} {A B : Finset ℕ}


def sized : ℕ → ℕ → ℕ → Bool
  | 0, k, u => !(u.testBit 0) || k == 0
  | n+1, k, u => if u = 0 then true else
    sized n k (lo n u) && (if k = 0 then hi n u == 0 else sized n (k-1) (hi n u))

theorem sized_sound (hc : sized n k u = true) (ha : has n u A) : A.card = k := by
  induction n generalizing k u A with
  | zero =>
    obtain ⟨h,h'⟩ := (show A = ∅ ∧ u.testBit 0 = true by simpa [has] using ha)
    simp [sized,h'] at hc
    simp [h,hc]
  | succ n ih =>
    rw [sized,ite_eq_right (has_ne ha),Bool.and_eq_true] at hc
    rw [has] at ha
    split at ha
    · rename_i hn
      have he : k ≠ 0 := by
        intro he
        exact has_ne ha (by simpa [he] using hc.2)
      have ht := ih (by simpa [he] using hc.2 : sized n (k-1) (hi n u) = true) ha
      have := card_erase_add_one hn
      omega
    exact ih hc.1 ha

end
end CoverProduct.Bits
