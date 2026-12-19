import Conjectures.PostageCore

namespace Postage.Place
open Finset
noncomputable section


variable {h n B U b : ℕ} {D : Finset (Fin U)}

def exceptions (h n B : ℕ) (D : Finset (Fin U)) :=
  (((range (B+1)) ×ˢ (range (2*h))).image fun p => n*p.1+p.2) ∪
  ((D ×ˢ (range (2*h))).image fun p => p.1.val+p.2)

theorem exceptions_count (h n B : ℕ) (D : Finset (Fin U)) :
    (exceptions h n B D).card ≤ (B+1)*(2*h) + D.card*(2*h) := by
  unfold exceptions
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans_eq (by rw [card_product,card_range,card_range])
  exact card_image_le.trans_eq (by rw [card_product,card_range])

theorem remainder_large (hn : 0 < n) (hb : b ≤ n*B) (he : b ∉ exceptions h n B D) :
    2*h ≤ b % n := by
  by_contra! ht
  have hq : b / n ≤ B := by
    have hz := Nat.div_le_div_right (c:=n) hb
    rwa [Nat.mul_div_cancel_left _ hn] at hz
  exact he (mem_union_left _ (mem_image.mpr ⟨(b/n,b%n),
    mem_product.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hq),mem_range.mpr ht⟩,
    Nat.div_add_mod b n⟩))

theorem corridor (hn : 0 < n) (hb : b ≤ n*B) (hu : n*B ≤ U)
    (he : b ∉ exceptions h n B D) (z : ℤ)
    (h₁ : (b:ℤ)-h-h < z) (h₂ : z ≤ (b:ℤ)-h) :
    ∃ i : Fin U, i ∉ D ∧ (i.val:ℤ) = z ∧ i.val/n = b/n := by
  have ht := remainder_large hn hb he
  have hx := Nat.div_add_mod b n
  have hl := Nat.mod_lt b hn
  let i : Fin U := ⟨z.toNat,by omega⟩
  have hi : i.val = z.toNat := rfl
  refine ⟨i,?_,by omega,?_⟩
  · intro h
    exact he (mem_union_right _ (mem_image.mpr ⟨(i,b-i.val),
      mem_product.mpr ⟨h,mem_range.mpr (by dsimp;omega)⟩,by dsimp;omega⟩))
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm];omega
  rw [add_mul,one_mul,mul_comm (b/n)]
  omega

end
end Postage.Place
