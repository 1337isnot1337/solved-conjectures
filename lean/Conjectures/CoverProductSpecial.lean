import Conjectures.CoverProductBlockExample
import Conjectures.CoverProductDivisible
import Conjectures.CoverProductCritical
import Conjectures.CoverProductTable7
import Conjectures.CoverProductTable11
import Conjectures.CoverProductTable13
import Conjectures.CoverProductTable15

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem small_design (h : (V.card = 7 ∧ k = 3) ∨ (V.card = 11 ∧ k = 5) ∨
    (V.card = 13 ∧ k = 6) ∨ (V.card = 15 ∧ k = 7)) : ∃ M, Design V M (k-1) := by
  rcases h with ⟨hv,rfl⟩|⟨hv,rfl⟩|⟨hv,rfl⟩|⟨hv,rfl⟩
  · obtain ⟨L,hL⟩ := Bits.design7
    exact hL.transport hv (by decide)
  · obtain ⟨L,hL⟩ := Bits.design11
    exact hL.transport hv (by decide)
  · obtain ⟨L,hL⟩ := Bits.design13
    exact hL.transport hv (by decide)
  obtain ⟨L,hL⟩ := Bits.design15
  exact hL.transport hv (by decide)

theorem attain_special (hr : 3 ≤ r) (hn : V.card = q*r+d+1)
    (hk : k+r = V.card) (hq : 1 ≤ q) (hd : d < r)
    (he : Special V.card k q d r) : ∃ E, Parameters V E r k (q+2) := by
  rcases he with hh|⟨rfl,h⟩
  · rw [show k=q*r by omega]
    exact attain_divisible hr hq (by rw [Nat.succ_mul];omega)
  rw [one_mul] at hn
  obtain ⟨M,hm⟩ := small_design h
  rw [show k-1=d by omega] at hm
  rw [show k=d+1 by omega]
  exact ⟨_,hm.attain hn hr hd⟩

end
end CoverProduct
