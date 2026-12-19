import Conjectures.PostageGuard
import Conjectures.PostageRepeated

namespace Postage
open Finset
noncomputable section

variable {h n m k p q Q H D : ℕ} {T X Y Z I J : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

/-- A digit code with simultaneous uniqueness on a large set of words.
The integer marks need not be reduced. -/
structure Code (h : ℕ) (T X : Type) [Fintype X] where
  q : ℕ
  mark : T → X → ℤ
  good : Finset (Fin h → X)
  pos : 0 < Fintype.card X
  size : Fintype.card X ^ h ≤ q
  recover : ∀ (a : Fin h ↪ T) (x y : Fin h → X), x ∈ good → y ∈ good →
    (q:ℤ) ∣ (∑ i, mark (a i) (x i)) - (∑ i, mark (a i) (y i)) → x = y

namespace Code

omit [Fintype T] [DecidableEq T]

def Dense (A : Code h T X) (Q : ℕ) := Q*A.q ≤ (Q+1)*A.good.card

theorem positive (A : Code h T X) : 0 < A.q := (pow_pos A.pos _).trans_le A.size

theorem count (A : Code h T X) : A.good.card ≤ Fintype.card X ^ h := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ A.good

theorem Dense.size {A : Code h T X} (ha : A.Dense Q) :
    Q*A.q ≤ (Q+1)*Fintype.card X^h :=
  ha.trans (Nat.mul_le_mul_left _ A.count)

theorem Dense.weaken {A : Code h T X} (ha : A.Dense Q) (hk : k ≤ Q) :
    A.Dense k := by
  have ht := Nat.mul_le_mul_left (Q-k) (A.count.trans A.size)
  unfold Dense at *
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at ht
  have hs := Nat.mul_le_mul_right A.good.card hk
  have hq := Nat.mul_le_mul_right A.q hk
  rw [Nat.succ_mul] at ha ⊢
  omega

end Code

end
end Postage
