import Conjectures.PostageCode

namespace Postage.Code
open Finset
noncomputable section

variable {h n m k p q Q H D : ℕ} {T X Y Z I J : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

omit [Fintype T] [DecidableEq T]

def shuffle (I X Y : Type) : (I → X) × (I → Y) ≃ (I → X × Y) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : Code h T X) (B : Code h T Y)

def together := (A.good ×ˢ B.good).map (shuffle _ _ _).toEmbedding

theorem assembled {x : Fin h → X × Y} (hx : x ∈ together A B) :
    (fun i => (x i).1) ∈ A.good ∧ (fun i => (x i).2) ∈ B.good := by
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_map.mp hx
  exact mem_product.mp hu

def tensor : Code h T (X × Y) where
  q := A.q*B.q
  mark v z := A.mark v z.1 + A.q*B.mark v z.2
  good := together A B
  pos := by rw [Fintype.card_prod];exact mul_pos A.pos B.pos
  size := by
    rw [Fintype.card_prod,mul_pow]
    exact Nat.mul_le_mul A.size B.size
  recover := by
    intro a x y hx hy he
    obtain ⟨hx,hu⟩ := assembled A B hx
    obtain ⟨hy,hv⟩ := assembled A B hy
    simp only [sum_add_distrib,← mul_sum,Nat.cast_mul,add_sub_add_comm,← mul_sub] at he
    have h₁ := (dvd_mul_right (A.q:ℤ) (B.q:ℤ)).trans he
    have hl := A.recover a _ _ hx hy (by
      simpa only [add_sub_cancel_right] using dvd_sub h₁ (dvd_mul_right (A.q:ℤ)
        ((∑ i, B.mark (a i) (x i).2) - (∑ i, B.mark (a i) (y i).2))))
    have hz := congrArg (fun z : Fin h → X => ∑ i, A.mark (a i) (z i)) hl
    rw [hz,sub_self,zero_add] at he
    have hm : (A.q:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr A.positive.ne'
    have hr := B.recover a _ _ hu hv ((mul_dvd_mul_iff_left hm).mp he)
    exact funext fun i => Prod.ext (congrFun hl i) (congrFun hr i)

theorem tensor_count :
    (tensor A B).good.card = A.good.card * B.good.card := by
  simp [tensor,together]

theorem cost (Q : ℕ) : Q * ((3*Q+2)+1)^2 ≤ (Q+1)*(3*Q+2)^2 := by
  have h : (Q+1)*(3*Q+2)^2 = Q * ((3*Q+2)+1)^2 + (3*Q^2+7*Q+4) := by ring
  exact (Nat.le_add_right _ _).trans_eq h.symm

theorem dense (ha : A.Dense (3*Q+2)) (hb : B.Dense (3*Q+2)) :
    (tensor A B).Dense Q := by
  let R := 3*Q+2
  have hn : 0 < R^2 := pow_pos (by dsimp [R];omega) _
  unfold Dense
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [tensor_count]
  change R^2*(Q*(A.q*B.q)) ≤ R^2*((Q+1)*(A.good.card*B.good.card))
  calc
    _ = Q * (R*A.q * (R*B.q)) := by ring
    _ ≤ Q * (((R+1)*A.good.card) * ((R+1)*B.good.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = Q*(R+1)^2*(A.good.card*B.good.card) := by ring
    _ ≤ (Q+1)*R^2*(A.good.card*B.good.card) := Nat.mul_le_mul_right _ (cost Q)
    _ = _ := by ring

end
end Postage.Code
