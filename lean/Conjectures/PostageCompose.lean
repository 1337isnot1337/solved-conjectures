import Conjectures.PostagePattern

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

variable {L : Finset (Words s X)} {K : Finset (Words s Y)}

theorem score_pair (A : Code h T X) (B : Code h T Y)
    (x : Words s (X × Y)) (a : Finset T) :
    score (A.tensor B) x a = score A (fun i => (x i).1) a + (A.q:ℤ)*score B (fun i => (x i).2) a := by
  unfold score
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold term
  split <;> simp [Code.tensor]

def pairs (L : Finset (Words s X)) (K : Finset (Words s Y)) :=
  (L ×ˢ K).map (Code.shuffle _ _ _).toEmbedding

theorem Represents.pair (ha : Represents s A L) (hb : Represents s B K) :
    Represents s (A.tensor B) (pairs L K) := by
  intro x
  obtain ⟨u,hu,z,hz⟩ := ha (fun i => (x i).1)
  obtain ⟨v,hv,w,hw⟩ := hb (fun i => (x i).2)
  refine ⟨fun i => (u i,v i),mem_map.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,z+A.q*w,?_⟩
  intro a ha
  rw [score_pair,score_pair,add_sub_add_comm,← mul_sub,hz a ha,hw a ha]

theorem tensor_size :
    Fintype.card (Words s (X × Y)) = Fintype.card (Words s X) * Fintype.card (Words s Y) := by
  rw [← Fintype.card_congr (Code.shuffle (Place s) X Y),Fintype.card_prod]

omit [Fintype X] [Fintype Y] in
theorem pairs_size : (pairs L K).card = L.card * K.card := by simp [pairs]

theorem Shrink.left (ha : Shrink s A Q) (B : Code h T Y) : Shrink s (A.tensor B) Q := by
  obtain ⟨L,hl,hu⟩ := ha
  refine ⟨_,hl.pair (trivial s B),?_⟩
  rw [pairs_size,tensor_size,card_univ,← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

theorem Shrink.right (hb : Shrink s B Q) (A : Code h T X) : Shrink s (A.tensor B) Q := by
  obtain ⟨K,hk,hu⟩ := hb
  refine ⟨_,(trivial s A).pair hk,?_⟩
  rw [pairs_size,tensor_size,card_univ,mul_left_comm]
  exact Nat.mul_le_mul_left _ hu

theorem power_cost (n : ℕ) : (n+3)*3^n ≤ 3*4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (n*3^n)]

end
end Postage.Joint
