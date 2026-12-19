import Conjectures.CoverProductPartition

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
structure Cut (V : Finset α) (E : Finset (Finset α)) (r q d h : ℕ)
    (A : Finset α) (j : ℕ) (R P : Finset α) (M : Finset (Finset α)) (m i : ℕ)
    : Prop extends Partition V E A R P M where
  orig : Bad V E r q d h
  matching : Packed E r j A
  rest : Bad R M r m d i
  quotient : j+m = q
  excess : P.card+i = h

theorem Bad.cut (g : Bad V E r q d h) (hp : Packed E r j A)
    (ha : A ⊆ V) (hq : j+m = q) (hm : 1 ≤ m) :
    ∃ R P M i, Cut V E r q d h A j R P M m i := by
  let M := remove E A
  let R := unionOf M
  let P := (V \ A) \ R
  have t : Partition V E A R P M := ⟨ha,g.sys.residual A,rfl,rfl,rfl⟩
  have hu : r ≤ R.card := g.support_size hp ha (by omega)
  have hr := g.large
  have hs := t.system g.sys
  have hl : P.card ≤ h := by
    by_contra! hn
    obtain ⟨X,hx,hc⟩ := exists_subset_card_eq (show r-1 ≤ R.card by omega)
    obtain ⟨e,he,ht⟩ := t.shrink g.sys g.dense hx (by omega)
    have hh := card_le_card ht
    rw [hs.uniform he] at hh
    omega
  refine ⟨R,P,M,h-P.card,t,g,hp,⟨hs,?_,?_,?_,hr,hm,g.small⟩,hq,by omega⟩
  · have hn := g.order
    have hh := t.card
    have hc := hp.2
    rw [← hq,Nat.add_mul] at hn
    omega
  · intro X hx ht
    exact t.shrink g.sys g.dense hx (by omega)
  intro hc
  exact g.high ((t.lift g.sys hc hp.1).weaken t.all.subset (by omega))

end
end CoverProduct
