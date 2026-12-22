import Conjectures.PCFBlockCover
import Conjectures.PCFRoundPick

/-! A reference palette gets just enough formal colors to inject
all vertices of its block. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q : ℕ} {a : ℝ} {x y z : V}

def extras (S : Finset V) (n : ℕ) : Finset V :=
  (exists_subset_card_eq (s:=S) (Nat.sub_le S.card n)).choose

def padded (S : Finset V) (L : Finset C) : Finset (C ⊕ V) :=
  liftSet V L ∪ (extras S L.card).map ⟨Sum.inr,Sum.inr_injective⟩

theorem padded_size (S : Finset V) (L : Finset C) :
    (padded S L).card = max L.card S.card := by
  have h : (extras S L.card).card = S.card - L.card :=
    (exists_subset_card_eq (s:=S) (Nat.sub_le S.card L.card)).choose_spec.2
  rw [padded,card_union_of_disjoint,liftSet_card,card_map,h]
  · omega
  refine disjoint_left.mpr fun d hd he => ?_
  obtain ⟨v,_,rfl⟩ := mem_map.mp he
  exact out_liftSet v hd

theorem BlockAt.delta {S : Finset V} (h : BlockAt N A Q a x S) (ha : 0 ≤ a)
    (lists : ∀ v, (A v).card = Q) (hz : z ∈ S) :
    ((liftSet V (A z) \ padded S (A x)).card:ℝ) +
    (padded S (A x) \ liftSet V (A z)).card ≤ 11*a*Q := by
  have sub : liftSet V (A z \ A x) ⊇ liftSet V (A z) \ padded S (A x) := by
    intro d hd
    rcases d with c|v
    · obtain ⟨m,n⟩ := mem_sdiff.mp hd
      exact mem_liftSet.mpr (mem_sdiff.mpr ⟨mem_liftSet.mp m,
        fun e => n (mem_union_left _ (mem_liftSet.mpr e))⟩)
    exact False.elim (out_liftSet v (mem_sdiff.mp hd).1)
  have b := card_le_card sub
  rw [liftSet_card] at b
  have low : ((liftSet V (A z) \ padded S (A x)).card:ℝ) ≤ 2*a*Q :=
    (Nat.cast_le.mpr b).trans (h.lists z hz)
  have big : ((padded S (A x)).card:ℝ) ≤ (1+7*a)*Q := by
    rw [padded_size,lists,Nat.cast_max]
    exact max_le (by linarith only [mul_nonneg ha (Nat.cast_nonneg Q)]) h.size
  have e := sdiff_size (liftSet V (A z)) (padded S (A x))
  have e' := sdiff_size (padded S (A x)) (liftSet V (A z))
  rw [liftSet_card,lists,inter_comm] at e
  linarith only [low,e,e',big]

end
end PCF
