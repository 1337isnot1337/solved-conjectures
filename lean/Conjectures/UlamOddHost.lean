import Conjectures.UlamOddBlock
import Conjectures.UlamOddWitness

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

/-- A union of complete systems on polynomial graphs. A common d-set pins down
a unique block, so all the edges through it live on at most s vertices. -/
theorem host [Fact b.Prime] (hd : 0 < d) (hs : s ≤ b) (room : s*b ≤ n) :
    ∃ A : System (Fin n), Uniform (arity d) A ∧
      A.card = b^d*s.choose (arity d) ∧ Confined A d s := by
  obtain ⟨L,size,sep⟩ := blocks hd hs room
  let H (f) := (L f).powersetCard (arity d)
  have one {P : Finset (Fin n)} {f g} (c : d ≤ P.card) (hf : P ⊆ L f) (hg : P ⊆ L g) :
      f = g := by
    by_contra ne
    exact (sep f g ne).not_ge (c.trans (card_le_card (subset_inter hf hg)))
  refine ⟨univ.biUnion H,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,k⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp k).2
  · have dis : (↑(univ : Finset (Fin d → ZMod b)) : Set _).PairwiseDisjoint H := by
      intro f _ g _ ne
      apply disjoint_left.mpr
      intro e he h'
      obtain ⟨l,c⟩ := mem_powersetCard.mp he
      exact ne (one (by unfold arity at c; omega) l (mem_powersetCard.mp h').1)
    rw [card_biUnion dis]
    simp only [H,card_powersetCard,size,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,smul_eq_mul]
  intro P c
  by_cases a : ∃ f, P ⊆ L f
  · obtain ⟨f,hf⟩ := a
    refine ⟨L f,(size f).le,?_⟩
    intro e he hp
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp he
    have l := (mem_powersetCard.mp hg).1
    rw [one c.ge hf (hp.trans l)]
    exact l
  refine ⟨∅,by simp,?_⟩
  intro e he hp
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp he
  exact (a ⟨g,hp.trans (mem_powersetCard.mp hg).1⟩).elim

end
end Ulam.Odd.Construction
