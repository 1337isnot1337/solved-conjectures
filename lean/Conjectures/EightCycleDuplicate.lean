import Conjectures.EightCycleCopy
import Conjectures.EightCycleDarts

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

theorem copies_count [Fintype X] (G : SimpleGraph X) (k l : ℕ) :
    k * G.edgeFinset.card ≤ (bank G k l).edgeFinset.card := by
  have inj : ((univ : Finset (Fin k)) ×ˢ darts G).card ≤ (darts (bank G k l)).card := by
    refine card_le_card_of_injOn
      (fun p => (entry l p.1 p.2.1,entry l p.1 p.2.2)) ?_ ?_
    · rintro ⟨i,x,y⟩ hp
      exact mem_darts.mpr (at_entry.mpr (mem_darts.mp (mem_product.mp hp).2))
    · rintro ⟨i,x,y⟩ _ ⟨j,z,w⟩ _ eq
      simp only [entry,Prod.mk.injEq,Sum.inl.injEq] at eq ⊢
      exact ⟨eq.1.1,eq.1.2,eq.2.2⟩
  rw [card_product,card_univ,Fintype.card_fin,count_darts,count_darts,
    Nat.mul_left_comm] at inj
  omega

theorem copies_size (X : Type) [Fintype X] (k l : ℕ) :
    Fintype.card (Site X k l) = k * Fintype.card X + l := by
  simp [Site,Fintype.card_sum,Fintype.card_prod]

end Repeat

end
end EightCycle
