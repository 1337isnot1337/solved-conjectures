import Conjectures.EightCycleLower
import Conjectures.EightCycleLiftRay

namespace EightCycle
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}

variable [Field F] [AddCommGroup M] [Module F M] [Fintype M] [Fintype I]

theorem offsets (S : System C F M D R) (ht : Fintype.card I ≤ D) :
    ∃ d : C → I → M × M, (∀ i, Injective (d i)) ∧ ∀ i u, d i u ∈ S.line i := by
  have hs (i : C) : Fintype.card I ≤ Fintype.card ↥(event fun x => x ∈ S.U i) := by
    rw [Fintype.card_coe,S.size]
    exact ht
  let g := fun i => (Embedding.nonempty_of_card_le (hs i)).some
  refine ⟨fun i u => S.shift i (g i u).val,?_,?_⟩
  · intro i u v he
    apply (g i).injective
    exact Subtype.ext (congrArg Prod.fst he)
  · exact fun i u => System.shift_mem (mem_event.mp (g i u).property)

variable [Fintype C] [Fintype F] [Fintype O]

theorem assemble (G : Frame C Z) (S : System C F M D R)
    {rel : I → O → Prop} (hd : Design I O N A Q b rel)
    (ht : N * Q ≤ D) (hs : (Fintype.card C)^2 ≤ Fintype.card F)
    (hl : 0 < L) (hn : 0 < n)
    (hx : (Fintype.card (M × M) ^ n)^2 * L < L ^ (n*n)) :
    ∃ P : Net C Z F M I O (Fin L) D R, P.Valid N A Q b n := by
  obtain ⟨d,hi,hj⟩ := offsets S (hd.indices.le.trans ht)
  let : NeZero L := ⟨hl.ne'⟩
  rw [← Fintype.card_fin L] at hx
  obtain ⟨g,hg⟩ := colors hx
  exact ⟨⟨G,S,d,hi,hj,rel,g⟩,hd,hg,hn,hs⟩

end
end EightCycle
