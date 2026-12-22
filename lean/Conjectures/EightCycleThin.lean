import Conjectures.EightCycleBipartite
import Conjectures.EightCycleCounting

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

theorem sub_bipartite {J : SimpleGraph X} (b : Bipartite G) (h : J ≤ G) : Bipartite J := by
  obtain ⟨A,B,d,c⟩ := b
  exact ⟨A,B,d,fun _ _ e => c (h e)⟩

open SimpleGraph in
private theorem edge_size [Fintype X] {E : Finset (Sym2 X)} {J : SimpleGraph X}
    (eq : J.edgeSet = (E : Set (Sym2 X))) (size : E.card = m) :
    J.edgeFinset.card = m := by
  have fin : J.edgeFinset = E := by
    ext z
    rw [mem_edgeFinset,eq,mem_coe]
  exact (congrArg Finset.card fin).trans size

open SimpleGraph in
theorem thin [Fintype X] (h : m ≤ G.edgeFinset.card) :
    ∃ J ≤ G, J.edgeFinset.card = m := by
  obtain ⟨E,sub,size⟩ := le_card_iff_exists_subset_card.mp h
  let J := fromEdgeSet (E : Set (Sym2 X))
  have eq : J.edgeSet = (E : Set (Sym2 X)) := by
    unfold J
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ he => he.1) (fun _ he =>
      ⟨he,G.edgeSet_subset_compl_diagSet (mem_edgeFinset.mp (sub he))⟩)
  refine ⟨J,edgeSet_subset_edgeSet.mp ?_,edge_size eq size⟩
  rw [eq]
  exact fun _ h => mem_edgeFinset.mp (sub h)

end Repeat

end
end EightCycle
