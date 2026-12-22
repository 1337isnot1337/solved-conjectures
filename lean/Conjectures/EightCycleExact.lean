import Conjectures.EightCycleModel
import Conjectures.EightCyclePad
import Conjectures.EightCycleThin
import Conjectures.EightCycleDisjoint

/-! Make as many copies as fit, pad by isolated vertices and then
delete excess edges. Since all cycles are internal to the tested
subgraph, deleting host edges preserves the upper bound. -/

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

/-- Tune a finite bipartite example to the exact requested order and edge count. -/
theorem Example.exact {v d t h n m : ℕ} (e : Example v d t h)
    (hv : 2*v ≤ n) (ht : 0 < t) (hm : 2*t*m ≤ n*d) :
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
      Fintype.card X = n ∧ Bipartite G ∧ G.edgeFinset.card = m ∧
      ∀ H ≤ G, Ordinary H → H.edgeFinset.card ≤ h := by
  obtain ⟨X,fi,ne,G,b,size,dense,bound⟩ := e
  obtain ⟨k,l,total,count⟩ := Repeat.padded G n
  have high := Repeat.order Fintype.card_pos (show Fintype.card X ≤ n by omega) ht dense hm
  obtain ⟨J,hj,num⟩ := Repeat.thin (high.trans count)
  refine ⟨Repeat.Site X k l,inferInstance,J,total,Repeat.sub_bipartite (Repeat.color b k l) hj,
    num,?_⟩
  exact fun _ hle => Repeat.disjoint_limit bound (hle.trans hj)

end
end EightCycle
