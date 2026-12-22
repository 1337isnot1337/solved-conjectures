import Conjectures.EightCyclePartition
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

variable {s : X → Y} {f : Y → X}

theorem circuit_comap (cover : ∀ y, live H y → s (f y) = y)
    {a : Y} {l : List Y} (c : Circuit H a l) :
    Circuit (H.comap s) (f a) (l.map f) := by
  refine ⟨?_,by simpa using c.long,?_⟩
  · change ((a::l).map f).Nodup
    apply c.simple.map_on
    intro u hu v hv eq
    exact (cover _ (on_circuit c hu)).symm.trans
      ((congrArg s eq).trans (cover _ (on_circuit c hv)))
  · intro p hp
    rw [steps_map] at hp
    obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp hp
    have edge : H.Adj u v := c.edges _ h
    change H.Adj (s (f u)) (s (f v))
    rw [cover u ⟨v,edge⟩,cover v ⟨u,edge.symm⟩]
    exact edge

theorem ordinary_comap (left : Function.LeftInverse f s) (cover : ∀ y, live H y → s (f y) = y)
    (o : Ordinary H) : Ordinary (H.comap s) := by
  intro x u y v hx hy ne
  have d : ¬ ((s x = s y ∧ s u = s v) ∨ (s x = s v ∧ s u = s y)) := by
    simpa only [left.injective.eq_iff] using ne
  obtain ⟨a,l,c,h,h₁,h₂⟩ := o (SimpleGraph.comap_adj.mp hx) (SimpleGraph.comap_adj.mp hy) d
  refine ⟨_,_,circuit_comap cover c,by simpa using h,?_,?_⟩
  · simpa only [left x,left u] using uses_map f h₁
  · simpa only [left y,left v] using uses_map f h₂

end Repeat

end
end EightCycle
