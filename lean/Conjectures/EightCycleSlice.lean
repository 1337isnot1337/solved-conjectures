import Conjectures.EightCycleTransfer
import Conjectures.EightCycleDarts

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

variable [Fintype X] [Fintype Y]

theorem edges_comap {s : X → Y} {f : Y → X} (cover : ∀ y, live H y → s (f y) = y) :
    H.edgeFinset.card ≤ (H.comap s).edgeFinset.card := by
  have le : (darts H).card ≤ (darts (H.comap s)).card := by
    refine card_le_card_of_injOn (Prod.map f f) ?_ ?_
    · rintro ⟨x,y⟩ hp
      have h : H.Adj x y := mem_darts.mp hp
      apply mem_darts.mpr
      change H.Adj (s (f x)) (s (f y))
      rw [cover x ⟨_,h⟩,cover y ⟨_,h.symm⟩]
      exact h
    · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq e
      have h : H.Adj x y := mem_darts.mp hp
      have j : H.Adj z w := mem_darts.mp hq
      have eq : (s (f x),s (f y)) = (s (f z),s (f w)) := congrArg (Prod.map s s) e
      rwa [cover x ⟨_,h⟩,cover y ⟨_,h.symm⟩,cover z ⟨_,j⟩,cover w ⟨_,j.symm⟩] at eq
  rw [count_darts,count_darts] at le
  omega

theorem edges_zero (empty : ¬ ∃ y, live H y) : H.edgeFinset.card = 0 := by
  have he : darts H = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    exact empty ⟨p.1,p.2,mem_darts.mp hp⟩
  have h := count_darts H
  rw [he,card_empty] at h
  omega

end Repeat

end
end EightCycle
