import Conjectures.EightCycleTally
import Conjectures.EightCycleCounting

namespace EightCycle
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

open Shifts

def darts [Fintype X] (H : SimpleGraph X) := event fun p : X × X => H.Adj p.1 p.2

variable [Fintype X] {H : SimpleGraph X}

theorem mem_darts {p : X × X} : p ∈ darts H ↔ H.Adj p.1 p.2 := mem_event

theorem count_darts (H : SimpleGraph X) [DecidableRel H.Adj] :
    (darts H).card = 2*H.edgeFinset.card := by
  unfold darts
  rw [event_prod H.Adj,← H.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  rw [← H.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

theorem orient [DecidableRel H.Adj] (E : Finset (X × X))
    (h : ∀ x y, H.Adj x y → (x,y) ∈ E ∨ (y,x) ∈ E) :
    H.edgeFinset.card ≤ E.card := by
  have hs : darts H ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ he
    rcases h x y (mem_darts.mp he) with hx|hy
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),hy,rfl⟩)
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [count_darts] at ht
  have hu : (E.image Prod.swap).card ≤ E.card := card_image_le
  omega

end
end EightCycle
