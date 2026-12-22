import Conjectures.EightCyclePathDefs
import Conjectures.EightCycleThin

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

open scoped Sym2
variable [Fintype X]

theorem prize_zero (G : SimpleGraph X) : Prize G 0 :=
  ⟨⊥,bot_le,fun _ _ _ _ h => False.elim h,by positivity⟩

theorem prize_one (h : 0 < G.edgeFinset.card) : Prize G 1 := by
  obtain ⟨H,hl,m⟩ := Repeat.thin (show 1 ≤ G.edgeFinset.card from h)
  refine ⟨H,hl,?_,by rw [m,Nat.cast_one]⟩
  intro x u y v hx hy ne
  have g : s(x,u) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hx
  have f : s(y,v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hy
  exact (ne (Sym2.eq_iff.mp (card_le_one_iff.mp m.le g f))).elim

theorem prize_edge (h : G.Adj x y) : Prize G 1 :=
  prize_one (card_pos.mpr ⟨s(x,y),SimpleGraph.mem_edgeFinset.mpr h⟩)

end Path
end
end EightCycle
