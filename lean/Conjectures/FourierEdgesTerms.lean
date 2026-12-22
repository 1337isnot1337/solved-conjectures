import Conjectures.FourierEdgesBasic

/-! Reversing an oriented edge exchanges the two cross directions. -/

namespace FourierDim.Edges
open Finset
noncomputable section

variable {G : Type}

def turn (e : Quad G) : Quad G := (e.2.1,e.1,e.2.2.1,e.2.2.2)

theorem turn_twice : Function.Involutive (turn (G:=G)) := fun _ => rfl

variable [DecidableEq G]

def row (F : Finset (Quad G)) (u : G) := F.filter fun e => e.1 = u

theorem mem_row {F : Finset (Quad G)} {u : G} {e : Quad G} :
    e ∈ row F u ↔ e ∈ F ∧ e.1 = u := mem_filter

variable [AddCommGroup G] [Module (ZMod 2) G]
variable {u v x y : G} {S : Finset G} {s : ℝ}

omit [DecidableEq G] in
theorem cross (h : u + v = x + y) : v + x = u + y := by
  calc
    v+x = u+(u+v)+x := by rw [Pairs.drop_two]
    _ = u+(x+y)+x := by rw [h]
    _ = u+(x+(x+y)) := by ac_rfl
    _ = u+y := by rw [Pairs.drop_two]

theorem reverse {e : Quad G} (h : e ∈ edges S s) : turn e ∈ edges S s := by
  rcases e with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd,sep,eq,l,r,e₁,e₂⟩ := mem_edges.mp h
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := sep
  exact mem_edges.mpr ⟨hb,ha,hc,hd,⟨ab.symm,bc,bd,ac,ad,cd⟩,(add_comm b a).trans eq,
    by rwa [cross eq],by rwa [cross (eq.trans (add_comm c d))],e₂,e₁⟩

end
end FourierDim.Edges
