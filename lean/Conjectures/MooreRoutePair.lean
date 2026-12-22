import Conjectures.MooreRouteBasic

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem Thin.middle (h : Thin G) (xa : G.Adj x a) (ay : G.Adj a y)
    (xb : G.Adj x b) (by' : G.Adj b y) (ne : y ≠ x) : a = b := by
  have eq : ay.toWalk.cons xa = by'.toWalk.cons xb := by
    apply card_le_one.mp (h x y)
    · exact Walk.mem_ball.mpr ⟨le_refl _,ne,reduced_path ay.isPath_toWalk⟩
    · exact Walk.mem_ball.mpr ⟨le_refl _,ne,reduced_path by'.isPath_toWalk⟩
  exact congrArg SimpleGraph.Walk.snd eq

variable {u v : V}

theorem Thin.distinct (h : Thin G) (p : (a,b) ∈ Trip G x y) (q : (u,v) ∈ Trip G x y)
    (ne : (u,v) ≠ (a,b)) : u ≠ a ∧ v ≠ b := by
  obtain ⟨xa,ab,by',bx,ya⟩ := mem_trip.mp p
  obtain ⟨xu,uv,vy,vx,yu⟩ := mem_trip.mp q
  constructor
  · rintro rfl
    exact ne (Prod.ext rfl (h.middle uv vy ab by' yu))
  · rintro rfl
    exact ne (Prod.ext (h.middle xu uv xa ab vx) rfl)

theorem Thin.rotate (h : Thin G) (p : (a,b) ∈ Trip G x y) (q : (u,v) ∈ Trip G x y)
    (ne : (u,v) ≠ (a,b)) :
    (a,x) ∈ Trip G b u ∧ (y,v) ∈ Trip G b u ∧ (a,x) ≠ (y,v) := by
  obtain ⟨ua,vb⟩ := h.distinct p q ne
  obtain ⟨xa,ab,by',bx,ya⟩ := mem_trip.mp p
  obtain ⟨xu,uv,vy,vx,yu⟩ := mem_trip.mp q
  exact ⟨mem_trip.mpr ⟨ab.symm,xa.symm,xu,bx.symm,ua⟩,
    mem_trip.mpr ⟨by',vy.symm,uv.symm,vb,yu.symm⟩,fun eq => ya (congrArg Prod.fst eq.symm)⟩

theorem Thin.repeated (h : Thin G) (p : (a,b) ∈ Trip G x y) (q : (u,v) ∈ Trip G x y)
    (ne : (u,v) ≠ (a,b)) :
    (x,u) ∈ Trip G a v ∧ (b,y) ∈ Trip G a v ∧ 2 ≤ w G a v := by
  obtain ⟨ua,vb⟩ := h.distinct p q ne
  obtain ⟨xa,ab,by',bx,ya⟩ := mem_trip.mp p
  obtain ⟨xu,uv,vy,vx,yu⟩ := mem_trip.mp q
  have l := mem_trip.mpr ⟨xa.symm,xu,uv,ua,vx⟩
  have r := mem_trip.mpr ⟨ab,by',vy.symm,ya,vb⟩
  exact ⟨l,r,one_lt_card.mpr ⟨(b,y),r,(x,u),l,fun eq => bx (congrArg Prod.fst eq)⟩⟩

end
end MooreGap.Route
