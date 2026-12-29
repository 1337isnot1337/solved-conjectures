import GPHamilton

/-! # Score three after deleting a vertex

A spanning path of the remaining graph is oriented geodesically.
The omitted vertex becomes a sink, and it can be selected together
with any two distinct neighbours.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {z a b : V}

/-- The omitted vertex has two neighbours. No assumption about their
locations on the path is needed. -/
theorem apex_three (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U (univ \ {z})) (za : U z a) (zb : U z b) (ab : a ≠ b) :
    ∃ D, Orients U D ∧ score D = 3 := by
  obtain ⟨E, oe⟩ := simple_orientation U sym loopless
  have tr : TransitiveOn E {z} := by
    intro u hu v hv w _ uv
    obtain rfl := mem_singleton.mp hu
    obtain rfl := mem_singleton.mp hv
    exact ((oe _ _).2.1 uv uv).elim
  obtain ⟨D, st, _, _⟩ := Bip.start sym path oe tr
  have dead (x : V) (zx : D z x) : False := by
    obtain rfl := mem_singleton.mp (st.closed (mem_singleton_self z) zx)
    exact loopless _ ((st.o _ _).1 zx)
  have not_z {x y : V} {k : ℕ} (g : Two.Geo D x y k) (ne : x ≠ y) : x ≠ z := by
    intro eq
    subst x
    cases k with
    | zero => exact ne g.1
    | succ k =>
      obtain ⟨v, zv, _⟩ := Two.geo_front g
      exact dead v zv
  refine ⟨D, st.o, le_antisymm (by simpa using st.bound) ?_⟩
  have size : ({z,a,b} : Finset V).card = 3 := by
    have nz : z ≠ a := fun eq => loopless a (eq ▸ za)
    have nb : z ≠ b := fun eq => loopless b (eq ▸ zb)
    rw [card_insert_of_notMem (by simp [nz,nb]), card_pair ab]
  rw [← size]
  apply score_bound
  intro x hx y hy w hw xy yw xw between
  obtain ⟨i,j,left,right,whole⟩ := Two.geo_between between
  have ha := (mem_insert.mp hx).resolve_left (not_z left xy)
  have hb := (mem_insert.mp hy).resolve_left (not_z right yw)
  have wz : w = z := (mem_insert.mp hw).resolve_right fun h =>
    card_le_two.not_gt (two_lt_card_iff.mpr ⟨x,y,w,ha,hb,h,xy,xw,yw⟩)
  subst w
  have edge : U x z := by
    apply (sym _ _).mp
    rcases mem_insert.mp ha with rfl | h
    · exact za
    exact (mem_singleton.mp h).symm ▸ zb
  have := Two.geo_pos left xy
  have := Two.geo_pos right yw
  exact whole.2 1 (by omega) ⟨z, ((st.o x z).2.2 edge).resolve_right (dead x), rfl⟩

end GPInterval.Rank.Pair.Top
