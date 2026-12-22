import Conjectures.ErdosFaudreeOrdmanFourSquareApply

/-! Bounds for the uniform test on one row and on two outside rows. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

namespace Frame
variable (f : Frame Y x)

theorem sum_row (i) : f.A i = f.row i 0 + f.row i 1 + f.row i 2 + f.row i 3 := rfl

theorem inside_cap (h : Dual (masks 4) Y) (hi : f.inside i) : f.A i ≤ 1 := by
  obtain ⟨a,b,c,d⟩ := f.amounts h
  have g := f.good h
  rcases hi with rfl|rfl|rfl|rfl
  · rw [← a]
    simp [mass,Board.matrix,Fin.sum_univ_succ]
    linarith only [g.ac.left,g.ad.left]
  · rw [← b]
    simp [mass,Board.matrix,Fin.sum_univ_succ]
    linarith only [g.bc.left,g.bd.left]
  · rw [← c]
    simp [mass,Board.matrix,Fin.sum_univ_succ]
    linarith only [g.ac.right,g.bc.right]
  rw [← d]
  simp [mass,Board.matrix,Fin.sum_univ_succ]
  linarith only [g.ad.right,g.bd.right]

theorem outside_cap {leaf : Bool} (h : Dual (masks 4) Y) (fit : f.Fits i leaf) :
    f.A i ≤ 1 := by
  have o := f.outside h fit
  have g := f.good h
  rw [f.sum_row]
  cases leaf
  · linarith only [g.ac.high,g.bd.high,o.ac.tri,(o.bd rfl).tri]
  linarith only [g.ac.high,o.ac.tri,(o.absent rfl).1,(o.absent rfl).2]

theorem row_cap (h : Dual (masks 4) Y) (i : Face) : f.A i ≤ 1 := by
  by_cases hi : f.inside i
  · exact f.inside_cap h hi
  by_cases nz : i = ∅
  · subst i
    rw [f.sum_row,f.external hi]
    have z (j : Face) : clipped Y j ∅ = 0 := h.clipped_zero (by simp [meet,masks])
    simp [z]
  by_cases one : i.card = 1
  · obtain ⟨g,_,r,a,c⟩ := f.orient 0 nz
    rw [r.total]
    exact g.outside_cap h (g.single one a c)
  exact f.outside_cap h (f.full hi nz one)

theorem both_out {leaf : Bool} (h : Dual (masks 4) Y) (hp : 0 < Y i j)
    (u : f.Fits i leaf) (w : f.Fits j false) : f.A i + f.A j ≤ 1473/1000 - Y i j := by
  have g := f.good h
  have t := f.together (floor:=0) h u w (by push_cast; linarith) hp
  rw [f.sum_row i,f.sum_row j]
  cases leaf
  · linarith only [t.ac,t.bd rfl,g.ac.high,g.bd.high,le_clipped Y i j,hp]
  obtain ⟨l,r⟩ := t.first.absent rfl
  linarith only [t.ac,(t.second.bd rfl).tri,g.ac.high,g.bd.high,le_clipped Y i j,l,r]

theorem second_full (h : Dual (masks 4) Y) (hp : 0 < Y i j)
    (a : ¬ f.inside i) (b : ¬ f.inside j) (big : j.card ≠ 1) :
    f.A i + f.A j ≤ 1473/1000 - Y i j := by
  obtain ⟨u,w⟩ := nonempty h hp
  by_cases one : i.card = 1
  · obtain ⟨g,_,r,l,t⟩ := f.orient 0 u
    rw [r.total,r.total]
    exact g.both_out h hp (g.single one l t) (g.full (mt (r.same j).mpr b) w big)
  exact f.both_out h hp (f.full a u one) (f.full b w big)

theorem outside_pair (h : Dual (masks 4) Y) (hp : 0 < Y i j)
    (a : ¬ f.inside i) (b : ¬ f.inside j) : f.A i + f.A j ≤ 1473/1000 - Y i j := by
  by_cases bj : j.card = 1
  · by_cases bi : i.card = 1
    · obtain ⟨c,rfl⟩ := card_eq_one.mp bi
      obtain ⟨d,rfl⟩ := card_eq_one.mp bj
      have e := h.present _ _ hp.ne'
      simp [meet,masks] at e
      subst d
      linarith only [hp,h.diagonal {c}]
    rw [add_comm,h.sym i j]
    exact f.second_full h ((h.sym i j) ▸ hp) b a bi
  exact f.second_full h hp a b bj

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
