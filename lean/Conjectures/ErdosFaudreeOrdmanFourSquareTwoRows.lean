import Conjectures.ErdosFaudreeOrdmanFourSquareOneRow

/-! The two matching estimates at a square vertex can be averaged
when the outside mask sees all four vertices. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

namespace Frame
variable (f : Frame Y x)

theorem across {leaf : Bool} (h : Dual (masks 4) Y) (fit : f.Fits i leaf) :
    f.A f.a + f.A i ≤ 1473/1000 - Y f.a i := by
  have g := f.good h
  have y := f.outside h fit
  have m : Y f.a i ≤ f.row i 0 := score_upper Y f.a i
  rw [← (f.amounts h).1,f.sum_row i]
  simp [mass,Board.matrix,Fin.sum_univ_succ]
  cases leaf
  · linarith only [m,y.ac.left,(y.ad rfl).left,(y.bd rfl).tri,(y.bc rfl).tri,
      g.bc.high,g.bd.high]
  obtain ⟨a,b⟩ := y.absent rfl
  linarith only [m,a,b,y.ac.left,g.ac.high,g.ad.one]

theorem from_a (h : Dual (masks 4) Y) (hp : 0 < Y f.a i) (out : ¬ f.inside i) :
    f.A f.a + f.A i ≤ 1473/1000 - Y f.a i := by
  have nz := (nonempty h hp).2
  by_cases one : i.card = 1
  · have a := h.present f.a i hp.ne'
    rcases f.cd.hit nz with c|d
    · exact f.across h (f.single one a (meet_symm c))
    have r := f.relatedB 0
    rw [r.total,r.total]
    exact f.swapB.across h (f.swapB.single one a (meet_symm d))
  exact f.across h (f.full out nz one)

theorem first_in (h : Dual (masks 4) Y) (hp : 0 < Y i j) (ins : f.inside i)
    (out : ¬ f.inside j) : f.A i + f.A j ≤ 1473/1000 - Y i j := by
  have a : ¬ (f.flip h).inside j := by
    simp only [inside,flip] at out ⊢
    tauto
  have b (i) : f.A i = (f.flip h).A i := by simp only [A,flip]; ring
  rcases ins with rfl|rfl|rfl|rfl
  · exact f.from_a h hp out
  · have r := f.relatedA 0
    rw [r.total,r.total]
    exact f.swapA.from_a h hp (mt (r.same j).mpr out)
  · rw [b,b]
    exact (f.flip h).from_a h hp a
  have r := (f.flip h).relatedA 0
  rw [b,b,r.total,r.total]
  exact (f.flip h).swapA.from_a h hp (mt (r.same j).mpr a)

theorem apart_bound (h : Dual (masks 4) Y) (hp : 0 < Y i j)
    (out : ¬ (f.inside i ∧ f.inside j)) : f.A i + f.A j ≤ 1473/1000 - Y i j := by
  by_cases a : f.inside i
  · exact f.first_in h hp a fun b => out ⟨a,b⟩
  by_cases b : f.inside j
  · rw [add_comm,h.sym i j]
    exact f.first_in h ((h.sym i j) ▸ hp) b a
  exact f.outside_pair h hp a b

theorem cold (h : Dual (masks 4) Y) (no : ¬ f.Hot) (hp : 0 < Y i j)
    (hi : f.inside i) (hj : f.inside j) : f.A i + f.A j ≤ 93/100 := by
  unfold Hot at no
  push Not at no
  have ab (u v : Face) (a : Opp u v) : Y u v ≤ 0 :=
    le_of_not_gt fun t => a.apart (h.present _ _ t.ne')
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    linarith only [no.1,no.2.1,no.2.2.1,no.2.2.2,hp,ab _ _ f.ab,ab _ _ f.ab.symm,
      ab _ _ f.cd,ab _ _ f.cd.symm,h.diagonal f.a,h.diagonal f.b,h.diagonal f.c,h.diagonal f.d]

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
