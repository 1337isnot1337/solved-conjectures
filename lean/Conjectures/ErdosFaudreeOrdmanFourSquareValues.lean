import Conjectures.ErdosFaudreeOrdmanFourSquareFrame

/-! Lift four weights to all masks. The adjusted matrix is used
only for upper bounds on the resulting row scores. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

def score (Y : Face → Face → ℝ) (i j : Face) :=
  if i = j then diag Y i else clipped Y i j

theorem score_sym (h : Dual (masks 4) Y) (i j : Face) : score Y i j = score Y j i := by
  by_cases e : i = j
  · rw [e]
  simp [score,e,Ne.symm e,h.clipped_sym i j]

theorem score_upper (Y : Face → Face → ℝ) (i j : Face) : Y i j ≤ score Y i j := by
  unfold score
  split
  · subst j; exact le_max_right _ _
  exact le_clipped Y i j

theorem score_high (h : Dual (masks 4) Y) (a : 527/1000 ≤ Y i j) : score Y i j = Y i j := by
  have ne : i ≠ j := by rintro rfl; linarith [h.diagonal i]
  simp [score,ne,clip_edge a]

theorem score_opp (h : Dual (masks 4) Y) (a : Opp i j) : score Y i j = 0 := by
  have ne : i ≠ j := by
    rintro rfl
    apply a.apart
    rw [sees_iff,inter_self,←card_pos,a.size]
    decide
  simp [score,ne,h.clipped_zero a.apart]

namespace Frame
variable (f : Frame Y x)

def row (i : Face) : Vec := ![score Y f.a i,score Y f.b i,score Y f.c i,score Y f.d i]
def A (i : Face) := score Y f.a i + score Y f.b i + score Y f.c i + score Y f.d i
def Q (v : Vec) (i : Face) := weight v (f.row i)

def lift (v : Vec) (i : Face) :=
  (if f.a = i then v 0 else 0) + (if f.b = i then v 1 else 0) +
    (if f.c = i then v 2 else 0) + (if f.d = i then v 3 else 0)

theorem lift_nn (nn : ∀ k, 0 ≤ v k) (i) : 0 ≤ f.lift v i := by
  have ha := nn 0
  have hb := nn 1
  have hc := nn 2
  have hd := nn 3
  unfold lift
  split_ifs <;> positivity

theorem lift_active (i) (hi : 0 < f.lift v i) : 0 < x i := by
  apply f.active
  by_contra no
  unfold inside at no
  push Not at no
  simp [lift,Ne.symm no.1,Ne.symm no.2.1,Ne.symm no.2.2.1,Ne.symm no.2.2.2] at hi

theorem lift_sum (v : Vec) : ∑ i, f.lift v i = ∑ k, v k := by
  simp [lift,sum_add_distrib,Fin.sum_univ_succ,add_assoc]

theorem lift_mass (h : Dual (masks 4) Y) (nn : ∀ k, 0 ≤ v k) (i) :
    mass Y (f.lift v) i ≤ f.Q v i := by
  have hi (k : Fin 4) (j : Face) : Y i j * v k ≤ v k * score Y j i := by
    rw [h.sym i j,mul_comm]
    exact mul_le_mul_of_nonneg_left (score_upper Y j i) (nn k)
  simp [mass,lift,mul_add,mul_ite,sum_add_distrib,Q,weight,row,Fin.sum_univ_succ]
  linarith only [hi 0 f.a,hi 1 f.b,hi 2 f.c,hi 3 f.d]

theorem unit (i) : f.Q 1 i = f.A i := by simp [Q,weight,row,Fin.sum_univ_succ,A,add_assoc]

theorem row_a (h : Dual (masks 4) Y) : f.row f.a = f.board.matrix 0 := by
  have own : score Y f.a f.a = diag Y f.a := ite_eq_left rfl
  have op := score_opp h f.ab.symm
  have u := (score_sym h f.c f.a).trans (score_high h f.ac)
  have w := (score_sym h f.d f.a).trans (score_high h f.ad)
  simp [row,board,Board.matrix,own,op,u,w]

theorem row_b (h : Dual (masks 4) Y) : f.row f.b = f.board.matrix 1 := by
  have own : score Y f.b f.b = diag Y f.b := ite_eq_left rfl
  have op := score_opp h f.ab
  have u := (score_sym h f.c f.b).trans (score_high h f.bc)
  have w := (score_sym h f.d f.b).trans (score_high h f.bd)
  simp [row,board,Board.matrix,own,op,u,w]

theorem row_c (h : Dual (masks 4) Y) : f.row f.c = f.board.matrix 2 := by
  have own : score Y f.c f.c = diag Y f.c := ite_eq_left rfl
  have op := score_opp h f.cd.symm
  have u := score_high h f.ac
  have w := score_high h f.bc
  simp [row,board,Board.matrix,own,op,u,w]

theorem row_d (h : Dual (masks 4) Y) : f.row f.d = f.board.matrix 3 := by
  have own : score Y f.d f.d = diag Y f.d := ite_eq_left rfl
  have op := score_opp h f.cd
  have u := score_high h f.ad
  have w := score_high h f.bd
  simp [row,board,Board.matrix,own,op,u,w]

theorem inside_eq (h : Dual (masks 4) Y) (e : Equilibrium f.board v m)
    (hi : f.inside i) : f.Q v i = m := by
  have hm (r : Fin 4) : weight v (f.board.matrix r) = m := by
    simpa only [weight,mass,mul_comm] using e.row r
  unfold Q
  rcases hi with rfl|rfl|rfl|rfl
  · rw [f.row_a h,hm]
  · rw [f.row_b h,hm]
  · rw [f.row_c h,hm]
  rw [f.row_d h,hm]

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
