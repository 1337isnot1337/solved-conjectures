import Conjectures.ErdosFaudreeOrdmanFourSquareInput

/-! At a maximizing distribution no vertex is missing. A missing
vertex forces the other side to have mass less than 2/3, but then
its opposite vertex has a strictly smaller row. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

abbrev Vec := Fin 4 → ℝ

structure Board where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ

structure Good (B : Board) : Prop where
  ac : Edge B.a B.c B.p
  ad : Edge B.a B.d B.q
  bc : Edge B.b B.c B.r
  bd : Edge B.b B.d B.s
  ca : -2 ≤ B.a
  cb : -2 ≤ B.b
  cc : -2 ≤ B.c
  cd : -2 ≤ B.d

def Board.matrix (B : Board) : Fin 4 → Vec :=
  ![![B.a,0,B.p,B.q], ![0,B.b,B.r,B.s], ![B.p,B.r,B.c,0], ![B.q,B.s,0,B.d]]

structure Equilibrium (B : Board) (v : Vec) (m : ℝ) : Prop where
  nn : ∀ i, 0 ≤ v i
  one : ∑ i, v i = 1
  row : ∀ i, mass B.matrix v i = m

private theorem present {u v w z p q r s m a b c d : ℝ}
    (e : Edge a c p) (f : Edge a d q) (g : Edge b c r) (h : Edge b d s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (one : u+v+w+z = 1) (row : a*u+p*w+q*z ≤ m)
    (opp : 0 < v → b*v+r*w+s*z = m)
    (left : 0 < w → p*u+r*v+c*w = m)
    (right : 0 < z → q*u+s*v+d*z = m) : 0 < u := by
  by_contra! no
  have eq := le_antisymm no hu
  subst u
  have low : 527/1000*(w+z) ≤ m := by
    linarith only [row,mul_le_mul_of_nonneg_right e.high hw,mul_le_mul_of_nonneg_right f.high hz]
  have high : w+z < 2/3 := by
    by_contra! large
    rcases lt_or_eq_of_le hw with hw'|hw'
    · have neg : c ≤ 0 := by linarith only [e.right,e.high]
      linarith only [low,one,large,left hw',mul_nonpos_of_nonpos_of_nonneg neg hw,
        mul_le_of_le_one_left hv g.one,mul_zero p]
    have neg : d ≤ 0 := by linarith only [f.right,f.high]
    have hz' : 0 < z := by linarith
    linarith only [low,one,large,right hz',mul_nonpos_of_nonpos_of_nonneg neg hz,
      mul_le_of_le_one_left hv h.one,mul_zero q]
  have hb : b < 0 := by linarith only [g.high,g.left]
  have hm := opp (by linarith)
  linarith only [low,hm,mul_le_mul_of_nonneg_right g.left hw,
    mul_le_mul_of_nonneg_right h.left hz,mul_neg_of_neg_of_pos hb
      (show 0 < 2*v-(w+z) by linarith),hw,hz,one]

theorem equilibrium {B : Board} (G : Good B) : ∃ v m, Equilibrium B v m := by
  have symm (i j) : B.matrix i j = B.matrix j i := by fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨v,hv,_⟩ := Stationary.of_symm symm (x:=fun _ => 1/4) (fun _ => by norm_num)
    (by norm_num)
  let m := bilinear v B.matrix v
  refine ⟨v,m,hv.nn,hv.one,fun i => hv.active i ?_⟩
  have one := hv.one
  simp [Fin.sum_univ_succ] at one
  have h0 : mass B.matrix v 0 ≤ m := hv.row 0
  have e0 : 0 < v 0 → mass B.matrix v 0 = m := hv.active 0
  have h1 : mass B.matrix v 1 ≤ m := hv.row 1
  have e1 : 0 < v 1 → mass B.matrix v 1 = m := hv.active 1
  have h2 : mass B.matrix v 2 ≤ m := hv.row 2
  have e2 : 0 < v 2 → mass B.matrix v 2 = m := hv.active 2
  have h3 : mass B.matrix v 3 ≤ m := hv.row 3
  have e3 : 0 < v 3 → mass B.matrix v 3 = m := hv.active 3
  simp [mass,Board.matrix,Fin.sum_univ_succ] at h0 h1 h2 h3 e0 e1 e2 e3
  fin_cases i
  · change 0 < v 0
    refine present (m:=m) G.ac G.ad G.bc G.bd (hv.nn 0) (hv.nn 1) (hv.nn 2) (hv.nn 3)
      (by linarith only [one]) (by linarith only [h0]) ?_ ?_ ?_
    · intro pos; linarith only [e1 pos]
    · intro pos; linarith only [e2 pos]
    · intro pos; linarith only [e3 pos]
  · change 0 < v 1
    refine present (m:=m) G.bc G.bd G.ac G.ad (hv.nn 1) (hv.nn 0) (hv.nn 2) (hv.nn 3)
      (by linarith only [one]) (by linarith only [h1]) ?_ ?_ ?_
    · intro pos; linarith only [e0 pos]
    · intro pos; linarith only [e2 pos]
    · intro pos; linarith only [e3 pos]
  · change 0 < v 2
    refine present (m:=m) G.ac.symm G.bc.symm G.ad.symm G.bd.symm (hv.nn 2) (hv.nn 3) (hv.nn 0) (hv.nn 1)
      (by linarith only [one]) (by linarith only [h2]) ?_ ?_ ?_
    · intro pos; linarith only [e3 pos]
    · intro pos; linarith only [e0 pos]
    · intro pos; linarith only [e1 pos]
  · change 0 < v 3
    refine present (m:=m) G.ad.symm G.bd.symm G.ac.symm G.bc.symm (hv.nn 3) (hv.nn 2) (hv.nn 0) (hv.nn 1)
      (by linarith only [one]) (by linarith only [h3]) ?_ ?_ ?_
    · intro pos; linarith only [e2 pos]
    · intro pos; linarith only [e0 pos]
    · intro pos; linarith only [e1 pos]

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
