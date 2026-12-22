import Conjectures.ErdosFaudreeOrdmanFourSquareRowsLP

/-! Number the four diagonal entries before the four crosses. Slots
9–12 and 13–16 hold the outside rows. Slot 17 joins the two outsiders. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

open ErdosFaudreeOrdmanRectangle.Star

def inputs (B : Board) (U V : Vec) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => B.a
  | 2 => B.b
  | 3 => B.c
  | 4 => B.d
  | 5 => B.p
  | 6 => B.q
  | 7 => B.r
  | 8 => B.s
  | 9 => U 0
  | 10 => U 1
  | 11 => U 2
  | 12 => U 3
  | 13 => V 0
  | 14 => V 1
  | 15 => V 2
  | 16 => V 3
  | 17 => p
  | _ => 0

def lowerRow (k : ℕ) (f : Form) := mul 1000 (sub (const 0) (add (const k) f))

def baseRows : List Form :=
  [sub (const 0) (const 1000),lowerRow 2 (var 1),lowerRow 2 (var 2),
    lowerRow 2 (var 3),lowerRow 2 (var 4)] ++
  edgeList (var 1) (var 3) (var 5) ++ edgeList (var 1) (var 4) (var 6) ++
  edgeList (var 2) (var 3) (var 7) ++ edgeList (var 2) (var 4) (var 8)

variable {B : Board} {U V : Vec} {p : ℝ} {x : ℕ → ℝ}
    {f : Form} {t : ℝ}

theorem lower_valid (hx : x 0 = 1) (ev : Eval x f t) (k : ℕ) (h : -(k:ℝ) ≤ t) :
    Valid x (lowerRow k f) := by
  apply (((Eval.const hx 0).sub ((Eval.const hx k).add ev)).mul 1000).valid
  push_cast
  linarith

theorem base_ok (h : Good B) : All (inputs B U V p) baseRows := by
  let x := inputs B U V p
  have hx : x 0 = 1 := rfl
  have low : All x [sub (const 0) (const 1000),lowerRow 2 (var 1),lowerRow 2 (var 2),
      lowerRow 2 (var 3),lowerRow 2 (var 4)] :=
    All.cons (((Eval.const hx 0).sub (Eval.const hx 1000)).valid (by norm_num)) <|
    All.cons (lower_valid hx (.var x 1) 2 (by simpa [x,inputs] using h.ca)) <|
    All.cons (lower_valid hx (.var x 2) 2 (by simpa [x,inputs] using h.cb)) <|
    All.cons (lower_valid hx (.var x 3) 2 (by simpa [x,inputs] using h.cc)) <|
    All.cons (lower_valid hx (.var x 4) 2 (by simpa [x,inputs] using h.cd)) (All.nil x)
  exact (((low.join (edgeList_ok hx (.var x 1) (.var x 3) (.var x 5) h.ac)).join
    (edgeList_ok hx (.var x 1) (.var x 4) (.var x 6) h.ad)).join
    (edgeList_ok hx (.var x 2) (.var x 3) (.var x 7) h.bc)).join
    (edgeList_ok hx (.var x 2) (.var x 4) (.var x 8) h.bd)

def boardRows : Fin 4 → Fin 4 → Form :=
  ![![var 1,const 0,var 5,var 6],![const 0,var 2,var 7,var 8],
    ![var 5,var 7,var 3,const 0],![var 6,var 8,const 0,var 4]]

theorem board_eval (i j : Fin 4) :
    Eval (inputs B U V p) (boardRows i j) (B.matrix i j) := by
  fin_cases i <;> fin_cases j <;> simp [boardRows,Board.matrix] <;>
    first | exact Eval.var _ _ | simpa using (Eval.const (x:=inputs B U V p) rfl 0)

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
