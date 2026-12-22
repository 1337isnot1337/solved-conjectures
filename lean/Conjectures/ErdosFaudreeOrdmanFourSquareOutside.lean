import Conjectures.ErdosFaudreeOrdmanFourSquareCheck

/-! The first outside row may meet only the first cross. The second
row, when used, always meets all four vertices. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

open ErdosFaudreeOrdmanRectangle.Star

structure Outside (B : Board) (U : Vec) (leaf : Bool) : Prop where
  limits : ∀ i, -10 ≤ U i ∧ U i ≤ 1
  ac : Extra B.a B.c B.p (U 0) (U 2)
  ad : leaf = false → Extra B.a B.d B.q (U 0) (U 3)
  bc : leaf = false → Extra B.b B.c B.r (U 1) (U 2)
  bd : leaf = false → Extra B.b B.d B.s (U 1) (U 3)
  absent : leaf = true → U 1 = 0 ∧ U 3 = 0

def limits (f : Form) : List Form := [line f,lowerRow 10 f]

def bounds (leaf : Bool) (U : Forms) : List Form :=
  if leaf then limits (U 0) ++ limits (U 2) else
    limits (U 0) ++ limits (U 1) ++ limits (U 2) ++ limits (U 3)

def extras (leaf : Bool) (U : Forms) : List Form :=
  extraList (var 1) (var 3) (var 5) (U 0) (U 2) ++
  if leaf then [] else
    extraList (var 1) (var 4) (var 6) (U 0) (U 3) ++
    extraList (var 2) (var 3) (var 7) (U 1) (U 2) ++
    extraList (var 2) (var 4) (var 8) (U 1) (U 3)

def firstRow (leaf : Bool) : Forms :=
  ![var 9,if leaf then const 0 else var 10,var 11,if leaf then const 0 else var 12]

def secondRow : Forms := ![var 13,var 14,var 15,var 16]

variable {B : Board} {U V W : Vec} {leaf : Bool} {p : ℝ}
    {x : ℕ → ℝ} {F : Forms} {f : Form} {s : ℝ}

theorem limits_ok (hx : x 0 = 1) (ev : Eval x f s) (h : -10 ≤ s ∧ s ≤ 1) :
    All x (limits f) :=
  All.cons (line_valid hx ev h.2) (All.cons (lower_valid hx ev 10 (by simpa using h.1)) (All.nil x))

theorem Outside.bounds_ok (h : Outside B W leaf) (hx : x 0 = 1)
    (ev : ∀ i, Eval x (F i) (W i)) : All x (bounds leaf F) := by
  have l (i) := limits_ok hx (ev i) (h.limits i)
  cases leaf
  · exact (((l 0).join (l 1)).join (l 2)).join (l 3)
  exact (l 0).join (l 2)

theorem Outside.extras_ok (h : Outside B W leaf)
    (ev : ∀ i, Eval (inputs B U V p) (F i) (W i)) : All (inputs B U V p) (extras leaf F) := by
  let X := inputs B U V p
  have hx : X 0 = 1 := rfl
  apply All.join (extraList_ok hx (.var X 1) (.var X 3) (.var X 5) (ev 0) (ev 2) h.ac)
  cases leaf
  · exact ((extraList_ok hx (.var X 1) (.var X 4) (.var X 6) (ev 0) (ev 3) (h.ad rfl)).join
      (extraList_ok hx (.var X 2) (.var X 3) (.var X 7) (ev 1) (ev 2) (h.bc rfl))).join
      (extraList_ok hx (.var X 2) (.var X 4) (.var X 8) (ev 1) (ev 3) (h.bd rfl))
  exact All.nil X

theorem Outside.first_eval (h : Outside B U leaf) (i : Fin 4) :
    Eval (inputs B U V p) (firstRow leaf i) (U i) := by
  cases leaf
  · fin_cases i <;> simp [firstRow] <;> exact Eval.var _ _
  obtain ⟨a,b⟩ := h.absent rfl
  have z : Eval (inputs B U V p) (const 0) (0:ℝ) := by
    simpa using Eval.const (x:=inputs B U V p) rfl 0
  fin_cases i <;> simp [firstRow,a,b] <;> first | exact z | exact Eval.var _ _

theorem second_eval (i : Fin 4) : Eval (inputs B U V p) (secondRow i) (V i) := by
  fin_cases i <;> simp [secondRow] <;> exact Eval.var _ _

structure Together (B : Board) (U V : Vec) (p : ℝ) (leaf : Bool) (floor : ℕ) : Prop where
  first : Outside B U leaf
  second : Outside B V false
  high : (floor:ℝ) ≤ 1000*p
  limits : -10 ≤ p ∧ p ≤ 1
  tri : ∀ i : Fin 4, (leaf = false ∨ i = 0 ∨ i = 2) → U i + V i + p ≤ 1
  ac : B.p+p+U 0+U 2+V 0+V 2 ≤ 1
  ad : leaf = false → B.q+p+U 0+U 3+V 0+V 3 ≤ 1
  bc : leaf = false → B.r+p+U 1+U 2+V 1+V 2 ≤ 1
  bd : leaf = false → B.s+p+U 1+U 3+V 1+V 3 ≤ 1

def triRow (leaf : Bool) (i : Fin 4) :=
  line (add (add (firstRow leaf i) (secondRow i)) (var 17))

def commonRow (leaf : Bool) (i j : Fin 4) :=
  line (add (add (add (add (add (boardRows i j) (var 17))
    (firstRow leaf i)) (firstRow leaf j)) (secondRow i)) (secondRow j))

def joint (leaf : Bool) (floor : ℕ) : List Form :=
  sub (const floor) (mul 1000 (var 17)) ::
    if leaf then [triRow true 0,triRow true 2,commonRow true 0 2] else
      [triRow false 0,triRow false 1,triRow false 2,triRow false 3,
       commonRow false 0 2,commonRow false 0 3,commonRow false 1 2,commonRow false 1 3]

theorem Together.joint_ok {floor : ℕ} (h : Together B U V p leaf floor) :
    All (inputs B U V p) (joint leaf floor) := by
  let X := inputs B U V p
  have hx : X 0 = 1 := rfl
  have ev : Eval X (var 17) p := Eval.var X 17
  have a (i) : Eval X (firstRow leaf i) (U i) := h.first.first_eval i
  have b (i) : Eval X (secondRow i) (V i) := second_eval i
  have t (i) (hit : leaf = false ∨ i = 0 ∨ i = 2) : Valid X (triRow leaf i) :=
    line_valid hx (((a i).add (b i)).add ev) (h.tri i hit)
  have c (i j) (bound : B.matrix i j+p+U i+U j+V i+V j ≤ 1) : Valid X (commonRow leaf i j) :=
    line_valid hx ((((((board_eval i j).add ev).add (a i)).add (a j)).add (b i)).add (b j)) bound
  apply All.cons (((Eval.const hx floor).sub (ev.mul 1000)).valid (by simpa using h.high))
  cases leaf
  · exact All.cons (t 0 (.inl rfl)) <| All.cons (t 1 (.inl rfl)) <|
      All.cons (t 2 (.inl rfl)) <| All.cons (t 3 (.inl rfl)) <|
      All.cons (c 0 2 h.ac) <| All.cons (c 0 3 (h.ad rfl)) <|
      All.cons (c 1 2 (h.bc rfl)) <| All.cons (c 1 3 (h.bd rfl)) (All.nil X)
  exact All.cons (t 0 (by simp)) <| All.cons (t 2 (by simp)) <| All.cons (c 0 2 h.ac) (All.nil X)

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
