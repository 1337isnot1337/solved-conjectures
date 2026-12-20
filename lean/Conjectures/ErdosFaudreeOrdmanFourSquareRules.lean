import Conjectures.ErdosFaudreeOrdmanFourSquareOutside
import Conjectures.ErdosFaudreeOrdmanFourSquareData

/-! Local inequalities for one or two outside rows. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

open ErdosFaudreeOrdmanRectangle.Star

abbrev Cross := Option (Fin 4 × Fin 4)

def Trigger (B : Board) : Cross → Prop
  | none => True
  | some (i,j) => 93/100 ≤ mass B.matrix 1 i + mass B.matrix 1 j

def triggerRows : Cross → List Form
  | none => []
  | some (i,j) => [sub (const 930) (mul 1000
      (add (dotForm (fun _ => 1) (boardRows i)) (dotForm (fun _ => 1) (boardRows j))))]

def singleRows (leaf : Bool) (edge : Cross) :=
  baseRows ++ bounds leaf (firstRow leaf) ++ extras leaf (firstRow leaf) ++ triggerRows edge

def pairRows (leaf : Bool) (floor : ℕ) (edge : Cross) :=
  baseRows ++ bounds leaf (firstRow leaf) ++ bounds false secondRow ++ limits (var 17) ++
    extras leaf (firstRow leaf) ++ extras false secondRow ++ joint leaf floor ++ triggerRows edge

def singleGoal (leaf : Bool) : Forms := fun j => mul 20 (res (firstRow leaf j))
def pairGoal (leaf : Bool) : Forms := fun j =>
  add (singleGoal leaf j) (mul 20 (res (secondRow j)))

variable {B : Board} {U V : Vec} {p : ℝ} {leaf : Bool} {floor : ℕ} {e : Cross}

theorem trigger_ok (h : Trigger B e) : All (inputs B U V p) (triggerRows e) := by
  rcases e with _|⟨i,j⟩
  · exact All.nil _
  let X := inputs B U V p
  have hx : X 0 = 1 := rfl
  have ev (i : Fin 4) : Eval X (dotForm (fun _ => 1) (boardRows i)) (mass B.matrix 1 i) := by
    simpa [weight,mass] using
      (eval_dot (x:=X) (F:=boardRows i) (q:=B.matrix i) (fun _ => 1) (board_eval i))
  refine All.cons (((Eval.const hx 930).sub (((ev i).add (ev j)).mul 1000)).valid ?_) (All.nil X)
  change 93/100 ≤ mass B.matrix 1 i + mass B.matrix 1 j at h
  push_cast
  linarith

theorem single_ok (g : Good B) (h : Outside B U leaf) (a : Trigger B e) :
    All (inputs B U V p) (singleRows leaf e) := by
  have ev := h.first_eval (V:=V) (p:=p)
  exact (((base_ok g).join (h.bounds_ok rfl ev)).join (h.extras_ok ev)).join (trigger_ok a)

theorem pair_ok (g : Good B) (h : Together B U V p leaf floor) (a : Trigger B e) :
    All (inputs B U V p) (pairRows leaf floor e) := by
  have ev := h.first.first_eval (V:=V) (p:=p)
  have ev' := second_eval (B:=B) (U:=U) (V:=V) (p:=p)
  have evp : Eval (inputs B U V p) (var 17) p := Eval.var _ 17
  exact (((((((base_ok g).join (h.first.bounds_ok rfl ev)).join
    (h.second.bounds_ok rfl ev')).join (limits_ok rfl evp h.limits)).join
    (h.first.extras_ok ev)).join (h.second.extras_ok ev')).join h.joint_ok).join (trigger_ok a)

def gains (U : Vec) : Vec := fun j => 20*(7*U j-1)

theorem single_eval (h : Outside B U leaf) (i : Fin 4) :
    Eval (inputs B U V p) (singleGoal leaf i) (gains U i) := by
  simpa [singleGoal,gains] using
    (eval_res rfl (h.first_eval (V:=V) (p:=p) i)).mul 20

theorem pair_eval (h : Together B U V p leaf floor) (i : Fin 4) :
    Eval (inputs B U V p) (pairGoal leaf i) ((gains U + gains V) i) := by
  refine (single_eval h.first i).add ?_
  simpa [gains] using
    (eval_res rfl (second_eval (B:=B) (U:=U) (V:=V) (p:=p) i)).mul 20

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
