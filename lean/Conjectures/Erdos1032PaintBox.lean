import Conjectures.Erdos1032PaintBase

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)

def boxL (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) : Hue :=
  if i - s.1 = 0 then E.fill (E.permit a s) (live a w s) b (r,c,x)
  else if i - s.1 = 1 then target a w s (.inl b,false) (r,x)
  else if i - s.1 = 2 then b.2.1
  else E.fill (fun z _ => z.2.2.1) (before E a s) b (r,c,x)

def boxR (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) : Hue :=
  if i - s.1 = 0 then E.permit a s b r
  else if i - s.1 = 1 then target a w s (.inl b,true) (reverse a c,x)
  else if i - s.1 = 2 then b.2.1 + 1
  else b.2.2.1

theorem active_box (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) :
    E.fill (E.permit a s) (live a w s) b (r,c,x) ≠ E.permit a s b r :=
  E.safe _ _ (live_safe a w E s) _ (r,c,x)

theorem prev_box (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) :
    E.fill (fun z _ => z.2.2.1) (before E a s) b (r,c,x) ≠ b.2.2.1 :=
  E.safe (fun z _ => z.2.2.1) _ (before_safe E a s) _ _

theorem box_pair (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x y : Fin m)
    (h : i ≠ s.1 + 1) : boxL a w E s i b r c x ≠ boxR a w E s i b r c y := by
  rcases others _ _ h with u | u | u <;> rw [boxL,boxR,u]
  · simp only [ite_true]
    exact active_box a w E s b r c x
  · exact left_diff b.2.1
  simp only [show (3:Copy) ≠ 0 by decide,show (3:Copy) ≠ 1 by decide,
    show (3:Copy) ≠ 2 by decide,ite_false]
  exact prev_box a E s b r c x

end
end Erdos1032.Paint
