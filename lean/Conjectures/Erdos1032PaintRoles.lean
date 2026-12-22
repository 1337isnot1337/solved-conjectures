import Conjectures.Erdos1032PaintBox
import Conjectures.Erdos1032PaintPad

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)

def color : Vertex k R w → Hue
  | .inl x => eval x s
  | .inr (.inl (.inl (i,b,r,c,x))) => boxL a w E s i b r c x
  | .inr (.inl (.inr (i,b,r,c,x))) => boxR a w E s i b r c x
  | .inr (.inr (.inl ⟨(i,p,r),x⟩)) => padL a w t s i p r x
  | .inr (.inr (.inr ((i,p,r),y))) => padR a w t s i p r y

theorem color_left (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) :
    color a w t E s (left i b r c x) = boxL a w E s i b r c x := rfl

theorem color_right (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) :
    color a w t E s (right i b r c x) = boxR a w E s i b r c x := rfl

theorem color_small (i : Copy) (p : Pad) (r : Fin H) (x : Fin (w.size (i,p,r))) :
    color a w t E s (small (i,p,r) x) = padL a w t s i p r x := rfl

theorem color_fixed (i : Copy) (p : Pad) (r : Fin H) (x : Fin m) :
    color a w t E s (fixed (i,p,r) x) = padR a w t s i p r x := rfl

end
end Erdos1032.Paint
