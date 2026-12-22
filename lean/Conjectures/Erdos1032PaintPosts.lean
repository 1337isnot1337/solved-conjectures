import Conjectures.Erdos1032PaintRoles

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)

theorem post_active (g : Gate k) : color a w t E s (post E w s.1 g) = live a w s g := by
  rw [post,color_left,boxL,active,ite_eq_left rfl]
  exact E.kept (E.permit a s) (live a w s) g

theorem post_idle (g : Gate k) :
    color a w t E s (post E w (s.1+2) g) = (kind g.1).2.1 := by
  rw [post,color_left,boxL,idle]
  rfl

theorem post_prev (g : Gate k) :
    color a w t E s (post E w (s.1+3) g) = before E a s g := by
  rw [post,color_left,boxL,prev]
  simp only [show (3:Copy) ≠ 0 by decide,show (3:Copy) ≠ 1 by decide,
    show (3:Copy) ≠ 2 by decide,ite_false]
  exact E.kept (fun b _ => b.2.2.1) (before E a s) g

end
end Erdos1032.Paint
