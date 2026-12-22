import Conjectures.Erdos1032PaintRoles

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)

theorem witness : Witness a w t (color a w t E) where
  light _ _ := rfl
  leftT s b r c x := by
    rw [color_left,boxL,next_copy]
    rfl
  rightT s b r v y := by
    rw [color_right,boxR,next_copy]
    exact right_target a w s b v y
  smallT s p r x := small_target a w t s p r x
  fixedT s p r y := by
    rw [color_fixed,padR,next_copy]
    rfl
  boxOther s i b r c x y := box_pair a w E s i b r c x y
  padOther s i p r x y := pad_pair a w t s i p r x y
  extraOther s i p r y := extra_pair a w t s i p r y

end
end Erdos1032.Paint
