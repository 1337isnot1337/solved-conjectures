import Conjectures.Erdos1032PaintRoles

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)
variable {f : Family} {y : Fin H × Fin m} {x : Vertex k R w}

theorem to_idle (h : hits a w (s.1+2) f y x) : color a w t E s x = f.v := by
  cases h with
  | left b r c x =>
    rw [color_left,boxL,idle]
    exact (zero b.2.1).symm
  | right b r j y =>
    rw [color_right,boxR,idle]
    rfl
  | small p r x =>
    rw [color_small,padL,idle]
    exact (zero p.2.1).symm
  | fixed p r y =>
    rw [color_fixed,padR,idle]
    rfl

theorem to_prev (h : hits a w (s.1+3) f y x) : color a w t E s x ≠ f.i := by
  cases h with
  | left b r c x =>
    rw [color_left,boxL,prev]
    simp only [show (3:Copy) ≠ 0 by decide,show (3:Copy) ≠ 1 by decide,
      show (3:Copy) ≠ 2 by decide,ite_false,Family.i,Bool.false_eq_true,zero]
    exact prev_box a E s b r c x
  | right b r j y =>
    rw [color_right,boxR,prev]
    exact left_diff b.2.2.1
  | small p r x =>
    rw [color_small,padL,prev]
    exact pad_diff p.2.2
  | fixed p r y =>
    rw [color_fixed,padR,prev]
    exact side_diff p.2.2

theorem to_active (h : hits a w s.1 f y x) : color a w t E s x ≠ answer E a s f y := by
  cases h with
  | left b r c x =>
    rw [color_left,boxL,active,ite_eq_left rfl,answer]
    exact active_box a w E s b r c x
  | right b r j y =>
    rw [color_right,boxR,active,ite_eq_left rfl,answer]
    exact E.allowed a s b r
  | small p r x =>
    rw [color_small,padL,active,ite_eq_left rfl]
    exact free_nz _
  | fixed p r y =>
    rw [color_fixed,padR,active,ite_eq_left rfl]
    exact free_nz _

end
end Erdos1032.Paint
