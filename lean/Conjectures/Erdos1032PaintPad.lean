import Conjectures.Erdos1032PaintBase

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)

def padL (i : Copy) (p : Pad) (r : Fin H) (x : Fin (w.size (i,p,r))) : Hue :=
  if i - s.1 = 0 then free (free (eval (t.atSlot i p r) s))
  else if i - s.1 = 1 then
    if s.2.1.dest = .inr p ∧ (s.2.1.special = true ∨
      (r = (a.left s).1 ∧ x = w.fold (i,p,r) (a.left s).2))
    then (Kind.tint (.inr p)).alt else p.1
  else if i - s.1 = 2 then p.2.1
  else p.2.2

def padR (i : Copy) (p : Pad) (r : Fin H) (y : Fin m) : Hue :=
  if i - s.1 = 0 then free (eval (t.atSlot i p r) s)
  else if i - s.1 = 1 then target a w s (.inr p,true) (r,y)
  else if i - s.1 = 2 then p.2.1 + 1
  else p.2.2 + 1

theorem pad_pair (i : Copy) (p : Pad) (r : Fin H) (x : Fin (w.size (i,p,r))) (y : Fin m)
    (h : i ≠ s.1 + 1) : padL a w t s i p r x ≠ padR a w t s i p r y := by
  rcases others _ _ h with u | u | u <;> rw [padL,padR,u]
  · exact free_ne _
  · exact left_diff _
  exact left_diff _

theorem extra_pair (i : Copy) (p : Pad) (r : Fin H) (y : Fin m)
    (h : i ≠ s.1 + 1) : eval (t.atSlot i p r) s ≠ padR a w t s i p r y := by
  rcases others _ _ h with u | u | u <;> rw [padR,u]
  · exact (free_ne _).symm
  · rw [t.idle i p r s u]
    exact left_diff _
  rw [t.prev i p r s u]
  exact left_diff _

theorem small_target (p : Pad) (r : Fin H) (x : Fin m) :
    padL a w t s (s.1+1) p r (w.fold _ x) = target a w s (.inr p,false) (r,x) := by
  rw [padL,next_copy]
  exact pad_fold a w s p r x

end
end Erdos1032.Paint
