import Conjectures.Erdos1032TableSeats

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

namespace Seats
variable (E : Seats k H R m) (deny : Box → Fin H → Hue) (v : Gate k → Hue)

def fill (b : Box) (u : Fin H × Fin R × Fin m) : Hue :=
  if h : ∃ g : Gate k, kind g.1 = b ∧ E.seat g = u then
    v h.choose
  else deny b u.1 + 1

theorem kept (g : Gate k) : E.fill deny v (kind g.1) (E.seat g) = v g := by
  have h : ∃ z : Gate k, kind z.1 = kind g.1 ∧ E.seat z = E.seat g := ⟨g,rfl,rfl⟩
  rw [fill,dite_eq_left h,E.seat.injective h.choose_spec.2]

theorem safe (ok : ∀ g, v g ≠ deny (kind g.1) (E.seat g).1)
    (b : Box) (u : Fin H × Fin R × Fin m) :
    E.fill deny v b u ≠ deny b u.1 := by
  unfold fill
  split
  · next h =>
    have k := ok h.choose
    rw [h.choose_spec.1,h.choose_spec.2] at k
    exact k
  exact next_ne _

end Seats
end
end Erdos1032
