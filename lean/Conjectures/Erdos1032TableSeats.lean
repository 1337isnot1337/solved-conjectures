import Conjectures.Erdos1032Branch
import Conjectures.Erdos1032TablePlace

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

structure Seats (k H R m : ℕ) where
  seat : Gate k ↪ Fin H × Fin R × Fin m
  same : ∀ g z : Gate k, (seat g).1 = (seat z).1 → g.1 = z.1

theorem seats (hH : 0 < H) (hR : 0 < R) (hm : 0 < m)
    (bound : Fintype.card (Batch k) * (R*m) + (∑ b : Batch k, Fintype.card (Items b)) ≤ H*(R*m)) :
    Nonempty (Seats k H R m) := by
  obtain ⟨e,h⟩ := Table.place (@Items k) hH hR hm bound
  exact ⟨⟨e,fun g z => h g.1 g.2 z.1 z.2⟩⟩

namespace Seats
variable (E : Seats k H R m)

theorem next_ne (c : Hue) : c + 1 ≠ c := by decide +revert

def permit (a : Address k H R m) (s : World k) (b : Box) (r : Fin H) : Hue :=
  if h : ∃ g : Gate k, kind g.1 = b ∧ (E.seat g).1 = r then
    ban h.choose.1 (a.word s h.choose.1.1.1)
  else b.2.2.2 + 1

theorem allowed (a : Address k H R m) (s : World k) (b : Box) (r : Fin H) :
    E.permit a s b r ≠ b.2.2.2 := by
  unfold permit
  split
  · next h =>
    have u := ban_ne h.choose.1 (a.word s h.choose.1.1.1)
    rw [h.choose_spec.1] at u
    exact u
  exact next_ne _

theorem used (a : Address k H R m) (s : World k) (g : Gate k) :
    E.permit a s (kind g.1) (E.seat g).1 = ban g.1 (a.word s g.1.1.1) := by
  have h : ∃ z : Gate k, kind z.1 = kind g.1 ∧ (E.seat z).1 = (E.seat g).1 := ⟨g,rfl,rfl⟩
  rw [permit,dite_eq_left h,E.same _ _ h.choose_spec.2]

end Seats
end
end Erdos1032
