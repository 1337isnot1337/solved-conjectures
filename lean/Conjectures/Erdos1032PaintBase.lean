import Conjectures.Erdos1032Circuit

namespace Erdos1032.Paint
open Function Table Vertex
open scoped Classical
noncomputable section

variable {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Slots (Digit k) H) (E : Seats k H R m) (s : World k)

theorem active (x : Copy) : x - x = 0 := by decide +revert
theorem next_copy (x : Copy) : x + 1 - x = 1 := by decide +revert
theorem idle (x : Copy) : x + 2 - x = 2 := by decide +revert
theorem prev (x : Copy) : x + 3 - x = 3 := by decide +revert
theorem others (x y : Copy) (h : x ≠ y+1) : x-y = 0 ∨ x-y = 2 ∨ x-y = 3 := by decide +revert

theorem zero (u : Hue) : u + 0 = u := by decide +revert
theorem left_diff (u : Hue) : u ≠ u + 1 := by decide +revert
theorem pad_diff (u : Hue) : u ≠ u + 2 := by decide +revert
theorem side_diff (u : Hue) : u + 1 ≠ u + 2 := by decide +revert

def free (u : Hue) : Hue := if u = 1 then 2 else 1

theorem free_ne (u : Hue) : free u ≠ u := by decide +revert
theorem free_nz (u : Hue) : free u ≠ 0 := by decide +revert

theorem live_safe (g : Gate k) :
    live a w s g ≠ E.permit a s (kind g.1) (E.seat g).1 := by
  rw [E.used]
  exact live_ne _ _ _ _

def reverse (a : Address k H R m) (c : Fin R) := (a.onto c).choose

theorem reverse_col (c : Fin R) : a.col (reverse a c) = c := (a.onto c).choose_spec

theorem right_target (b : Box) (v : Fin H) (y : Fin m) :
    target a w s (.inl b,true) (reverse a (a.col v),y) =
      target a w s (.inl b,true) (v,y) := by
  simp only [target,fire,reverse_col]

end
end Erdos1032.Paint
