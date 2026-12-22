import Conjectures.Erdos1032MoveEdge

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m} {t : Slots (Digit k) H}
  {E : Seats k H R m} {F : World k → Vertex k R w → Hue}
  {s : World k} {g : Vertex k R w → Hue}

theorem cycle (i j : Copy) : i = j ∨ i = j+1 ∨ i = j+2 ∨ i = j+3 := by decide +revert

theorem Circuit.target_post (ok : Circuit a w t E F) (s : World k) (z : Gate k) :
    let b := kind z.1
    let y := F s (post E w (s.1+1) z)
    y = b.1.base false ∨ y = b.1.alt ∧ s.2.1.dest = .inl b := by
  dsimp only [post]
  rw [ok.leftT]
  unfold target
  split
  next fire =>
    right
    simp only [Bool.false_eq_true,and_false,ite_false]
    exact ⟨rfl,fire.1⟩
  exact Or.inl rfl

def quiet (b : Box) (i j : Copy) : Hue :=
  if i = j+1 then b.1.base true else if i = j+2 then b.2.1+1 else b.2.2.1

theorem Circuit.quiet_ne (ok : Circuit a w t E F) (s : World k) (z : Gate k)
    (i : Copy) (off : i ≠ s.1) :
    F s (post E w i z) ≠ quiet (kind z.1) i s.1 := by
  rcases cycle i s.1 with e|e|e|e
  · exact (off e).elim
  · subst i
    rw [quiet,ite_eq_left rfl]
    exact ok.output_safe s z
  · subst i
    have u : ∀ j : Copy, j+2 ≠ j+1 := by decide
    rw [quiet,ite_eq_right (u _),ite_eq_left rfl,ok.idle]
    exact (Seats.next_ne _).symm
  subst i
  have u : ∀ j : Copy, j+3 ≠ j+1 := by decide
  have v : ∀ j : Copy, j+3 ≠ j+2 := by decide
  rw [quiet,ite_eq_right (u _),ite_eq_right (v _),ok.prev]
  exact before_safe _ _ _ _

theorem Circuit.forbid (ok : Circuit a w t E F) (resp : Respects F g)
    (light : ∀ x, g (lamp x) = eval x s)
    (z : Gate k) (d : Digit k) (l : Mode → Bool → Hue)
    (safe : ∀ u : World k, live a w u z ≠ l u.2.1 (u.2.2 d)) :
    g (post E w s.1 z) ≠ l s.2.1 (s.2.2 d) := by
  let x : Lamp k := (s.1,d,quiet (kind z.1) s.1,l)
  have sep (u) : F u (post E w s.1 z) ≠ F u (lamp x) := by
    rw [ok.light]
    simp only [Table.eval,x]
    split
    next e => rw [e,ok.active]; exact safe u
    next e => exact ok.quiet_ne u z s.1 e
  have h := resp _ _ sep
  rw [light] at h
  simpa [x,Table.eval] using h

end
end Erdos1032
