import Conjectures.Erdos1032Circuit

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

variable {E : Seats k H R m}

theorem target_left (a : Address k H R m) (w : Width H m) (s : World k)
    (b : Box) (z : Fin H × Fin m) :
    target a w s (.inl b,false) z ≠ b.1.base true := by
  simp only [target,Bool.false_eq_true,and_false,ite_false]
  split
  · exact (Tint.away b.1 true).symm
  exact Tint.sep b.1 false

theorem Circuit.output_safe (ok : Circuit a w t E F) (s : World k) (g : Gate k) :
    F s (post E w (s.1+1) g) ≠ (kind g.1).1.base true := by
  unfold post
  rw [ok.leftT]
  exact target_left _ _ _ _ _

theorem Circuit.wire (ok : Circuit a w t E F) (i : Copy) (f : Family) (v : Word k)
    (x : Vertex k R w) (h : hits a w (i+1) f (a.read v) x) (s : World k) :
    F s (post E w i (pin f node (Fin.last k) v)) ≠ F s x ∧
    F s (post E w i (pin f aux (Fin.last k) v)) ≠ F s x := by
  have cases (j i : Copy) : i = j ∨ i = j+1 ∨ i = j+2 ∨ i = j+3 := by decide +revert
  rcases cases s.1 i with rfl|rfl|rfl|rfl
  · rw [ok.active,ok.active,live_bottom,ok.toWitness.hit h]
    exact out_safe a w s f (a.read v)
  · have add (j : Copy) : j+1+1 = j+2 := by decide +revert
    rw [add] at h
    rw [ok.toIdle _ _ _ _ h]
    exact ⟨ok.output_safe s (pin f node (Fin.last k) v),
      ok.output_safe s (pin f aux (Fin.last k) v)⟩
  · have add (j : Copy) : j+2+1 = j+3 := by decide +revert
    rw [add] at h
    rw [ok.idle,ok.idle]
    have out := (ok.toPrev _ _ _ _ h).symm
    exact ⟨out,out⟩
  have add (j : Copy) : j+3+1 = j := by decide +revert
  rw [add] at h
  rw [ok.prev,ok.prev]
  let u := a.word s f
  let color := answer E a s f (a.read (follow (restrictWord (le_refl k) v) u))
  change color ≠ F s x ∧ color ≠ F s x
  dsimp only [color]
  rw [follow_last]
  have out := (ok.toActive _ _ _ _ h).symm
  exact ⟨out,out⟩
end
end Erdos1032
