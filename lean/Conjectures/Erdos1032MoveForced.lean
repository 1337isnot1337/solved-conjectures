import Conjectures.Erdos1032MoveArrow

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

theorem force_ordinary {f : Family} {u : Mode} {x : Hue} (normal : u.special = false)
    (ne : x ≠ f.z ∧ x ≠ f.second u) : x = f.c := by
  refine Tint.third f.1.tint f.2 x ne.1 ?_
  simpa only [Family.second,Family.w,normal,Bool.false_eq_true,false_and,ite_false] using ne.2

theorem force_special {p : Pad} {x : Hue}
    (ne : x ≠ Family.z (.inr p,true) ∧ x ≠ Family.second (.inr p,true) (.inr p)) :
    x = p.1 := by
  have third (b : Tint) (y : Hue) (h : y ≠ b.base true) (g : y ≠ b.alt) :
      y = b.base false := by decide +revert
  have h : Family.second (.inr p,true) (.inr p) = Family.c (.inr p,true) := by
    simp [Family.second,Mode.dest,Mode.special]
  rw [h] at ne
  exact third (p.1,true) x ne.1 ne.2

/-- In an ordinary mode both endpoints of the selected edge must take
the third color. The special mode forces agreement with a control. -/
theorem conflict (s : World k) (g : Vertex k R w → Hue)
    (light : ∀ x, g (lamp x) = eval x s)
    (dest : ∀ f : Family, f.1 = s.2.1.dest → ∀ x,
      hits a w (s.1+1) f (a.read (a.word s f)) x →
      g x ≠ f.z ∧ g x ≠ f.second s.2.1) :
    ∃ x y, Mark w t x y ∧ g x = g y := by
  let r := (a.left s).1
  let j := (a.right s).1
  let x := (a.left s).2
  let y := (a.right s).2
  rcases mode : s.2.1 with (b|p)|p
  · have first := dest (.inl b,false) (by rw [mode]; rfl)
      (left (s.1+1) b r (a.col j) x) (hits.left b r (a.col j) x)
    have last := dest (.inl b,true) (by rw [mode]; rfl)
      (right (s.1+1) b r (a.col j) y) (hits.right b r j y)
    have normal : s.2.1.special = false := by rw [mode]; rfl
    exact ⟨_,_,Mark.box _ _ _ _ _ _,(force_ordinary normal first).trans
      (force_ordinary normal last).symm⟩
  · have first := dest (.inr p,false) (by rw [mode]; rfl)
      (small (s.1+1,p,r) (w.fold _ x)) (by rw [a.padL]; exact hits.small p r x)
    have last := dest (.inr p,true) (by rw [mode]; rfl)
      (fixed (s.1+1,p,r) y) (by rw [a.padR]; exact hits.fixed p r y)
    have normal : s.2.1.special = false := by rw [mode]; rfl
    exact ⟨_,_,Mark.pad _ _ _,(force_ordinary normal first).trans
      (force_ordinary normal last).symm⟩
  have last := dest (.inr p,true) (by rw [mode]; rfl)
    (fixed (s.1+1,p,r) y) (by rw [a.padR]; exact hits.fixed p r y)
  rw [mode] at last
  refine ⟨_,_,Mark.extra (s.1+1) p r y,?_⟩
  have add (i : Copy) : i+1-i = 1 := by decide +revert
  rw [light,t.target _ _ _ _ (add s.1)]
  exact (force_special last).symm
end
end Erdos1032
