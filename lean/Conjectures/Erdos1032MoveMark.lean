import Conjectures.Erdos1032Roles

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

variable {E : Seats k H R m}

theorem target_distinct (y z : Gate k)
    (ok : Circuit a w t E F) (s : World k)
    (tint : (kind y.1).1.1 = (kind z.1).1.1)
    (first : (kind y.1).1.2 = true) (second : (kind z.1).1.2 = false) :
    F s (post E w (s.1+1) y) ≠ F s (post E w (s.1+1) z) := by
  let u := (kind y.1).1.1
  have a1 : (kind y.1).1 = (u,true) := Prod.ext rfl first
  have b1 : (kind z.1).1 = (u,false) := Prod.ext tint.symm second
  have tr := ok.target_post s y
  have tz := ok.target_post s z
  dsimp only at tr tz
  rw [a1] at tr
  rw [b1] at tz
  rcases tr with e|⟨e,l⟩ <;> rcases tz with h|⟨h,r⟩ <;> rw [e,h]
  · exact Tint.sep (u,true) false
  · exact Tint.away (u,true) false
  · exact (Tint.away (u,false) false).symm
  have same := Sum.inl.inj (l.symm.trans r)
  rw [same,second] at first
  contradiction

theorem Circuit.path (ok : Circuit a w t E F) (j : Copy) (f : Family) (v : Word k)
    (i : Fin k) (s : World k) :
    let y := F s (post E w j (pin f (cut (v i)) i.castSucc v))
    y ≠ F s (post E w j (pin f node i.castSucc v)) ∧
    y ≠ F s (post E w j (pin f node i.succ v)) := by
  dsimp only
  rcases cycle j s.1 with rfl|rfl|rfl|rfl
  · rw [ok.active,ok.active,ok.active]
    exact live_path a w s f v i
  · constructor
    · exact target_distinct _ _ ok s rfl rfl rfl
    exact target_distinct _ _ ok s rfl rfl rfl
  · rw [ok.idle,ok.idle,ok.idle]
    exact ⟨Seats.next_ne f.i,Seats.next_ne f.i⟩
  rw [ok.prev,ok.prev,ok.prev]
  constructor
  · exact (before_safe E a s (pin f node i.castSucc v)).symm
  exact (before_safe E a s (pin f node i.succ v)).symm
end
end Erdos1032
