import Conjectures.Erdos1032Target

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ}

structure Witness (a : Address k H R m) (w : Width H m) (t : Slots (Digit k) H)
    (F : World k → Vertex k R w → Hue) : Prop where
  light : ∀ s x, F s (lamp x) = eval x s
  leftT : ∀ s b r c x, F s (left (s.1+1) b r c x) =
    target a w s (.inl b,false) (r,x)
  rightT : ∀ s b r v y, F s (right (s.1+1) b r (a.col v) y) =
    target a w s (.inl b,true) (v,y)
  smallT : ∀ s p r x, F s (small (s.1+1,p,r) (w.fold _ x)) =
    target a w s (.inr p,false) (r,x)
  fixedT : ∀ s p r y, F s (fixed (s.1+1,p,r) y) =
    target a w s (.inr p,true) (r,y)
  boxOther : ∀ s i b r c x y, i ≠ s.1+1 →
    F s (left i b r c x) ≠ F s (right i b r c y)
  padOther : ∀ s i p r x y, i ≠ s.1+1 →
    F s (small (i,p,r) x) ≠ F s (fixed (i,p,r) y)
  extraOther : ∀ s i p r y, i ≠ s.1+1 →
    F s (lamp (t.atSlot i p r)) ≠ F s (fixed (i,p,r) y)

end
end Erdos1032
