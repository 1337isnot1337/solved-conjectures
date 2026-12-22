import Conjectures.Erdos1032Witness

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

/-- Vertices reached by a nominal output in copy i. Several positions
may address the same vertex, and a row address can reach many blocks. -/
inductive hits (a : Address k H R m) (w : Width H m) (i : Copy) :
    Family → Fin H × Fin m → Vertex k R w → Prop
  | left (b r c x) : hits a w i (.inl b,false) (r,x) (Vertex.left i b r c x)
  | right (b r j y) : hits a w i (.inl b,true) (j,y) (Vertex.right i b r (a.col j) y)
  | small (p r x) : hits a w i (.inr p,false) (r,x)
      (Vertex.small (i,p,r) (w.fold (i,p,r) x))
  | fixed (p r y) : hits a w i (.inr p,true) (r,y) (Vertex.fixed (i,p,r) y)

theorem Witness.hit (ok : Witness a w t F) {s : World k} {f : Family}
    {y : Fin H × Fin m} {x : Vertex k R w}
    (h : hits a w (s.1+1) f y x) : F s x = target a w s f y := by
  cases h with
  | left b r c x => exact ok.leftT s b r c x
  | right b r j y => exact ok.rightT s b r j y
  | small p r x => exact ok.smallT s p r x
  | fixed p r y => exact ok.fixedT s p r y
end
end Erdos1032
