import Conjectures.Erdos1032Active
import Conjectures.Erdos1032TableFill
import Conjectures.Erdos1032Witness
import Conjectures.Erdos1032MoveArrow

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ}

def post (E : Seats k H R m) (w : Width H m) (i : Copy) (g : Gate k) : Vertex k R w :=
  let y := E.seat g
  left i (kind g.1) y.1 y.2.1 y.2.2

def answer (E : Seats k H R m) (a : Address k H R m) (s : World k)
    (f : Family) (y : Fin H × Fin m) : Hue :=
  match f.1, f.2 with
  | .inl b,false => E.permit a s b y.1
  | .inl b,true => b.2.2.2
  | .inr _,_ => 0

def before (E : Seats k H R m) (a : Address k H R m) (s : World k) (g : Gate k) : Hue :=
  let f := g.1.1.1
  match g.1.1.2 with
  | some (some _) => f.p
  | _ => answer E a s f (a.read (follow g.2 (a.word s f)))

theorem answer_safe (E : Seats k H R m) (a : Address k H R m) (s : World k)
    (f : Family) (y : Fin H × Fin m) : answer E a s f y ≠ f.p := by
  rcases f with ⟨b|p,_|_⟩
  · simpa [answer,Family.p] using E.allowed a s b y.1
  · exact (Seats.next_ne b.2.2.2).symm
  · exact (by decide : (0:Hue) ≠ 1)
  · exact (by decide : (0:Hue) ≠ 1)

theorem before_safe (E : Seats k H R m) (a : Address k H R m) (s : World k)
    (g : Gate k) : before E a s g ≠ (kind g.1).2.2.1 := by
  rcases g with ⟨⟨⟨f,_|(_|r)⟩,i⟩,x⟩
  · exact answer_safe _ _ _ _ _
  · exact answer_safe _ _ _ _ _
  exact (Seats.next_ne f.p).symm

/-- The three inactive roles and the active computation in each copy. -/
structure Circuit (a : Address k H R m) (w : Width H m) (t : Slots (Digit k) H)
    (E : Seats k H R m) (F : World k → Vertex k R w → Hue) : Prop extends Witness a w t F where
  active : ∀ s g, F s (post E w s.1 g) = live a w s g
  idle : ∀ s g, F s (post E w (s.1+2) g) = (kind g.1).2.1
  prev : ∀ s g, F s (post E w (s.1+3) g) = before E a s g
  toIdle : ∀ s f y x, hits a w (s.1+2) f y x → F s x = f.v
  toPrev : ∀ s f y x, hits a w (s.1+3) f y x → F s x ≠ f.i
  toActive : ∀ s f y x, hits a w s.1 f y x → F s x ≠ answer E a s f y

end
end Erdos1032
