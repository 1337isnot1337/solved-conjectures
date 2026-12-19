import Conjectures.PostageHigher
import Conjectures.PostageNetwork

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


/-- There are finitely many incidence and remainder data, independently of
the choice of the high digit code. -/
abbrev Scenario (h n : ℕ) (B : Type) :=
  Finset (Finset B) × (Finset B → Finset (Fin h) × Fin n)

def Valid (e : G.Edge) (c : Scenario h n (T × Fin m)) :=
  Joint.Pattern h c.1 ∧ ∀ i, G.lab e i ∉ Joint.pool c.1

def entry (e : G.Edge) (ω : G.Ω) (a : Finset (T × Fin m)) (r : Finset (Fin h) × Fin n) :=
  (∑ i ∈ r.1, (G.mark ω (G.vertex e i) : G.Cell)) +
    (∑ v ∈ a, G.part ω v) - (r.2.val : G.Cell)

def Happened (e : G.Edge) (c : Scenario h n (T × Fin m)) (x : Joint.Words c.1 X) (ω : G.Ω) :=
  ∃ z : G.Cell, ∀ a ∈ c.1,
    G.entry e ω a (c.2 a) + G.up (Joint.score G.A x a) = z

def Possible (e : G.Edge) (ω : G.Ω) (c : Scenario h n (T × Fin m)) :=
  G.Valid e c ∧ ∃ x, G.Happened e c x ω

theorem replace_word {e : G.Edge} {c : Scenario h n (T × Fin m)}
    {x y : Joint.Words c.1 X} {ω : G.Ω} {d : ℤ}
    (hx : G.Happened e c x ω)
    (hy : ∀ a ∈ c.1, Joint.score G.A x a - Joint.score G.A y a = d) :
    G.Happened e c y ω := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨z - G.up d,?_⟩
  intro a ha
  rw [← hz a ha,← hy a ha,Int.cast_sub,map_sub,add_sub_assoc,sub_sub_cancel]

end
end Postage.Place.Stage
