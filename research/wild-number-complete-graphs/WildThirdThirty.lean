import WildThirdTotal
import WildThirdEntries
import WildThirdJoint
import WildRepairDistance

/-!
# Combined conclusions, with no external numerical bounds

The remaining inputs describe the markings, filling counts and
one-colour losses, as detailed in the accompanying notes.
-/

namespace WildExchange.Teams.Third
open Finset WildFour Cyclic

theorem verified : Rates ∧ Checks := ⟨fun h k ok => entries h k ok,joint⟩

variable {S C : Type*} [Fintype C] (F : Factorization Point C)
    {mode : Mode} (H : Fin (choices mode) → Finset S)
    (key : (Point → Point → Prop) → Fin (choices mode) × S)

private theorem change_decider {L : Finset Line} {d e : DecidableEq (Point → Point → Prop)}
    (h : 100 ≤ (@image _ _ d Double.together L).card) :
    100 ≤ (@image _ _ e Double.together L).card := by
  rwa [Subsingleton.elim e d]

open scoped Classical in
theorem thirty (w : Schedule mode)
    (A : ∀ i, Fillings F (H i) key i mode (w.plan i))
    (nc : Fintype.card C = 33) :
    (∃ Z : Finset Line, winsBound mode ≤ (Z.image together).card ∧
      ∀ P ∈ Z, P none = none ∧ bad F P = ∅ ∧
        ∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
          ∀ Q ∈ L, Double.square F P Q) ∧
    (∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
      ∀ Q ∈ L, Q none = none ∧ bad F Q ≠ ∅ ∧ ¬ Double.immediate F Q ∧
        ∃ s t, Double.separated s t ∧ bad F (change (change Q s) t) = ∅ ∧
          change (change Q s) t = change (change Q t) s) ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  obtain ⟨r,h⟩ := verified
  obtain ⟨Z,ok,z⟩ := distinct F H key r h w A
  refine ⟨⟨Z,z,fun P hp => ⟨(ok P hp).1,(ok P hp).2,?_⟩⟩,?_,sharp F H key r h w A nc⟩
  · obtain ⟨L,n,p⟩ := Double.one_hundred F P (ok P hp).2
    exact ⟨L,change_decider n,p⟩
  have posN : 0 < winsBound mode := by cases mode <;> decide
  have pos : Z.Nonempty := card_pos.mp (by have := card_image_le (s := Z) (f := together); omega)
  obtain ⟨P,hp⟩ := pos
  obtain ⟨R,count,all⟩ := Double.at_distance_two F P (ok P hp).2
  refine ⟨R,change_decider count,fun Q hq => ?_⟩
  have a := (all Q hq).1
  exact ⟨a.1.trans (ok P hp).1,a.2⟩

end WildExchange.Teams.Third
