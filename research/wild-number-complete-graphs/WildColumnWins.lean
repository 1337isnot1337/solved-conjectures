import WildColumnDistinct
import WildColumnChoose
import WildColumnForward
import WildColumnBackward
import WildColumnPlain
import WildColumnExample
import WildExchangeSharp
import WildRepairDistance

/-! # Sharp values and two-exchange repairs under the individual matching hypothesis -/

namespace WildExchange.Pairs
open Finset WildFour Cyclic

theorem verified : Rates := by
  intro r
  cases r
  · exact forward_bounds
  · exact backward_bounds
  · exact plain_bounds

theorem sample_covered : covered Sample.palette := by
  intro c
  obtain ⟨j,t,h|h⟩ := Sample.uses_switches c
  · exact ⟨.forward,j,t,h⟩
  · exact ⟨.backward,j,t,h⟩

variable {C : Type*} [Fintype C]
    (F : Factorization Point C)

private theorem agree {L : Finset Line} {d e : DecidableEq (Point → Point → Prop)}
    (h : 100 ≤ (@image _ _ d Double.together L).card) :
    100 ≤ (@image _ _ e Double.together L).card := by
  rwa [Subsingleton.elim e d]

open scoped Classical in
theorem finish (nc : Fintype.card C = 33) (ok : covered F) :
    (∃ Z : Finset Line, 1188 ≤ (Z.image Double.together).card ∧
      ∀ P ∈ Z, P none = none ∧ bad F P = ∅ ∧
        ∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
          ∀ Q ∈ L, Double.square F P Q) ∧
    (∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
      ∀ Q ∈ L, Q none = none ∧ bad F Q ≠ ∅ ∧ ¬ Double.immediate F Q ∧
        ∃ u v, Double.separated u v ∧ bad F (change (change Q u) v) = ∅ ∧
          change (change Q u) v = change (change Q v) u) ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  have n := supply F verified nc ok
  have inj : Function.Injective (Double.together ∘ applyAt) := by
    intro g f eq
    exact distinct (fun x y => Iff.of_eq (congrFun (congrFun eq x) y))
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide) n)
  refine ⟨⟨(available F).image applyAt,?_,?_⟩,?_,
    sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block]) nc (applyAt g) rfl
      (win F hg)⟩
  · rwa [image_image,card_image_of_injective _ inj]
  · intro P hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨L,count,all⟩ := Double.one_hundred F (applyAt i) (win F hi)
    exact ⟨rfl,win F hi,L,agree count,all⟩
  obtain ⟨L,count,all⟩ := Double.at_distance_two F (applyAt g) (win F hg)
  exact ⟨L,agree count,fun Q hQ => (all Q hQ).1⟩

end WildExchange.Pairs
