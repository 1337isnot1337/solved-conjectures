import WildTeamColours
import WildColourCuts
import WildComplete
import WildThreeLower

/-!
# Exact wild number for three teams of seven

The input is a symmetric colouring, injective on each vertex's incident
edges. At order 22 only the team hypotheses omit the chosen root. In
both cases the conclusion uses cuts of the original complete graph.
-/

namespace WildFour
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]

/-- At order 21, add a root for the matching argument and then pull
the selected edges back to the given vertices. -/
theorem wild21 (col : V → V → C) (nv : Fintype.card V = 21)
    (nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    {A B D : Finset V} (teams : TeamPartition univ A B D)
    (condition : TeamCondition col univ A B D) :
    HasWildNumber col 14 := by
  refine ⟨?_,fun _ w => colour_lower21 col nv nc sym inj w.1 w.2⟩
  obtain ⟨F,same,_⟩ := complete21 col nv nc sym inj
  have cover : ∀ y : Option V, y ≠ none ↔ y ∈ (univ : Finset V).image some := by
    rintro (_ | x) <;> simp
  have h := condition.completed (F := F) teams (fun _ _ eq => Option.some.inj eq) cover same
  exact h.1.colourCuts same

/-- At order 22 the team condition is tested on the 21 points left
after deleting z, and all 22 points enter the cut condition. -/
theorem wild22 (col : V → V → C) (nv : Fintype.card V = 22)
    (nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (z : V) {A B D : Finset V} (teams : TeamPartition (univ.erase z) A B D)
    (condition : TeamCondition col (univ.erase z) A B D) :
    HasWildNumber col 14 := by
  refine ⟨?_,fun _ w => colour_lower22 col nv nc sym inj w.1 w.2⟩
  obtain ⟨F,same⟩ := complete22 col nv nc sym inj
  have cover : ∀ y : V, y ≠ z ↔ y ∈ (univ.erase z).image id := by simp
  have h := condition.completed (F := F) teams (i := id) (fun _ _ eq => eq) cover
    (fun x y => show F.colour x y = col x y by rw [same])
  rw [← same]
  exact h.2.colourCuts

end WildFour
