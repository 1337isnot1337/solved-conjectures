import StarElevenDelete
import StarElevenDense
import StarElevenAverage
import StarElevenGroup
import StarElevenSmall
import StarElevenTen

/-!
# Four-cliques at maximum vertex degree eleven

Delete six points whenever they meet at most fifteen members. In a
remaining family, separate the case of two complete five-sets meeting
in a triple from the case in which each vertex lies in at most seven
members.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)}
    {V : Finset A}

namespace Eleven

/-- Once no deletion is possible, a single pair of complete five-sets
meeting in a triple saves enough incidences. In the other case the
ten-vertex obstruction rules out the last possible excess. -/
theorem stopped_bound (s : Setup E H V) (size : 6 ≤ V.card)
    (stuck : ¬ Removable E V) : E.card ≤ rounded V.card 6 4 := by
  by_contra! excess
  by_cases light : ∀ x ∈ V, linkDegree E {x} ≤ 7
  · obtain ⟨ten, count⟩ := average_light s size light excess
    exact ten_impossible s ten count light fun _ _ many => (high s stuck many).symm
  obtain ⟨x, hx⟩ := not_forall.mp light
  have many : 8 ≤ linkDegree E {x} := Nat.lt_of_not_ge (fun h => hx fun _ => h)
  obtain ⟨_, L, R, g⟩ := eight s stuck many
  have cap (y) (_ : y ∈ V) : linkDegree E {y} ≤ 8 := by
    by_cases full : 8 ≤ linkDegree E {y}
    · exact (eight s stuck full).1.le
    omega
  obtain ⟨apart, few, low⟩ := group_rim s g
  exact excess.not_ge (small_group s g (average_group s g cap low excess) apart few)

end Eleven

/-- At vertex degree eleven, complete six-sets and a complete remainder
give an upper bound for the number of four-cliques. -/
theorem triple_cap_eleven_bound
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card ≤ rounded (Fintype.card A) 6 4 := by
  have s := Eleven.trim (V := univ) degree Subset.rfl (fun _ _ => subset_univ _)
  simpa only [card_univ] using Eleven.delete_bound s Eleven.stopped_bound

end Stars
