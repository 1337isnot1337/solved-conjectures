import Conjectures.PostageOutside
import Conjectures.PostageScenarios

namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


include N in
theorem scenario (hh : 0 < h) (hn : 0 < n) :
    ∃ c, G.Possible e ω c := by
  obtain ⟨x,hx⟩ := N.word_exists
  let z := (↑(n*N.a) : G.Cell)
  have hc (a : Finset (T × Fin m)) :
      ∃ r, a ∈ N.groups → G.entry e ω a r + G.up (Joint.score G.A x a) = z := by
    by_cases ha : a ∈ N.groups
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      obtain ⟨i,hi⟩ := G.remainder hn ω f
      rw [N.same_bucket hf] at hi
      have hv := N.split_value x hx hf
      rw [hi,Nat.cast_add] at hv
      refine ⟨(N.inside f,i),fun _ => ?_⟩
      dsimp only [entry]
      rw [sub_add_eq_add_sub,← hv,add_sub_cancel_right]
    exact ⟨(∅,⟨0,hn⟩),fun h => (ha h).elim⟩
  choose r hr using hc
  exact ⟨(N.groups,r),⟨N.pattern hh,N.outside_pool⟩,x,z,hr⟩

end
end Postage.Place.Stage.Net
