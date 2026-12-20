import Conjectures.UlamEmbedPrepare
import Conjectures.UlamEmbedScale

namespace Ulam
open Finset Function Real Filter Embed
open scoped Classical
noncomputable section

/-- A common graph with disjoint additional labels. The two target degree regimes
use different random maps, but the final relabeling is always a permutation. -/
theorem embedding : EmbeddingLemma := by
  intro a A ha hA
  let b := min (min (1/100) (a/100)) (min (a/(100*A)) (1/(100*A)))
  have hb : 0 < b := by unfold b; positivity
  have small : b ≤ 1/100 := (min_le_left _ _).trans (min_le_left _ _)
  have ab : b ≤ a/100 := (min_le_left _ _).trans (min_le_right _ _)
  have ab' : b ≤ a/(100*A) := (min_le_right _ _).trans (min_le_left _ _)
  have ba : b ≤ 1/(100*A) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b^2/800,by positivity,?_⟩
  filter_upwards [scale hb small] with n ready
  intro t z m lo hi Q R l q support size r mass light bound
  have s := ready t z m lo hi
  have h : Labels R l ((n:ℝ)^(1/1000:ℝ)) := by
    refine ⟨fun e he => (light e he).trans s.loghi,?_⟩
    intro x i
    refine le_trans (le_of_eq ?_) ((bound x i).trans s.loghi)
    congr 2
    ext e
    simp
  exact prepare s (by simp) ha hA ab ab' ba q support size r
    (by rwa [Fintype.card_fin]) h

end
end Ulam
