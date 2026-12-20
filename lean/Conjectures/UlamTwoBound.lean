import Conjectures.UlamTwoCases

/-! The two-system bound in the middle range, using the labelled embedding and small-pair lemmas. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section


open Duo Real

theorem intermediate (emb : EmbeddingLemma) (small : SmallPairs) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin 2 → System (Fin n)} {t : ℝ},
      Inputs H m → 0 < m → t = sqrt ((m:ℝ)/n) → Middle n t →
      ∃ G, Piece H G ∧ c*t*log n/denom n t ≤ G.card := by
  obtain ⟨c,pc,le,sh⟩ := short_available emb
  obtain ⟨d,pd,nr⟩ := near_available small
  let z := min (1/200:ℝ) (min (c/3) d)
  have one : z ≤ 1/200 := min_le_left _ _
  have left : z ≤ c/3 := (min_le_right _ _).trans (min_le_left _ _)
  have right : z ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z,by unfold z; positivity,?_⟩
  filter_upwards [sh,nr,setup] with n short near good
  intro m H t inputs _ eq mid
  have u := good eq mid
  obtain ⟨a,ca⟩ := inputs 0
  obtain ⟨b,cb⟩ := inputs 1
  apply Hit.piece
  by_cases hit : Hit (H 0) (H 1) (t*log n)
  · exact hit.mono (by linarith only [small_target u one,u.unit])
  rcases orientation a b hit with ⟨C,coverC,few⟩ | ⟨C,coverC,few⟩
  · exact oriented u mid short pc le near a b ca cb coverC
      (by linarith only [few]) one left right
  exact (oriented u mid short pc le near b a cb ca coverC
    (by linarith only [few]) one left right).symm

end
end Ulam
