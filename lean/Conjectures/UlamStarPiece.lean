import Conjectures.UlamStar

namespace Ulam
open Finset
open scoped Classical
noncomputable section

/-- A star with at least half the square root of the edge-to-vertex
ratio occurs in every member of the family, up to a permutation. -/
theorem star_piece {n m k : ℕ} (hk : 0 < k) {H : Fin k → System (Fin n)}
    (h : Inputs H m) (hm : 0 < m) :
    ∃ F, Piece H F ∧ Real.sqrt ((m:ℝ)/n)/2 ≤ F.card := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (H i).card by rwa [(h i).2])
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < e.card by rw [(h i).1 e he]; decide)
  have _ : Nonempty (Fin n) := ⟨x⟩
  simpa only [Fintype.card_fin] using common_star hk h

end
end Ulam
