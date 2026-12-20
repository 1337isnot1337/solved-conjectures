import Conjectures.UlamLowResult
import Conjectures.UlamLowCapSum
import Conjectures.UlamLowExtraction

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

/-- Many triples of the exceptional host have a low-degree endpoint.
Align two coordinates, then choose witnesses disjoint in the third. -/
theorem low_bound (hk : 4 ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
    Inputs H m → 0 < m → Window k n m → ∀ (i : Fin k) (R : Fin k → System (Fin n)),
    (∀ j, R j ⊆ H j) → (∀ j, m ≤ 2*(R j).card) →
    (∀ j, j ≠ i → ∀ x, (Ulam.degree (R j) x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
    m ≤ 2*((H i).filter fun e => ∃ x ∈ e, (Ulam.degree (H i) x:ℝ) ≤ (s m)^2/log n).card →
    ∃ F, Piece H F ∧ d*s m*log n ≤ F.card := by
  refine ⟨(totalCost k)⁻¹,inv_pos.mpr (total_pos hk),?_⟩
  have ext : Extract k := extraction hk
  filter_upwards [good hk,ext,eventually_ge_atTop 8] with n ready get large
  intro m H h hm win i R sub size cap low
  obtain ⟨S,raw,part,into⟩ := get h hm win i R sub size cap low
  have g := ready hm win
  obtain ⟨F,inside,b⟩ := piece (by omega) large (raw.caps g) part into
  exact ⟨F,inside,price_piece g raw b⟩

end
end Ulam.Low
