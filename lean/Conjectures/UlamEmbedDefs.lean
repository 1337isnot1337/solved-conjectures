import Conjectures.UlamRegime

namespace Ulam
open Finset Function Real Filter
open scoped Classical
noncomputable section

/-- The graph on the right may carry additional labels.
An empty label set at each edge gives the ordinary embedding statement. -/
def EmbeddingLemma : Prop :=
  ∀ {a A : ℝ}, 0 < a → 0 < A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (t z : ℝ), Middle n t → 1 ≤ z → z ≤ (log n)^4 →
    ∀ (Q R : System (Fin n)) (labels : Finset (Fin n) → Finset (Fin n)),
      (∀ e ∈ Q, e.card = 2) → ((Q.biUnion id).card:ℝ) ≤ A*t*log n → a*t^2 ≤ Q.card →
      (∀ e ∈ R, e.card = 2) → a*n*t^2/z^2 ≤ R.card →
      (∀ e ∈ R, ((labels e).card:ℝ) ≤ (log n)^4) →
      (∀ x l, ((R.filter fun e => x ∈ e ∧ l ∈ labels e).card:ℝ) ≤ (log n)^4) →
      ∃ F ⊆ Q, ∃ p : Equiv.Perm (Fin n), (∀ e ∈ F, e.map p.toEmbedding ∈ R) ∧
        (↑F : Set (Finset (Fin n))).PairwiseDisjoint (fun e => labels (e.map p.toEmbedding)) ∧
        c*t*log n/(denom n t + 2*log z) ≤ F.card

end
end Ulam
