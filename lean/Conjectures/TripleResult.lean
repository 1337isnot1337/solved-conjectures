import Conjectures.TripleLarge
import Conjectures.TriplePack
import Conjectures.ABSSResult

/-! The logarithmic packing bound under bounded triple codegrees.
The pair-codegree bound is proved in PackingBoundedCodegree. -/

namespace PackingBoundedCodegree
open Real
universe u v

/-- Theorem 1 for every order, with a constant depending only on the
common-neighbor bound for triples of distinct vertices. -/
theorem theorem1 (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W] (F : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel F.Adj] [DecidableRel H.Adj]
      (n D d : ℕ), Fintype.card V = n → Fintype.card W = n → 1 ≤ D → 1 ≤ d →
      (∀ x, F.degree x ≤ D) → (∀ y, H.degree y ≤ d) → TripleCodegreeLE F t →
      (D:ℝ)+1+C*D*d/log ((D:ℝ)+2) ≤ n → Packs F H :=
  all_universes (large_of_nibble ABSS.nibble) t ht

end PackingBoundedCodegree
