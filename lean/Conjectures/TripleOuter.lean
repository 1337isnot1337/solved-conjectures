import Conjectures.TripleDenseFinal
import Conjectures.TripleOverlapSparse

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



open Real Filter

def Large : Prop :=
  ∀ᶠ D : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (F H : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel H.Adj],
    ABSS.SparseRows F.Adj → (D:ℝ)^(1.45:ℝ) ≤ Fintype.card V →
    (∀ v, F.degree v ≤ D) →
    (∀ v, (H.degree v:ℝ) ≤ ((10:ℝ)^13)⁻¹*log D/D*Fintype.card V) →
    Packs F H
end
end PackingBoundedCodegree
