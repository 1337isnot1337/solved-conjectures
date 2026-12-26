import Mathlib

namespace Prove2MeErdosPathIrregular

-- Paths may have chords. Both degrees count all neighbors in the host.
def IsPathIrregular {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) : Prop :=
  1 ≤ k ∧ H.Connected ∧
    ∀ (u v : Fin m) (p : H.Walk u v), p.IsPath → p.length = k →
      (H.neighborSet u).ncard ≠ (H.neighborSet v).ncard

end Prove2MeErdosPathIrregular
