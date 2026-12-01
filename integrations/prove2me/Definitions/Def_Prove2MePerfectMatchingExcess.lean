import Mathlib

namespace Prove2MePerfectMatchingExcess

noncomputable def perfectCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {M : G.Subgraph // M.IsPerfectMatching}

noncomputable def extremalEdges (n p : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin (2*n)), perfectCount G = p ∧ G.edgeSet.ncard = m}

noncomputable def lowerBound (p : ℕ) : ℝ :=
  (Real.sqrt (8 * ((1+Nat.log 2 (p-1) : ℕ) : ℝ)+1) - 3) / 4

noncomputable def tailMin (c : ℕ → ℤ) (p : ℕ) : ℤ :=
  sInf (c '' {q : ℕ | p ≤ q})

end Prove2MePerfectMatchingExcess
