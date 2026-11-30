import Mathlib

namespace Prove2MeTriangleFreeCut

noncomputable def sameColorOrderedEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Bool) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card

end Prove2MeTriangleFreeCut
