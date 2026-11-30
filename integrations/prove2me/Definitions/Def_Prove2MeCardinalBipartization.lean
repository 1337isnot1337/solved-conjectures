import Mathlib

namespace Prove2MeCardinalBipartization

universe u

noncomputable def orderedSameColorEdges {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (c : V → Bool) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card

end Prove2MeCardinalBipartization
