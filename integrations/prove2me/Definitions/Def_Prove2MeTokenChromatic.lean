import Mathlib

namespace Prove2MeTokenChromatic

abbrev Tokens (V : Type) := {S : Finset V // S.card = 2}

def tokenGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) : SimpleGraph (Tokens V) where
  Adj S T := ∃ u v : V,
    S.val \ T.val = {u} ∧ T.val \ S.val = {v} ∧ G.Adj u v
  symm := ⟨by
    rintro S T ⟨u, v, hu, hv, h⟩
    exact ⟨v, u, hv, hu, h.symm⟩⟩
  loopless := ⟨by
    rintro S ⟨u, _, hu, _, _⟩
    have hmem : u ∈ S.val \ S.val := by
      rw [hu]
      exact Finset.mem_singleton_self u
    simp at hmem⟩

end Prove2MeTokenChromatic
