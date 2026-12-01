import Mathlib

namespace Prove2MeProjectiveBlockingPencil

def Blocks {K : Type} [Field K] (d : ℕ) (S : Finset K) : Prop :=
  S.Nonempty ∧ ∀ u v : K, ∃ s ∈ S, ∃ x : K, x^d - s = u*x+v

noncomputable def minimumBlocking (K : Type) [Field K] (d : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset K, S.card = k ∧ Blocks d S}

end Prove2MeProjectiveBlockingPencil
