import Conjectures.Erdos917Edges
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The interval of available orders at a fixed dyadic scale and the all-orders goal. -/

namespace Erdos1032
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

def Interval : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ h : ℕ in atTop, ∃ N W : ℕ, 2^h*h ≤ N ∧
    N ≤ C*(2^h*h) ∧ 2^h*h ≤ 2*W ∧ ∀ k : ℕ, k ≤ W →
      ∃ G : SimpleGraph (Fin (N+k)), Critical G 3 ∧ ∀ v, 2^h ≤ 2*G.degree v

namespace Join

def Available (m n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), Critical G 3 ∧ ∀ v, m ≤ 2*G.degree v

end Join

end
end Erdos1032
