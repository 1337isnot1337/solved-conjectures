import Mathlib

namespace Prove2MeClawFree

def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x a b c : V, G.Adj x a → G.Adj x b → G.Adj x c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

end Prove2MeClawFree
