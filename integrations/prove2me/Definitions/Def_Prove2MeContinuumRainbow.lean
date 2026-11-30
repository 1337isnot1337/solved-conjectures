import Mathlib

namespace Prove2MeContinuumRainbow

def RainbowStar {V L C : Type} (G : SimpleGraph V) (label : Sym2 V → L) : Prop :=
  ∀ color : V → C, ∃ v, ∀ i : L,
    ∃ w, G.Adj v w ∧ color w = color v ∧ label s(v, w) = i

def NoCycle {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ k

end Prove2MeContinuumRainbow
