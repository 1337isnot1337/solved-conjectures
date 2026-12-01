import Mathlib

namespace Prove2MeCoDiamondPathPerfect

def Induces {V : Type} {k : ℕ} (G : SimpleGraph V) (pattern : Fin k → Fin k → Prop) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, G.Adj (f i) (f j) ↔ pattern i j

noncomputable def pathSpan {V : Type} (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact sSup {q : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    q = (G.induce (p.support.toFinset : Set V)).chromaticNumber}

def coDiamond (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

end Prove2MeCoDiamondPathPerfect
