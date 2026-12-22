import Mathlib

open scoped Classical

namespace Prove2MeMooreGaps

def girthAtLeast {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) : Prop :=
  ∀ x, ∀ w : G.Walk x x, w.IsCycle → g ≤ w.length

def diameterAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ) : Prop :=
  ∀ x y, ∃ w : G.Walk x y, w.length ≤ h

end Prove2MeMooreGaps
