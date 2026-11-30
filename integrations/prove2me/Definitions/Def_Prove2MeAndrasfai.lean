import Mathlib

namespace Prove2MeAndrasfai

def templateAdj (k : ℕ) (a b : Fin (3*k-1)) : Prop :=
  let d := (b.val + (3*k-1) - a.val) % (3*k-1)
  k ≤ d ∧ d ≤ 2*k-1

noncomputable def monochromaticWeight {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (color : V → Bool) : ℝ := by
  classical
  exact (∑ u, ∑ v, if G.Adj u v ∧ color u = color v then w u * w v else 0) / 2

end Prove2MeAndrasfai
