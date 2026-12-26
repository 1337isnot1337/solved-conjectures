import Mathlib

namespace Prove2MeErdosSaksSos

noncomputable def logLogTwo (n : ℕ) : ℝ :=
  Real.logb 2 (Real.logb 2 (n : ℝ))

def IsExcessGraph {n : ℕ} (r : ℤ) (G : SimpleGraph (Fin n)) : Prop :=
  1 ≤ n ∧ 0 ≤ r ∧ r ≤ (Nat.choose (n - 1) 2 : ℤ) ∧
  G.Connected ∧ (G.edgeSet.ncard : ℤ) = (n : ℤ) - 1 + r

def IsMinimaxOrder (n : ℕ) (r : ℤ) (k : ℕ) : Prop :=
  (∀ G : SimpleGraph (Fin n), IsExcessGraph r G →
    ∃ S : Set (Fin n), (G.induce S).IsTree ∧ k ≤ S.ncard) ∧
  (∃ G : SimpleGraph (Fin n), IsExcessGraph r G ∧
    ∀ S : Set (Fin n), (G.induce S).IsTree → S.ncard ≤ k)

end Prove2MeErdosSaksSos
