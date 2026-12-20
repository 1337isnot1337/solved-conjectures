import Conjectures.MubayiPolys

/-! Finite trees. The second coordinate of Feasible is a lower bound
on the internal value with a given mass at the root. -/

namespace LiuMubayiNonjump.Canopy

inductive Tree where
  | stop
  | node (l r : Tree)

def Feasible : Tree → ℝ → ℝ → Prop
  | .stop, t, p => 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ p ∧ p ≤ H t
  | .node l r, t, p => ∃ a b u v x y : ℝ,
      0 ≤ t ∧ 0 ≤ a ∧ 0 ≤ b ∧ t+a+b = 1 ∧ Feasible l u x ∧ Feasible r v y ∧
      0 ≤ p ∧ p ≤ joinVal t a b u v x y

end LiuMubayiNonjump.Canopy
