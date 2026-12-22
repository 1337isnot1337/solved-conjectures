import Conjectures.MubayiGains

/-! A directed chain permits arbitrarily large downward moves. Its
upward steps must be small simultaneously for all external parameters. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

def Step (ε : ℝ) (A B : Tree) : Prop :=
  ∀ κ : ℝ, 3/4 ≤ κ → W B κ - W A κ ≤ ε

def Flexible (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : Tree, (∀ κ : ℝ, 3/4 ≤ κ → δ ≤ W B κ - W A κ) ∧
    Relation.ReflTransGen (Step ε) A B

end
end LiuMubayiNonjump.Canopy
