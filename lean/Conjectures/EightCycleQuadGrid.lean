import Conjectures.EightCycleQuadForce

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ}

def badGrid (R : A → B → Prop) (k : ℕ) (c : Bool) (w : A × B → Bool) : Prop :=
  ∃ U ∈ powersetCard k univ, ∃ T ∈ powersetCard k univ, hits R (k^2) c U T w

theorem prob_grid (R : A → B → Prop) (c : Bool) (hk : 4 ≤ k)
    (hs : Fintype.card A + Fintype.card B ≤ 2^(k/8)) :
    prob (badGrid R k c) ≤ 1/16 := by
  have ha : Fintype.card A ≤ 2^(k/8) := by omega
  have hb : Fintype.card B ≤ 2^(k/8) := by omega
  unfold badGrid
  refine le_trans ?_ (grid_cost k hk)
  refine union_le (patterns le_rfl ha (by exact Nat.pow_pos (by decide))) (by positivity) ?_
  intro U _
  refine union_le (patterns le_rfl hb (by exact Nat.pow_pos (by decide))) (by positivity) ?_
  intro T _
  exact prob_hits _ _ _ _ _

end
end EightCycle.Quad
