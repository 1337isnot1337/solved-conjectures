import Definitions.Def_Prove2MeErdosHararyKlawe

open Prove2MeErdosHararyKlawe

theorem Prove2MeErdosHararyKlawe.connected_residual_minimum
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hlarge : 2 * m * (m + 1) < n) :
    IsConnectedResidual m n (productGraph m n) ∧
    Nat.card (Fin (m + 1) × Fin (n + m)) = (m + 1) * (n + m) ∧
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → IsConnectedResidual m n G →
      (m + 1) * (n + m) ≤ Nat.card V ∧
      (Nat.card V = (m + 1) * (n + m) ↔
        Nonempty (SimpleGraph.Iso G (productGraph m n))) := by sorry
