import Definitions.Def_Prove2MeAlladiErdosHoggatt

open Prove2MeAlladiErdosHoggatt

theorem Prove2MeAlladiErdosHoggatt.unique_iff_length_gaps
    (S : Set ℕ+) (hS : SaturatedForSums S) :
    HasUniquePartition S ↔
      ∀ a : ℕ, 0 < a → a ∈ closedLengths S →
        ∃ b : ℕ, b ∈ closedLengths S ∧ a < b ∧ b ≤ 2 * a := by sorry
