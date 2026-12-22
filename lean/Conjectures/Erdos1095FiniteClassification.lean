-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/FiniteClassification.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095SmallIndices
import Conjectures.Erdos1095CompactRowsMore

set_option autoImplicit false

namespace ErdosSelfridgeInterval.Compact

/-- The exceptions to the strict bound from 2 through 912 are exactly 2, 3 and 6. -/
theorem witness_through_912_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 912) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 527
  · exact witness_through_527_iff hlo hk
  constructor
  · intro _
    omega
  · intro _
    exact witness_from_528_through_912 (by omega) hhi

/-- Witnesses from the original certificate at each index from 913 through 1607. -/
theorem witness_from_913_through_1607 {k : Nat} (hlo : 913 ≤ k) (hhi : k ≤ 1607) :
    ∃ n, IsWitness k n := by
  by_cases h₁ : k < 1032
  · exact checkBatch_sound rows81To84_check hlo h₁
  by_cases h₂ : k < 1160
  · exact checkBatch_sound rows85To88_check (by omega) h₂
  by_cases h₃ : k < 1299
  · exact checkBatch_sound rows89To92_check (by omega) h₃
  by_cases h₄ : k < 1448
  · exact checkBatch_sound rows93To96_check (by omega) h₄
  exact checkBatch_sound rows97To100_check (by omega) (by omega)

/-- The exceptions to the strict bound from 2 through 1607 are exactly 2, 3 and 6. -/
theorem witness_through_1607_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 1607) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 912
  · exact witness_through_912_iff hlo hk
  constructor
  · intro _
    omega
  · intro _
    exact witness_from_913_through_1607 (by omega) hhi

end ErdosSelfridgeInterval.Compact
